import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 101159096746020) (lf 57349)) (node (lf 86441664369572614215221262) (lf 1597526) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 35738222026797) (lf 9297969755648862617644) (lf 35738222026797) (lf 35738222026797)) (node (lf 16175145189) (lf 14965932068) (lf 16175145189) (lf 16175145189))) (node (node (lf 9739988966106397196292) (lf 3539291) (lf 120957688315946) (lf 9739988966106397196292)) (node (lf 31338833174537) (lf 819734301314039824) (lf 31338833174537) (lf 31338833174537)) (node (lf 15637995657) (lf 1080962874132135988) (lf 15637995657) (lf 15637995657)) (node (lf 62129856913489) (lf 16376127604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745222795) (lf 927820693310300176) (lf 882803388063383602) (lf 11745222795)) (node (lf 1071961176664260774) (lf 113254932676632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810581) (lf 138546787385408) (lf 1810581) (lf 1810581)) (node (lf 2056315) (lf 7231754255613330292744) (lf 2056315) (lf 2056315))) (node (node (lf 5838659591) (lf 810742501865848876) (lf 5838659591) (lf 5838659591)) (node (lf 93696104730989123407855638) (lf 1134992876326354972) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843811) (lf 1062972116733624328) (lf 843811) (lf 843811)) (node (lf 8658067577) (lf 127552744914956) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597575) (lf 3424567) (lf 1098986069003108388) (lf 1597575)) (node (lf 2214830105) (lf 1080977171206242382) (lf 2214830105) (lf 2214830105)) (node (lf 68723570810925) (lf 94564442964012) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906726059) (lf 1004411579695415334) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 3342691) (lf 111063023042616) (lf 2885804043)) (node (lf 1044936279962468488) (lf 927820696129224720) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1053955576127045770) (lf 102266795671606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255348851) (lf 1099000916571226162) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035389081661512728584) (lf 13086752792) (lf 990893079265935416) (lf 10035389081661512728584)) (node (lf 102816485367955) (lf 1135026961187029016) (lf 102816485367955) (lf 102816485367955)) (node (lf 67626206978131) (lf 131956025983066) (lf 67626206978131) (lf 67626206978131)) (node (lf 2072701) (lf 7453232278088559411208) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 11678277678) (lf 1946378251) (lf 1946378251)) (node (lf 9076653868811560468630) (lf 94569274638376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 909832137485139980) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 101165002326036) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 97867675353126) (lf 4630683653)) (node (lf 1368227) (lf 9663873040) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 1080958476085805100) (lf 1597507) (lf 1597507)) (node (lf 139104396091627) (lf 1004418177033715754) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740152582155) (lf 3277173) (lf 111063828348996) (lf 24740152582155)) (node (lf 8633913990596238000266) (lf 1134992876326060056) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 9298086854736732602422) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 134155384815676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 878297595318222876) (lf 990899676335702084) (lf 5570453523)) (node (lf 64325255864371) (lf 94568469331996) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810525) (lf 131948912312406) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 134149546344456) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15944730714125) (lf 12215148598) (lf 15944730714125) (lf 15944730714125)) (node (lf 66524279119913) (lf 819747499211669544) (lf 66524279119913) (lf 66524279119913)) (node (lf 15638241477) (lf 1004400583371014164) (lf 15638241477) (lf 15638241477)) (node (lf 3457297) (lf 990873288056471572) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 891803990382575654) (lf 9597689991)) (node (lf 96218610196615) (lf 92368640737296) (lf 96218610196615) (lf 96218610196615)) (node (lf 1613957) (lf 11677646894) (lf 1613957) (lf 1613957)) (node (lf 7449960527) (lf 13557555274) (lf 7449960527) (lf 7449960527))) (node (node (lf 6346382602072256233604) (lf 3359103) (lf 134153975529546) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 95661806960664) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309248211) (lf 12483231802) (lf 16309248211) (lf 16309248211)) (node (lf 8121147479) (lf 1004418179181199434) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836929063844724740) (lf 107212853477404) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987297813) (lf 100066027552796) (lf 64324987297813) (lf 64324987297813)) (node (lf 778327) (lf 1004384089891045384) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 9395535884) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 524323) (lf 86322065875085) (lf 86322065875085)) (node (lf 67624059232283) (lf 11275272232) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577781959) (lf 122606955348004) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 11945787428) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 90119) (lf 3375405) (lf 1098979471933243428) (lf 90119)) (node (lf 1564833) (lf 1335392) (lf 1564833) (lf 1564833)) (node (lf 33539064504349) (lf 819749698234925100) (lf 33539064504349) (lf 33539064504349)) (node (lf 1080992019110461608) (lf 127556167467044) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9740061028098951421956) (lf 3318163) (lf 93463857561642) (lf 9740061028098951421956)) (node (lf 57728185999397) (lf 9664200720) (lf 57728185999397) (lf 57728185999397)) (node (lf 1908873) (lf 12080300084) (lf 1908873) (lf 1908873)) (node (lf 13577380161132323242064) (lf 122607492366386) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892968591) (lf 89619862126608) (lf 8117450195821876772914) (lf 13892968591)) (node (lf 1466419) (lf 13825064984) (lf 1466419) (lf 1466419)) (node (lf 14832672917) (lf 13825130574) (lf 14832672917) (lf 14832672917)) (node (lf 8255266907) (lf 747672307484622856) (lf 8255266907) (lf 8255266907))) (node (node (lf 100065692762246) (lf 107213926957100) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802102669491) (lf 10469769244) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892581) (lf 122604942032908) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 882782497342455820) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335443) (lf 3359035) (lf 115454224498724) (lf 1335443)) (node (lf 2214797329) (lf 1135026965952036954) (lf 2214797329) (lf 2214797329)) (node (lf 532543) (lf 113261241024556) (lf 532543) (lf 532543)) (node (lf 16846250155) (lf 1004423674323501094) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3342697) (lf 127555697705016) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 1134986279256850448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139655) (lf 100061330014262) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332435) (lf 1004411580903374904) (lf 8255332435) (lf 8255332435))) (node (node (lf 720655664502898824) (lf 1597464) (lf 990899676335603772) (lf 720655664502898824)) (node (lf 133603213631667) (lf 6346436651858344083484) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 983136) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558109) (lf 765686707470549000) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6107389979) (lf 837768497676632116) (lf 6107389979) (lf 6107389979)) (node (lf 31339772813337) (lf 95668786282536) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315726437) (lf 990896930777956364) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 9932767252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3342661) (lf 108862791794726) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 1134986279256260624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 680003) (lf 1080958476622889004) (lf 680003) (lf 680003)) (node (lf 132507057823917) (lf 12819251250) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 127556503011396) (lf 9887580933094851559428)) (node (lf 24741897609229) (lf 92363272028184) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 1080963974181027894) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936103172250681444) (lf 1062957277017636932) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 9003056050843736145988) (lf 14161191059)) (node (lf 29140480991253) (lf 774704905868115996) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057693) (lf 119854821277786) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664527069) (lf 8560117987306438590472) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129505521685) (lf 1135007172595253302) (lf 51129505521685) (lf 51129505521685)) (node (lf 66524816023577) (lf 837761897721184296) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892455) (lf 882810540257738772) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 990873288056635412) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 891803991053746214) (lf 11208351879)) (node (lf 100617059360903) (lf 9297915697060171284496) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504854511682) (lf 138550143057966) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16175194347) (lf 1826896) (lf 16175194347) (lf 16175194347))) (node (node (lf 774704907278172292) (lf 3506559) (lf 15838576720) (lf 774704907278172292)) (node (lf 129753983303820) (lf 12080021528) (lf 129753983303820) (lf 129753983303820)) (node (lf 1089990970752647314) (lf 13825065024) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 115461539381328) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 1134996726765027356) (lf 10537312403) (lf 10537312403)) (node (lf 134702322573461) (lf 837755296893321244) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555735073) (lf 860280996443275272) (lf 53332555735073) (lf 53332555735073)) (node (lf 2056439) (lf 990868890009763852) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 113262784528448) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558541550665754) (lf 981877084186689576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 105015306240036) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 13288128548) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 5369200676) (lf 1106053)) (node (lf 1564827) (lf 983075) (lf 1564827) (lf 1564827)) (node (lf 68723570860061) (lf 7600896322462261133356) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 134155384815652) (lf 7315742763) (lf 7315742763))) (node (node (lf 92918464454789) (lf 3473761) (lf 107764085456946) (lf 92918464454789)) (node (lf 101716168335497) (lf 113259361976336) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175256455500754599946) (lf 12080578612) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1153054011731837160) (lf 1004413779524010034) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361898509) (lf 89620666875928) (lf 101160438956088) (lf 44531361898509)) (node (lf 63225878470707) (lf 16107044888) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426781003847) (lf 13825409102) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 882780298319003656) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 13087637548) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 100617327796375) (lf 927827290917290012) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876131) (lf 12818939916) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 9932406804) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 872488965) (lf 3375425) (lf 1044956066809085988) (lf 872488965)) (node (lf 6509830161) (lf 138551552344160) (lf 6509830161) (lf 6509830161)) (node (lf 1564859) (lf 131952938975276) (lf 1564859) (lf 1564859)) (node (lf 62129722712109) (lf 14966669354) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624254603) (lf 3342701) (lf 13288128572) (lf 13624254603)) (node (lf 129204361732267) (lf 774704900767711256) (lf 129204361732267) (lf 129204361732267)) (node (lf 43435743043599) (lf 113261912113206) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 1062972119954849848) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662154376) (lf 131952334995480) (lf 108857020432444) (lf 87970662154376)) (node (lf 8929061901273753084066) (lf 92369446043676) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 121510733373595) (lf 16912449656) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 107761266884616) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 981891933230809140) (lf 14698127515) (lf 14698127515)) (node (lf 66524816023607) (lf 98967321215016) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852630117) (lf 1099000914021089292) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 134150351650836) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 127554489745446) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 6862891436130552741904) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 810743596881182766) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167084) (lf 1564732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652997286160605188) (lf 3539321) (lf 115462009143366) (lf 9887652997286160605188)) (node (lf 59926403964941) (lf 819749693805658136) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 1080966172667019322) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 945864786217418822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161240211) (lf 10940022812) (lf 990907372917112912) (lf 14161240211)) (node (lf 33538930286613) (lf 6862999529118679597084) (lf 33538930286613) (lf 33538930286613)) (node (lf 16980353243) (lf 14965792804) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606910172) (lf 945830694041911304) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51131384569877) (lf 927843788759089210) (lf 51131384569877) (lf 51131384569877)) (node (lf 101717040857256) (lf 1080956277062369320) (lf 101717040857256) (lf 101717040857256)) (node (lf 7047274535) (lf 122605479264276) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 91263491948580) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 9002920926362240368678) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 7600833256674315042832) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893165191) (lf 102266661453876) (lf 13893165191) (lf 13893165191)) (node (lf 16040943823) (lf 14764703807) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301739535) (lf 878287698908119056) (lf 127558113624156) (lf 5301739535)) (node (lf 25841409253391) (lf 98964099989528) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728661) (lf 16107044928) (lf 1728661) (lf 1728661)) (node (lf 135805928259766) (lf 1062972121699680338) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12147990677) (lf 878304193193394216) (lf 12147990677) (lf 12147990677)) (node (lf 1098979476296319124) (lf 8855274910680699322396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 106390194929471084095471648) (lf 860288693024784392) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 97865930522636) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084556) (lf 13087014976) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 138001260109979) (lf 783720899605282860) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282196226605860044900) (lf 12818284580) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 14764703780) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3227955) (lf 134148203708452) (lf 1597573)) (node (lf 1564815) (lf 16912769148) (lf 1564815) (lf 1564815)) (node (lf 35738221912093) (lf 9297996777246626889772) (lf 35738221912093) (lf 35738221912093)) (node (lf 109412288176133265261412394) (lf 1004400584578973734) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 756683911430455428) (lf 3162467) (lf 129754318340146) (lf 756683911430455428)) (node (lf 101166412513416) (lf 131951059927056) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410416439435) (lf 1080962874132316212) (lf 120410416439435) (lf 120410416439435)) (node (lf 140753663541480) (lf 990896933328093234) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 44532435656717) (lf 107213926793240) (lf 882806687403638840) (lf 44532435656717)) (node (lf 92487031319405306755432466) (lf 1135020364117164056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248672278) (lf 16107044950) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250203) (lf 6789149491433807593480) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 107213927219244) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7010591510958326464662) (lf 1134992876326617116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892515) (lf 105012756185100) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 990873288056274964) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1099008059235991588) (lf 1409392645)) (node (lf 303139) (lf 702640708586242064) (lf 303139) (lf 303139)) (node (lf 11806492703664705601592) (lf 8855364991469339918380) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429734148749317144620) (lf 122606955495466) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3482023) (lf 15570108476) (lf 13624369291)) (node (lf 129205167022219) (lf 85767678558232) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998051014) (lf 131953610063926) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 122609103093820) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 138551552344088) (lf 1044956066809086012) (lf 3422724115)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 1135020364117311566) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 115457848393736) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 1135006073083625524) (lf 14698111115) (lf 14698111115)) (node (lf 35737953542185) (lf 9297969753449839362088) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852564517) (lf 9932627988) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 891794094777925652) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3244363) (lf 7453286337776762372134) (lf 2617368583)) (node (lf 56628540203047) (lf 9297861653864642740240) (lf 56628540203047) (lf 56628540203047)) (node (lf 1459221259480481796) (lf 11677466670) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399366828) (lf 13154902084) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 86321394720901) (lf 3391869) (lf 13556645962) (lf 86321394720901)) (node (lf 59927477723149) (lf 1080958476085461016) (lf 59927477723149) (lf 59927477723149)) (node (lf 12470512453668972421186) (lf 12482953274) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980549813) (lf 1062958376529264710) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944596496389) (lf 107212853395484) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325255864341) (lf 810733701276532764) (lf 64325255864341) (lf 64325255864341)) (node (lf 138553297944732) (lf 1564767) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007735) (lf 990866690986868744) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280084) (lf 1080966176089964602) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416614568) (lf 11274993704) (lf 12416614568) (lf 12416614568)) (node (lf 15638257863) (lf 1098983322371915796) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 11408850980) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541129293831) (lf 3539287) (lf 107763548586026) (lf 22541129293831)) (node (lf 1384489) (lf 98965710602256) (lf 1384489) (lf 1384489)) (node (lf 15637995717) (lf 9297996781644673400884) (lf 15637995717) (lf 15637995717)) (node (lf 16040714415) (lf 15570821224) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 837759150552727568) (lf 134155988795496) (lf 9731956875)) (node (lf 96218744414351) (lf 100062001020952) (lf 96218744414351) (lf 96218744414351)) (node (lf 14161584277) (lf 6443155520) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710259515448) (lf 1062977068226936936) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691192343) (lf 981877088682983464) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 927827290380304412) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 1004411577682149384) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 108861046964236) (lf 1958079) (lf 1958079))) (node (node (lf 270359) (lf 13087211584) (lf 270359) (lf 270359)) (node (lf 1126004372998078618) (lf 810742495222071340) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282196226605860028456) (lf 108864469516324) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309863) (lf 828760191729549348) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3260715) (lf 882806686598234148) (lf 90117)) (node (lf 1319067) (lf 14631067738) (lf 1319067) (lf 1319067)) (node (lf 35738222026781) (lf 819749694476828716) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789388457) (lf 115461539381284) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9740061023700435124228) (lf 3244381) (lf 127554758180906) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 100065222246416) (lf 57728185999399) (lf 57728185999399)) (node (lf 1908933) (lf 98964100087860) (lf 1908933) (lf 1908933)) (node (lf 62129722695761) (lf 16376389748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706443) (lf 927831143100301328) (lf 1098976173398392882) (lf 13892706443)) (node (lf 1071961176664260750) (lf 6442975256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2007237) (lf 131949449314368) (lf 2007237) (lf 2007237)) (node (lf 8389615731) (lf 666607514057605128) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 819749701120606252) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 113260167282716) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 1098983321566609416) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 129751768203276) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204363) (lf 3473719) (lf 108857020432420) (lf 1204363)) (node (lf 2214830097) (lf 138551552344150) (lf 2214830097) (lf 2214830097)) (node (lf 68723570810909) (lf 1080958476085624876) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040943819) (lf 1004413778718703654) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033287691) (lf 3178857) (lf 12348686392) (lf 5033287691)) (node (lf 127555698237576) (lf 9298086833846011674640) (lf 127555698237576) (lf 127555698237576)) (node (lf 1053962173196812426) (lf 7600896327959819272246) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 105015708975160) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724190736521) (lf 286744) (lf 1098979471933440056) (lf 79724190736521)) (node (lf 133603213615283) (lf 8053850136) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398278171) (lf 14630715482) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084829) (lf 8117315064743311228936) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3959660571) (lf 13087653934) (lf 3959660571) (lf 3959660571)) (node (lf 1515577) (lf 774711501327269928) (lf 1515577) (lf 1515577)) (node (lf 1990819) (lf 1004413776973873164) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 9932603412) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 101166210285606) (lf 4630814725)) (node (lf 1400995) (lf 79171279847440) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1080958476085887020) (lf 565315) (lf 565315)) (node (lf 132507057873069) (lf 990896932791222314) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 24740957888523) (lf 3309941) (lf 13153992772) (lf 24740957888523)) (node (lf 8633913991695749628042) (lf 774711497837576216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192783) (lf 100062001283126) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007157) (lf 1004411581708681284) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 810737553593761820) (lf 1044942872669454404) (lf 10134659219)) (node (lf 33538661834789) (lf 7600833263271384809500) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057755) (lf 8053850198) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 8117369107938839773192) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537051025429) (lf 981884785264377910) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279119897) (lf 837761893963087912) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443613413) (lf 81368088805396) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 1098959680723976212) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 91264834306086) (lf 10134560903)) (node (lf 127005338443943) (lf 7600815242275805528080) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 119858445107246) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 14966931530) (lf 7449960495) (lf 7449960495))) (node (node (lf 702640716170477700) (lf 3383707) (lf 14093533264) (lf 702640716170477700)) (node (lf 11611226252) (lf 11677319192) (lf 11611226252) (lf 11611226252)) (node (lf 14698569875) (lf 138550948364346) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 1062960575552520266) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931262867980292) (lf 1080971123422527516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93091568025198314593337364) (lf 819740899860201500) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778319) (lf 105012487553032) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 828739301008506892) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230797) (lf 1335360) (lf 121506572230797) (lf 121506572230797)) (node (lf 32439015923739) (lf 138549740404776) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781927) (lf 516132) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 12348489764) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3391789) (lf 107756703416356) (lf 155655)) (node (lf 1826977) (lf 786499) (lf 1826977) (lf 1826977)) (node (lf 68723570860085) (lf 9297978762848117375020) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925227) (lf 129755190755364) (lf 1925227) (lf 1925227))) (node (node (lf 92918464454791) (lf 3375457) (lf 882798990822244394) (lf 92918464454791)) (node (lf 57727112224777) (lf 79171280175120) (lf 57727112224777) (lf 57727112224777)) (node (lf 127556637982856) (lf 119858847760436) (lf 127556637982856) (lf 127556637982856)) (node (lf 13577380161132323209296) (lf 882810542271004722) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7600842263877932630150) (lf 1080953530431176720) (lf 9002893911361545863218) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 704536) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482261) (lf 119860592590926) (lf 16443482261) (lf 16443482261)) (node (lf 8255135803) (lf 9127100424) (lf 8255135803) (lf 8255135803))) (node (node (lf 13745439023113) (lf 11543085091) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107859607) (lf 131951865233436) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925349) (lf 1004393985764278284) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 76971183144972) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597587) (lf 3391803) (lf 120952453726244) (lf 1597587)) (node (lf 4362346521) (lf 131952334995552) (lf 4362346521) (lf 4362346521)) (node (lf 516155) (lf 11543429164) (lf 516155) (lf 516155)) (node (lf 15772246187) (lf 1062972118746890278) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3391851) (lf 129754720993336) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 1080943083460100112) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028331806791) (lf 100062001102902) (lf 61028331806791) (lf 61028331806791)) (node (lf 8255332403) (lf 1004413779926663224) (lf 8255332403) (lf 8255332403))) (node (node (lf 79724123619464) (lf 119859854393368) (lf 1044942872669356092) (lf 79724123619464)) (node (lf 133602945163411) (lf 6641584557038233780252) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 16912449632) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366109) (lf 97865662087176) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 98966985769012) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136309) (lf 6715425583125804515368) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852597349) (lf 1062954524816015372) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 120956211920916) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 111061815083046) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 6198808649475800924176) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 1135001672419835948) (lf 1614019) (lf 1614019)) (node (lf 139104396091565) (lf 14966734898) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9887652990688889487364) (lf 3424633) (lf 129755526299716) (lf 9887652990688889487364)) (node (lf 59926403964965) (lf 11274616856) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513271053890756686) (lf 12482773050) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13724918087124272316468) (lf 1098986074036666436) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013723795) (lf 837759151358033948) (lf 9003074065242245660740) (lf 12013723795)) (node (lf 64324987412517) (lf 9297933718055750565916) (lf 64324987412517) (lf 64324987412517)) (node (lf 1567305453124927516) (lf 131949449314400) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9445872513900345131228) (lf 882780298319200264) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129505521677) (lf 102265520652346) (lf 51129505521677) (lf 51129505521677)) (node (lf 66524279021593) (lf 9297996775047603634216) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449944167) (lf 1004410478975811604) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 1098959680724140052) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 7748542329347709157414) (lf 13355835527)) (node (lf 127005875364007) (lf 6641602564839673528336) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106338197510) (lf 819754092523339828) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 14093533247) (lf 16175194343) (lf 16175194343))) (node (node (lf 774704907479523460) (lf 3539327) (lf 16375513168) (lf 774704907479523460)) (node (lf 129753983303820) (lf 927840484519739416) (lf 129753983303820) (lf 129753983303820)) (node (lf 1810643) (lf 704576) (lf 1810643) (lf 1810643)) (node (lf 7986667575) (lf 122609640030288) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 1135014318951071772) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025301) (lf 102265050841116) (lf 134702591025301) (lf 134702591025301)) (node (lf 12987084341976450695248) (lf 12818907144) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056431) (lf 91268860657676) (lf 2056431) (lf 2056431))) (node (node (lf 720662262378037388) (lf 10939449408) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 94905178124558541550600218) (lf 1080956277062631464) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500754985) (lf 122607492284452) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195173) (lf 13556596772) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 120952453562404) (lf 1138821)) (node (lf 1826971) (lf 1335416) (lf 1826971) (lf 1826971)) (node (lf 35738221977645) (lf 837764095133827116) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449960523) (lf 1004396186532397094) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731907717) (lf 3490145) (lf 111062620389426) (lf 9731907717)) (node (lf 128105521160359) (lf 9664380944) (lf 128105521160359) (lf 128105521160359)) (node (lf 12175328513094792527882) (lf 138550545711156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153054011731837160) (lf 122607492530226) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 44531361898505) (lf 107212852920344) (lf 1044936275599523896) (lf 44531361898505)) (node (lf 63225610002451) (lf 983064) (lf 63225610002451) (lf 63225610002451)) (node (lf 47834326425623) (lf 138552290541646) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598971) (lf 990866690986508296) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330320810210796666888) (lf 94568939438124) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 135801968418983) (lf 85768350122012) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925351) (lf 14966423564) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 801722100888141844) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1062970465587003428) (lf 1409359877)) (node (lf 6510092321) (lf 131952335061104) (lf 6510092321) (lf 6510092321)) (node (lf 1564855) (lf 11543707692) (lf 1564855) (lf 1564855)) (node (lf 68727060930605) (lf 860285396771553322) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3285391) (lf 13556596796) (lf 11476787339)) (node (lf 102815948431499) (lf 819740897712504856) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465358) (lf 12214517814) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 1098983324787834936) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 10939727896) (lf 120952453726268) (lf 1204243)) (node (lf 8929043885775664726162) (lf 7600815248872875294748) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407855819) (lf 113256140816462) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 108860778528776) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 98966986031156) (lf 12550627475) (lf 12550627475)) (node (lf 31339772715033) (lf 810740297675210792) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693637) (lf 105013292859412) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 801722101559345172) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 129753513033766) (lf 1543577607)) (node (lf 1368103) (lf 702640711002193936) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 837765192497971246) (lf 1613893) (lf 1613893)) (node (lf 1080994218402152620) (lf 778300) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321394720907) (lf 3187075) (lf 120959567364166) (lf 86321394720907)) (node (lf 33538124849165) (lf 94562295316504) (lf 33538124849165) (lf 33538124849165)) (node (lf 63228026216531) (lf 102262634971194) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662517) (lf 1004418178912763974) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161436819) (lf 13087506460) (lf 1044956066809086032) (lf 14161436819)) (node (lf 64325524332597) (lf 810733699129049116) (lf 64325524332597) (lf 64325524332597)) (node (lf 14832853149) (lf 12818571300) (lf 14832853149) (lf 14832853149)) (node (lf 1139548161054703836) (lf 990866690986704904) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 51131384569869) (lf 107214866661434) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416630964) (lf 92367030321192) (lf 12416630964) (lf 12416630964)) (node (lf 6912794663) (lf 1004418175557320724) (lf 6912794663) (lf 6912794663)) (node (lf 3473689) (lf 909818389160312868) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 8560280133385698639910) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 774698307187736592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503777927) (lf 837768492509249588) (lf 15503777927) (lf 15503777927)) (node (lf 16040943791) (lf 14765514844) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723147) (lf 774708755769425936) (lf 129757136912476) (lf 5301723147)) (node (lf 61026049810471) (lf 100059853537304) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482323) (lf 983104) (lf 16443482323) (lf 16443482323)) (node (lf 66528440393833) (lf 1098993770618060882) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12147925125) (lf 92369916002344) (lf 12147925125) (lf 12147925125)) (node (lf 1098979476296319124) (lf 837755300651417628) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12987084341976450596896) (lf 122604673794056) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023647) (lf 101164465455116) (lf 2023647) (lf 2023647))) (node (node (lf 990878240020267148) (lf 131952334995520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 138001260044443) (lf 783720901215895596) (lf 138001260044443) (lf 138001260044443)) (node (lf 13282160193960349040680) (lf 14965768228) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326245) (lf 15570108452) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3277107) (lf 990899676335603748) (lf 1138823)) (node (lf 1826959) (lf 16913031292) (lf 1826959) (lf 1826959)) (node (lf 68723839311917) (lf 11543248940) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040960235) (lf 1004403883113906214) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3195235) (lf 12348522552) (lf 1138699)) (node (lf 127555698237606) (lf 9664659472) (lf 127555698237606) (lf 127555698237606)) (node (lf 129206509461643) (lf 1135006070466068532) (lf 129206509461643) (lf 129206509461643)) (node (lf 140753663525096) (lf 1044940128856637490) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10035172900632860393480) (lf 107214463729688) (lf 8117450199120411656248) (lf 10035172900632860393480)) (node (lf 102816619602099) (lf 6443155480) (lf 102816619602099) (lf 102816619602099)) (node (lf 12618104422856248573974) (lf 983126) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250171) (lf 747672308961034248) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345582600) (lf 1080958479508570156) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9076653869361651925158) (lf 1080949680529866780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990891) (lf 122604942229516) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 91269397528596) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 93469628776486) (lf 2483134469)) (node (lf 319523) (lf 810727101253746704) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241696) (lf 927836089292013612) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788193594314407980) (lf 882810541734133802) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3506545) (lf 15838576700) (lf 13624500363)) (node (lf 6862972516324592599178) (lf 981870486713761816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 999912930287337614) (lf 12214796342) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 122609640030268) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 756694358065217564) (lf 1098999263142838332) (lf 5570207763)) (node (lf 33538930286643) (lf 6715389547731715719196) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675162) (lf 1080977168320561230) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 120955406614536) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373275) (lf 1135014320561684532) (lf 14698373275) (lf 14698373275)) (node (lf 35737953542169) (lf 6863008542915004121128) (lf 35737953542169) (lf 35737953542169)) (node (lf 6778560549) (lf 12819005460) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 909808493555843092) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3293515) (lf 7231952430489609371686) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 6641584550441164013584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1459221259480481796) (lf 95665565204526) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1957999) (lf 14966882372) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 3416479) (lf 115462277578826) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 94566053412888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12470404365078690807826) (lf 119859250413626) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443547829) (lf 1062972120894373958) (lf 16443547829) (lf 16443547829))) (node (node (lf 29139004497941) (lf 981874339434151964) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661720085) (lf 8855247889082935050268) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826911) (lf 122608834625599) (lf 1826911) (lf 1826911)) (node (lf 974959) (lf 8560280116893024223240) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 102265521111098) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 119858042454056) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 1099000914557960212) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 93462515236900) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271621) (lf 3359067) (lf 108863060230186) (lf 13745036271621)) (node (lf 31338833174565) (lf 810727104206766096) (lf 31338833174565) (lf 31338833174565)) (node (lf 13356277897) (lf 12080119860) (lf 13356277897) (lf 13356277897)) (node (lf 8855513644349823500462) (lf 15571083368) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956871) (lf 89619861864464) (lf 134156257230956) (lf 9731956871)) (node (lf 131403384971431) (lf 100063611633688) (lf 131403384971431) (lf 131403384971431)) (node (lf 16443400341) (lf 8053768256) (lf 16443400341) (lf 16443400341)) (node (lf 13872496543863466164280) (lf 1099005865245966440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838675991) (lf 107213658783784) (lf 5838675991) (lf 5838675991)) (node (lf 30239992635415) (lf 85768349941788) (lf 30239992635415) (lf 30239992635415)) (node (lf 876647) (lf 909832137216704520) (lf 876647) (lf 876647)) (node (lf 1827007) (lf 9395896332) (lf 1827007) (lf 1827007))) (node (node (lf 270351) (lf 138549404860480) (lf 270351) (lf 270351)) (node (lf 1126004372998013082) (lf 98967589650476) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16175145191) (lf 122608834625572) (lf 16175145191) (lf 16175145191)) (node (lf 3326247) (lf 97860561813540) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 101160438923300) (lf 155653)) (node (lf 1319063) (lf 14631329882) (lf 1319063) (lf 1319063)) (node (lf 68723839311931) (lf 100067101294636) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241449) (lf 122609640030244) (lf 15638241449) (lf 15638241449))) (node (node (lf 9740061028098481635332) (lf 3277149) (lf 129753781469226) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 819734305072136208) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613961) (lf 1135006070465888308) (lf 1613961) (lf 1613961)) (node (lf 111225898279995991999184976) (lf 860288695843356722) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 11745222791) (lf 89619862044688) (lf 882803388868755506) (lf 11745222791)) (node (lf 1071961176664227982) (lf 8053587992) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1613973) (lf 1135039055815114816) (lf 1613973) (lf 1613973)) (node (lf 8389615707) (lf 81372987424776) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 837764099630121004) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 10469687324) (lf 101717107957927) (lf 101717107957927)) (node (lf 876579) (lf 1099000913752653832) (lf 876579) (lf 876579)) (node (lf 8658067553) (lf 134149814779916) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335435) (lf 3506487) (lf 990900775847247908) (lf 1335435)) (node (lf 4362346525) (lf 119859854442586) (lf 4362346525) (lf 4362346525)) (node (lf 68723570745373) (lf 94566053576748) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943787) (lf 122606687223846) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3211625) (lf 115461069619256) (lf 2885902347)) (node (lf 1400875) (lf 1134986279256768528) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 12214337590) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 122607895019576) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 1335320) (lf 8560280143281303289912) (lf 88520417976457)) (node (lf 133602810945683) (lf 138546787385368) (lf 133602810945683) (lf 133602810945683)) (node (lf 67626206978123) (lf 138553095848026) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019293) (lf 8560036922513145774088) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107144219) (lf 107214061355054) (lf 6107144219) (lf 6107144219)) (node (lf 35737953558581) (lf 774711502937882664) (lf 35737953558581) (lf 35737953558581)) (node (lf 8929278100447367282850) (lf 945860934504169484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 107762072190996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 11140562982) (lf 9463472261)) (node (lf 1466531) (lf 1080943082922508304) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 94566053838892) (lf 581699) (lf 581699)) (node (lf 139104127639725) (lf 1062972119015325738) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24740957921293) (lf 3342709) (lf 115461874925636) (lf 24740957921293)) (node (lf 1417261) (lf 810740295393411096) (lf 1417261) (lf 1417261)) (node (lf 53331750412305) (lf 1080963973643943990) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867109) (lf 107764957970500) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 878300893853155356) (lf 9003002007648207601732) (lf 10403094675)) (node (lf 33538661834773) (lf 774704904257503260) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555816989) (lf 138546787385430) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 828737102253850632) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237069845) (lf 100066497658934) (lf 51129237069845) (lf 51129237069845)) (node (lf 35737953443865) (lf 102265856147496) (lf 35737953443865) (lf 35737953443865)) (node (lf 15906676933) (lf 105013293056020) (lf 15906676933) (lf 15906676933)) (node (lf 3522833) (lf 882786896194338836) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 990883183661121574) (lf 11208302727)) (node (lf 100616656707719) (lf 756683908678221840) (lf 100616656707719) (lf 100616656707719)) (node (lf 56630687948871) (lf 11677728814) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927727) (lf 655423) (lf 7449927727) (lf 7449927727))) (node (node (lf 774698310208405636) (lf 3408255) (lf 14764703824) (lf 774698310208405636)) (node (lf 15839109290) (lf 819754091852234776) (lf 15839109290) (lf 15839109290)) (node (lf 16309182611) (lf 1080966172667281466) (lf 16309182611) (lf 16309182611)) (node (lf 7986896983) (lf 1062972121162809418) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182836931263069331460) (lf 89620667629596) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101716973740181) (lf 819740900531290140) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827035) (lf 122604673597448) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 76969840771084) (lf 2105567) (lf 2105567))) (node (node (lf 88521223348365) (lf 548928) (lf 88521223348365) (lf 88521223348365)) (node (lf 67623924949035) (lf 927833888658145320) (lf 67623924949035) (lf 67623924949035)) (node (lf 15503777959) (lf 1564708) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 491556) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 108856349261860) (lf 155659)) (node (lf 1269911) (lf 1597536) (lf 1269911) (lf 1269911)) (node (lf 33539064438813) (lf 837764092986343468) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449976939) (lf 129757338239012) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731907719) (lf 3408225) (lf 101167015591986) (lf 9731907719)) (node (lf 57728185999369) (lf 79172890787856) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 12080382004) (lf 1663051) (lf 1663051)) (node (lf 132507192107241) (lf 891817741525762098) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 89619862323216) (lf 8117459203021131530290) (lf 1187857)) (node (lf 63225610018867) (lf 14630469656) (lf 63225610018867) (lf 63225610018867)) (node (lf 16443285653) (lf 13825212494) (lf 16443285653) (lf 16443285653)) (node (lf 16980599027) (lf 828737101985251336) (lf 16980599027) (lf 16980599027))) (node (node (lf 18143619751945) (lf 11544059948) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 10469965852) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990885) (lf 860280996711710732) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 882782498147827724) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 127550328799268) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 10939727968) (lf 6509830169) (lf 6509830169)) (node (lf 516151) (lf 119858310889516) (lf 516151) (lf 516151)) (node (lf 9224444023324234301610) (lf 1099000915765919782) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 3178861) (lf 134152767569976) (lf 10403029131)) (node (lf 102816082665643) (lf 9298239956233342550032) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535523106831) (lf 100063611715638) (lf 44535523106831) (lf 44535523106831)) (node (lf 7718199347) (lf 1044940129259290680) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170764) (lf 10939531288) (lf 1062957271447273532) (lf 87970662170764)) (node (lf 133603213598867) (lf 6862945485923151052828) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 16107110512) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366077) (lf 101164197019656) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 12080930868) (lf 10537361547) (lf 10537361547)) (node (lf 35737953558569) (lf 6862999535715749363752) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258181) (lf 1062972117002059788) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 127553281785876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 882786900221427845) (lf 3211591) (lf 11140726822) (lf 882786900221427845)) (node (lf 88255274378863047984037892) (lf 6346382602065745772560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 810743594733699118) (lf 1630403) (lf 1630403)) (node (lf 139104127590573) (lf 12819300408) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652997286160605194) (lf 3449251) (lf 134153572876356) (lf 9887652997286160605194)) (node (lf 33538124898317) (lf 92367030124568) (lf 33538124898317) (lf 33538124898317)) (node (lf 1513271052884099088) (lf 927843783054721082) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13724936101522781798452) (lf 1004413780866187334) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161207443) (lf 878304192388087836) (lf 990900775847329862) (lf 14161207443)) (node (lf 64324987412501) (lf 783712101364776988) (lf 64324987412501) (lf 64324987412501)) (node (lf 1567320846287716380) (lf 1135039055815114848) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609606975724) (lf 909801896486076424) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537050976269) (lf 12483584058) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717107974313) (lf 11274813480) (lf 101717107974313) (lf 101717107974313)) (node (lf 7986815079) (lf 1004411578487455764) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 11140382756) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3293523) (lf 8117477210822571278374) (lf 11208417415)) (node (lf 127005875298439) (lf 774698305040252944) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736550504384708614) (lf 819754096281436212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 14094426194) (lf 16175194319) (lf 16175194319))) (node (node (lf 1171471) (lf 107212047671312) (lf 120960372670546) (lf 1171471)) (node (lf 15839109260) (lf 98962489376792) (lf 15839109260) (lf 15839109260)) (node (lf 1728709) (lf 14630469696) (lf 1728709) (lf 1728709)) (node (lf 16577880247) (lf 120959097602128) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626117) (lf 774711505823563816) (lf 99516339626117) (lf 99516339626117)) (node (lf 101167217918100) (lf 7600896313666168111132) (lf 101167217918100) (lf 101167217918100)) (node (lf 12986944728738600452128) (lf 14966390792) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056415) (lf 93467883945996) (lf 2056415) (lf 2056415))) (node (node (lf 8117288054694580748428) (lf 119857706909760) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 102816351084699) (lf 1134999473396383784) (lf 102816351084699) (lf 102816351084699)) (node (lf 66527500738601) (lf 105015708942372) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227941) (lf 655396) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 127550328635428) (lf 1204357)) (node (lf 1237135) (lf 983107) (lf 1237135) (lf 1237135)) (node (lf 35738221977629) (lf 8855274919476792344620) (lf 35738221977629) (lf 35738221977629)) (node (lf 8255266891) (lf 12819152934) (lf 8255266891) (lf 8255266891))) (node (node (lf 11342520453) (lf 3514795) (lf 11946033202) (lf 11342520453)) (node (lf 128104447402121) (lf 119856431841296) (lf 128104447402121) (lf 128104447402121)) (node (lf 12175328519691862294538) (lf 927840485727911988) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507124990184) (lf 945860937054306354) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 18143082815497) (lf 107213658325016) (lf 1062950674377441336) (lf 18143082815497)) (node (lf 63225878437907) (lf 16912449560) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248672326) (lf 14630469718) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846315739) (lf 1044909887320260616) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 981879287706239020) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 135801968418967) (lf 1080949679992864796) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990887) (lf 860285394758287372) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 882786895388770324) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 1062977062656868388) (lf 2483101701)) (node (lf 10805813393) (lf 138549404860536) (lf 10805813393) (lf 10805813393)) (node (lf 1564847) (lf 138550008840236) (lf 1564847) (lf 1564847)) (node (lf 13429788193594314408036) (lf 860288695306485802) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624270987) (lf 3375473) (lf 655420) (lf 13624270987)) (node (lf 129205167038635) (lf 85766202163224) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644899552838074382) (lf 119858981978166) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 107764957872188) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 13087211544) (lf 127550328799292) (lf 1543675923)) (node (lf 8929061900174174208146) (lf 756690505747988508) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410684874907) (lf 981897974907617358) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 111059801817096) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 107214464090164) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136297) (lf 810740298346299432) (lf 66524279136297) (lf 66524279136297)) (node (lf 7315693605) (lf 122605478903828) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 9002812830075578630164) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 134151559610406) (lf 2617319431)) (node (lf 30239724216359) (lf 85771570872336) (lf 30239724216359) (lf 30239724216359)) (node (lf 178127595151426) (lf 102266258800686) (lf 178127595151426) (lf 178127595151426)) (node (lf 1135039063399415980) (lf 1826876) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 95117487743115) (lf 3219847) (lf 129755660517446) (lf 95117487743115)) (node (lf 59927477723173) (lf 11543085080) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618214931) (lf 1135009369000771642) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549861) (lf 990900782491205702) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 927831143905607708) (lf 1098999263142838352) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 98966515908636) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103053766813) (lf 122606687084582) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609204256988) (lf 1044909887320457224) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85835946946058649289785356) (lf 102265520914490) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 101717040857256) (lf 1134999473396121640) (lf 101717040857256) (lf 101717040857256)) (node (lf 16040927463) (lf 1004423673115541524) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 990883183660941348) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3473751) (lf 101166478721066) (lf 1122313)) (node (lf 8486322021408760414342) (lf 8855211853688846254096) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035941177349128326) (lf 837768493180338228) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 14967079004) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723143) (lf 810737552788455440) (lf 134155183489116) (lf 5301723143)) (node (lf 11142328850567594852366) (lf 12214255640) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832787605) (lf 16912449600) (lf 14832787605) (lf 14832787605)) (node (lf 70926621122665) (lf 1099000918718709842) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 810733704834072708) (lf 107213658521640) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134152566751380) (lf 9297996768450533867548) (lf 134152566751380) (lf 134152566751380)) (node (lf 843877) (lf 882810539452432392) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 9395732492) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489035404) (lf 131954482479168) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 855786745484361882) (lf 9297942734051098345516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13282196222757368004648) (lf 107764957872164) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162407) (lf 15838576676) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1044942872669356068) (lf 1204359)) (node (lf 8191210140627507527822) (lf 113262784593998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68723839311901) (lf 927836086473326636) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846266603) (lf 122606687060006) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3228003) (lf 107764488110136) (lf 2885787659)) (node (lf 127554691580040) (lf 138548129792016) (lf 127554691580040) (lf 127554691580040)) (node (lf 1053962173398212802) (lf 1080962874132398132) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 1062972119552196658) (lf 1990771) (lf 1990771))) (node (node (lf 82209907356971112272592904) (lf 102265520603160) (lf 8560172056890246201400) (lf 82209907356971112272592904)) (node (lf 100617462112403) (lf 119853210615832) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794139) (lf 16912449622) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 7231871349203642138632) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 94568939716652) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 6641602578033813061672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925315) (lf 882810539720867852) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 93468420816916) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 765703200144965670) (lf 4630618117)) (node (lf 352291) (lf 819734300642705424) (lf 352291) (lf 352291)) (node (lf 11806492703664705601568) (lf 9298086849239174463532) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788191944845590572) (lf 1004411579963850794) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 16375513148) (lf 7453250302387237781643)) (node (lf 8633913991695816810658) (lf 85768349646872) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1071978770998050958) (lf 138550679928886) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 127556167467068) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570224147) (lf 878294296783290396) (lf 909834882237677636) (lf 5570224147)) (node (lf 31339638579237) (lf 6862963500321660567580) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029609626) (lf 9298239990318203011150) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 127552476479496) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 837769597188259894) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524816023605) (lf 819747495453573160) (lf 66524816023605) (lf 66524816023605)) (node (lf 15906709733) (lf 14966489108) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 81369229656084) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 8560118003799113007142) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 6862945479326081286160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1459221259480481796) (lf 1135002771931004974) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584211023) (lf 13289119814) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293082253) (lf 3506557) (lf 120959835799626) (lf 95118293082253)) (node (lf 11068532865973856059404) (lf 1135001672419213336) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12470512451469747699730) (lf 12483035194) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1135041812513980596) (lf 1099000917913403462) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10182728842672787832836) (lf 981891931620196380) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 64325524299813) (lf 9297969746852769595420) (lf 64325524299813) (lf 64325524299813)) (node (lf 794719) (lf 122609103093823) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 9003001974662858768392) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 107214866939962) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064487979) (lf 11275075624) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 122606686879780) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 93463857414180) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666164741) (lf 3440987) (lf 11409162282) (lf 22541666164741)) (node (lf 22542605918217) (lf 8855247882485865283600) (lf 22542605918217) (lf 22542605918217)) (node (lf 1908935) (lf 927840484519837748) (lf 1908935) (lf 1908935)) (node (lf 1974385) (lf 15839256684) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 10939924496) (lf 828760191998033970) (lf 11745239183)) (node (lf 131403384971407) (lf 12482723864) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810629) (lf 131948912312384) (lf 1810629) (lf 1810629)) (node (lf 13872528070710259417144) (lf 1099008066416705644) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691175955) (lf 1080956280485314600) (lf 3691175955) (lf 3691175955)) (node (lf 65424633258023) (lf 1080949679992602652) (lf 65424633258023) (lf 65424633258023)) (node (lf 942183) (lf 1004413776705437704) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 115458116829196) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 13826023502) (lf 221207) (lf 221207)) (node (lf 9224227823600260169882) (lf 810742496698466348) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132506789404841) (lf 111063492804644) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424553) (lf 97861903990820) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 1044936275599491108) (lf 286725)) (node (lf 1319055) (lf 786467) (lf 1319055) (lf 1319055)) (node (lf 33539064504365) (lf 819749696624312364) (lf 33539064504365) (lf 33539064504365)) (node (lf 16175145129) (lf 122610311200804) (lf 16175145129) (lf 16175145129))) (node (node (lf 9740061028098951421958) (lf 3293533) (lf 134151828045866) (lf 9740061028098951421958)) (node (lf 31338833158153) (lf 102264245534736) (lf 31338833158153) (lf 31338833158153)) (node (lf 15637979273) (lf 113261777895476) (lf 15637979273) (lf 15637979273)) (node (lf 13577380161132323242088) (lf 105015306321970) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706439) (lf 107212048089104) (lf 7748515314347014651954) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 138546787123224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007189) (lf 138546787582016) (lf 2007189) (lf 2007189)) (node (lf 8389615675) (lf 7231790284410349322248) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 94568939257900) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957911) (lf 119857237147676) (lf 101717107957911) (lf 101717107957911)) (node (lf 106994141370981130044981282) (lf 860268902083624972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 8117396131735627300876) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597579) (lf 3522871) (lf 111056043720740) (lf 1597579)) (node (lf 6509830173) (lf 119859854639194) (lf 6509830173) (lf 6509830173)) (node (lf 1564735) (lf 1135001672419377196) (lf 1564735) (lf 1564735)) (node (lf 16846250187) (lf 1004418176765280294) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033385995) (lf 3309929) (lf 120958627840056) (lf 5033385995)) (node (lf 32438747504683) (lf 79172891050000) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 927841584031465526) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 882810542673657912) (lf 7986896947) (lf 7986896947))) (node (node (lf 720655664502898824) (lf 548888) (lf 107757508788284) (lf 720655664502898824)) (node (lf 102816619585683) (lf 1135039055815114776) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694811) (lf 16107044960) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732019261) (lf 93467615510536) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107127819) (lf 107214061633582) (lf 6107127819) (lf 6107127819)) (node (lf 31339772813353) (lf 9297933724652820332584) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876069) (lf 1004418175020449804) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 108861583835156) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 107763280150566) (lf 10000343173)) (node (lf 29140078370853) (lf 79172890460176) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 1135001672419639340) (lf 614467) (lf 614467)) (node (lf 139104396091621) (lf 1099000916034355242) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 120959433146436) (lf 80999653353768227677749252)) (node (lf 33538124898341) (lf 819747494782369816) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434513) (lf 100063611977782) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867061) (lf 1044942878508122180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 8707908145663846449220) (lf 12013707411)) (node (lf 64325524299827) (lf 8855211860285916020764) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 131949449314390) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224653533) (lf 7231952413996934955016) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129237069837) (lf 1080963977066709046) (lf 51129237069837) (lf 51129237069837)) (node (lf 66524816023593) (lf 837761896110571560) (lf 66524816023593) (lf 66524816023593)) (node (lf 1099008067021611204) (lf 122605479100436) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178773) (lf 8117450179329202356244) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3342673) (lf 1044926379994873894) (lf 13355786375)) (node (lf 127005875314855) (lf 8855193839290336739344) (lf 127005875314855) (lf 127005875314855)) (node (lf 47834057990151) (lf 11677925422) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449731119) (lf 1564752) (lf 7449731119) (lf 7449731119))) (node (node (lf 774704907479523466) (lf 3441023) (lf 15570108496) (lf 774704907479523466)) (node (lf 129753983303820) (lf 98960341893144) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605361344659) (lf 1135009369001033786) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896951) (lf 1099000918181838922) (lf 7986896951) (lf 7986896951))) (node (node (lf 99516339626131) (lf 107212853674012) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025331) (lf 819740902141902876) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827023) (lf 1004393985495842824) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 76971182948364) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682637) (lf 1597504) (lf 121506840682637) (lf 121506840682637)) (node (lf 94902964506261946789871642) (lf 8855364989270316662824) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9076870068535266164902) (lf 1826852) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 13153894436) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 111055640952868) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 16107462768) (lf 1269903) (lf 1269903)) (node (lf 68723570860077) (lf 102266124582956) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315742795) (lf 134153237332004) (lf 7315742795) (lf 7315742795))) (node (node (lf 11342520455) (lf 3440993) (lf 11945869362) (lf 11342520455)) (node (lf 10920940896786378440740) (lf 1134986279256588304) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 58829979639883) (lf 131953475846196) (lf 58829979639883) (lf 58829979639883)) (node (lf 141303419347177) (lf 1004411580500721714) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9346855575561) (lf 107212048367632) (lf 882806686598266936) (lf 9346855575561)) (node (lf 63225878454323) (lf 786456) (lf 63225878454323) (lf 63225878454323)) (node (lf 1098999269451923604) (lf 131955220676686) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980599019) (lf 74770817515528) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759285257) (lf 11543273516) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669463) (lf 138548935098396) (lf 135802102669463) (lf 135802102669463)) (node (lf 1876163) (lf 1004396184787566604) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 8707854071681992327180) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1089541) (lf 3350935) (lf 134148203872292) (lf 1089541)) (node (lf 4362346513) (lf 13087211616) (lf 4362346513) (lf 4362346513)) (node (lf 516143) (lf 11543511084) (lf 516143) (lf 516143)) (node (lf 1941613) (lf 12819185706) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 3244397) (lf 13153894460) (lf 11476770955)) (node (lf 96218878664843) (lf 1134986279257047056) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556295) (lf 1135007169977516086) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 1062954527768805432) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170760) (lf 13087014936) (lf 1098986069003108412) (lf 87970662170760)) (node (lf 6863008549520194945170) (lf 756690503600504860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139083) (lf 138554572243056) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 9127297032) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 13087703092) (lf 12550643867) (lf 12550643867)) (node (lf 35737953558553) (lf 810740296198815784) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258149) (lf 1098983321835044876) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 129752305074196) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3227975) (lf 120957419880486) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 6641530507245635469328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 98967723868206) (lf 1663171) (lf 1663171)) (node (lf 1135039063399416036) (lf 14966784056) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887652997285959254020) (lf 3506553) (lf 13288210502) (lf 9887652997285959254020)) (node (lf 59927477723179) (lf 810742494416699416) (lf 59927477723179) (lf 59927477723179)) (node (lf 1513271053890756624) (lf 102261024358458) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980549875) (lf 122608834707526) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 89620667170844) (lf 9003002008747719229510) (lf 12013756563)) (node (lf 33538930286629) (lf 95667980976156) (lf 33538930286629) (lf 33538930286629)) (node (lf 1567320846489067548) (lf 122605479125012) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1153060609606975708) (lf 74772159889416) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237020685) (lf 13087752250) (lf 51129237020685) (lf 51129237020685)) (node (lf 101717040857256) (lf 92365419708456) (lf 101717040857256) (lf 101717040857256)) (node (lf 7047274567) (lf 1004413777510744084) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 828753594659684388) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 8707773021182350671910) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 94567664025616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503843527) (lf 837768491032854580) (lf 15503843527) (lf 15503843527)) (node (lf 16175194287) (lf 14966997074) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154255887) (lf 89619861536784) (lf 127557442535506) (lf 3154255887)) (node (lf 1433647) (lf 1080962874132037656) (lf 1433647) (lf 1433647)) (node (lf 2007251) (lf 786496) (lf 2007251) (lf 2007251)) (node (lf 16577781943) (lf 134155384815696) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 837761900606865448) (lf 10537312389) (lf 10537312389)) (node (lf 134152768102578) (lf 837755299040804892) (lf 134152768102578) (lf 134152768102578)) (node (lf 12987084341976450695200) (lf 860285394489851912) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 8117333081340843999244) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084564) (lf 10939531328) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 138001260109995) (lf 95669054717996) (lf 138001260109995) (lf 138001260109995)) (node (lf 66528037642281) (lf 122607894986788) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 14093533220) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 129749620326436) (lf 1335429)) (node (lf 1826967) (lf 1597560) (lf 1826967) (lf 1826967)) (node (lf 68723839311925) (lf 837764096744439852) (lf 68723839311925) (lf 68723839311925)) (node (lf 7181262891) (lf 14966636582) (lf 7181262891) (lf 7181262891))) (node (node (lf 11342585993) (lf 3539297) (lf 127555295051826) (lf 11342585993)) (node (lf 128105521160329) (lf 9664462864) (lf 128105521160329) (lf 128105521160329)) (node (lf 129207314800843) (lf 8855364995867386429492) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541484) (lf 1004418177570586674) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44531361882121) (lf 94568939094040) (lf 1098979471933276216) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 113257751363608) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12617996332616565440534) (lf 786518) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315707) (lf 91268592222216) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 94568939520044) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135801968320663) (lf 85769960816668) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892547) (lf 860288693293219852) (lf 1892547) (lf 1892547)) (node (lf 17249042672) (lf 81369229459476) (lf 17249042672) (lf 17249042672)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 1099005860212703268) (lf 4630585349)) (node (lf 10805805200) (lf 138551552344184) (lf 10805805200) (lf 10805805200)) (node (lf 11806208975238779568160) (lf 927836087681400876) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 110016824881924623630630956) (lf 105014769451050) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3457393) (lf 14764703804) (lf 11476885643)) (node (lf 102816082649227) (lf 10469212184) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 12214599734) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 122608834625596) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812111379) (lf 138549404860440) (lf 134148203872316) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 9297915703657241051164) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 113257751511118) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 9127460872) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 1080962877555081268) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136281) (lf 8855247895680004816936) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564549) (lf 1004393986301149204) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 828743699323617300) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 801731997163995174) (lf 4764803079)) (node (lf 30239724199943) (lf 702640714760290320) (lf 30239724199943) (lf 30239724199943)) (node (lf 178125514752004) (lf 837765194645454894) (lf 178125514752004) (lf 178125514752004)) (node (lf 1135037413930598572) (lf 13153894463) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049483) (lf 3375485) (lf 134153707094086) (lf 95118293049483)) (node (lf 59926403915789) (lf 94564442800152) (lf 59926403915789) (lf 59926403915789)) (node (lf 63227757748243) (lf 113262180548666) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104664461493) (lf 1004423676470984774) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 927848736091652124) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 7600869292068403839004) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353181) (lf 1826879) (lf 16980353181) (lf 16980353181)) (node (lf 1056887) (lf 1098953083654209544) (lf 1056887) (lf 1056887))) (node (node (lf 85837127537679366701088780) (lf 107214866743354) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12416630952) (lf 113260972589096) (lf 12416630952) (lf 12416630952)) (node (lf 16577798375) (lf 1062972117538930708) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 1044926379994693668) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13745036271623) (lf 3490135) (lf 11408998442) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 810727102059282448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630405) (lf 8855274923874838855732) (lf 1630405) (lf 1630405)) (node (lf 16040911023) (lf 15570108479) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 819744752043212816) (lf 129757942218856) (lf 5301985295)) (node (lf 11142328850567594819598) (lf 927841584031383576) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443400389) (lf 113257751363648) (lf 16443400389) (lf 16443400389)) (node (lf 66528306077753) (lf 1099000919389798492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 11275624488) (lf 1237015) (lf 1237015)) (node (lf 134152768102548) (lf 10469507100) (lf 134152768102548) (lf 134152768102548)) (node (lf 876645) (lf 891817738707189768) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 107761535320076) (lf 1958111) (lf 1958111))) (node (node (lf 270363) (lf 10939727936) (lf 270363) (lf 270363)) (node (lf 1126004372998078634) (lf 6862999537914772619308) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13282196226605860044840) (lf 122608700391460) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227943) (lf 16375513124) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1062957271447273508) (lf 1335431)) (node (lf 1318945) (lf 113260637192270) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 94563771875372) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906726091) (lf 1004410480183771174) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 3309923) (lf 108863999754296) (lf 5033271307)) (node (lf 1044936279962468488) (lf 8043708236831480463376) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 981897982089117834) (lf 1135006070466150452) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986913395) (lf 1098983324385181746) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389081661512728588) (lf 10939269144) (lf 8117459206319666413624) (lf 10035389081661512728588)) (node (lf 133602945179827) (lf 119854821228568) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398278219) (lf 14630518874) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 7305658325498614562824) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1946378259) (lf 1135001675037114412) (lf 1946378259) (lf 1946378259)) (node (lf 9076653869361651826838) (lf 774711499179786280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 1004411577950584844) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 97866467393556) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 7453250308979743342630) (lf 2483200005)) (node (lf 417827) (lf 79169132363792) (lf 417827) (lf 417827)) (node (lf 11806492703664705568800) (lf 94564443144236) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314358828) (lf 1004413778987139114) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1155085) (lf 3178869) (lf 108864805060676) (lf 1155085)) (node (lf 8633859947400709554314) (lf 85769960259608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1071978770998018190) (lf 927841586850152502) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 134153237332028) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570256915) (lf 774708756574732316) (lf 945863679390908484) (lf 5570256915)) (node (lf 31339638579221) (lf 774704902110019612) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 119853210615894) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 129751499767816) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1286173) (lf 100066497396790) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 100066832859176) (lf 31339638497305) (lf 31339638497305)) (node (lf 16443580645) (lf 860285395295158292) (lf 16443580645) (lf 16443580645)) (node (lf 3440913) (lf 945837291111677972) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 882796790993616934) (lf 4765048839)) (node (lf 100617059377319) (lf 756683906530738192) (lf 100617059377319) (lf 100617059377319)) (node (lf 1876165) (lf 113261375242286) (lf 1876165) (lf 1876165)) (node (lf 7584210991) (lf 14966898758) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049477) (lf 3539325) (lf 129755928952906) (lf 95118293049477)) (node (lf 11068532865973856010252) (lf 810743593928343576) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12470512453668770955282) (lf 131953878499386) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2023543) (lf 122609103142986) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931263069331474) (lf 89620667432988) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 64325524299797) (lf 819740898383806492) (lf 64325524299797) (lf 64325524299797)) (node (lf 778331) (lf 14965932095) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 81373255860236) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 1135009371618508858) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 67624059232299) (lf 131952670539816) (lf 67624059232299) (lf 67624059232299)) (node (lf 16040911015) (lf 105014769303588) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 990885382684229668) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 115460130095146) (lf 22541666230281)) (node (lf 57727112241189) (lf 9297969740255699828752) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630345) (lf 98962489475124) (lf 1630345) (lf 1630345)) (node (lf 62129856946281) (lf 15839518828) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892722831) (lf 13087408144) (lf 9002839868166017318962) (lf 13892722831)) (node (lf 855780147877691534) (lf 524312) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2007261) (lf 8053850176) (lf 2007261) (lf 2007261)) (node (lf 13872528070710125199416) (lf 76974940848136) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838659603) (lf 107213658980392) (lf 5838659603) (lf 5838659603)) (node (lf 93696104730989123407855654) (lf 85769960554524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843843) (lf 1062954524547579912) (lf 843843) (lf 843843)) (node (lf 2105473) (lf 120955675049996) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 1335382) (lf 221199) (lf 221199)) (node (lf 35738222026805) (lf 810742497369554988) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638257833) (lf 122609103093796) (lf 15638257833) (lf 15638257833)) (node (lf 3162411) (lf 1098976173398310948) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p37048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed41e38af2a4d303740f95267927a25d44bd897108062f4a932c5db0c11498e032804701312dce40b883e95f7110c02081611002116a566cafb15992c165828b7f16e610045a451e9835a035c0f54cd38f2a192c3a64c178f2a47a492c85a497a715743c9856f23e210f25e0c44f0c561692582ccd3184a100c60b43f988620fe2403c82f100d2bee57d83c5075e2f0257dcbd3076632b2566cafb159a0eb45825261a4b2496a92fc01d013149760db83faa4b7019413a52598bc6177c3be5257855a0fda18bc23f062d334e206841919a5495616c8f60a4a71c4c1fc525199e62e342018ce0a3d31e548f4524f914e1ec644487b0a49b09042ed8270a49703bc17b43fb88620fea924c4310e260fea923c1af03e1491631580bb0581490e3c086c70e6d490611a923f81ba04b2182c435060948f62d685f4a2ff0c048bbc6770ce6169222bc44308ad320e11e809d05551176168845c98db16b422d4af19e5a045c7b9489da2ee22745728c6b079231b2572c3af076e320a44ed17715e22b941d88ae6908f348469785431a4d1e9622386170f4a1ffa22cc03d08b1204621886b10d6a0fda3ffc23d01520aaa22ec5b30c22110c11e809d007a0aac3ff845c900b222442347cb91121f2a400c8490f9b20bc3e647f78bca45fa3e0c5bd0bb6482a373c4c904621e3c2ae865f085e03bc1ed888b1122238c45c87df102223843e088b724760bdc08f81210d121a2c15285d100aa027401886110b520aac40288011112231c3d1889d0fee003c2c3825d02fa1b9c100875d033a1c041fd523b8cbe10bc07782f4a47303f409652378f0e10ea91ac55d0f1e13242b8475581ba035c3aa8069005948ce22184598b661162918c5b10e5a18f2917d18d0fd148b6226856708e948ae05482a8902f234c40b4131985e18cc695412b8262081c095514ba45616e42da914aa457407c2d89020a4533f9c13e9046a44f054c2744381885a0e02040c03708b20204912c7ad108147be21491eea44700dc22c5221889a01ac0848474a43f0e148bf521d805a461c195839ca43702c424f5219836206b424f52178992130c54852159062484e4718810a423082410c8128a41f3e4413e8f9aa41b22343ecc8db0fb1482e387870d0b4948262a28c2c81d73fb4826827d1e6d039e073801301d509ce1208272a40f02c4250517f848245fa902c5bf0c11480e0ff811ea4031c442aa8750a3ff197c34544bd8ace042425e51fd8162128a8fdc71509c214ea8fcc5550ea547de2de861f0ca547d607e812aa3e7157411991ef0ae247c641c8893912a224a8f7c233087d47b60249193005947ae218871b23d319a43be41f58aca10c438e877c83e707cc10181f4a3cf0d3409c8162a3cb16bc12751e38ba6017c23651e184fa477e12691dd8106476e3f587ad91aa1eb28ecc66f0d2d475e1ae82d504a14756389877ca3a71e543a551d1821a03928e7c8af0fd9473643788e30f9d472e145824ca3931cac31e51c78f3620fa8e2c587115a234c44c51c3847200ec16b8250a38308e41ae82c704a146fe30882d10c7146f607081e103ca08728ddc4590c7a46e642188af918e22ba8dbc35d0e5a1b323ffd1b70ffd1e863d088c10d99215642a91b791a620fa8dac1cf019d46ce2db804108b946c6347868d0ef946be09d8162a35b089c100856f0fbe238c44551ab82c646a63f787c991661f228d3c17b0dc2066437e91a58faa225446751a38cda1a5a8d0c6210b4a009c160519f8cde0c128cec42d02f21b8c1c186fd103e238c46451998e2214ea31fc44f233118ee2ed8293071601b413a45778c7e15dc31d469ba32605d234ac6950ec61a6a8cdc60f0c79466631580bb0941465e38d83f6a32b15ec2f95193828a050c10e44bd8cf212f28c8c4350605456e2b3867909811d560f081e501ae08740a1915a8ea71d4c3af8754a2b70904071802d03c207948ad5171848a0da48b847fb8ace12f23d4c7a90ff51fe63fc88539112214a42dc75d0d16238447188b49097234c42a479b8f36212a003c007000a0d1c42d518f9096234c451518d91a61ffa8c5c84d10ad21ae3d0886a914b173c235479d8f3a229242dc3dd0d4a0c6240dc7a1103521363ce884c8f4b124c3d2880485ff10d417f47a58f4a216a3fac8d30fe9206640c88c710014626448865991721f0232ac6590b1619528c3c187030a00b28c2c56501fe03ec01684e30a7614e431384a0a3071c440d8853aa3031a5c2de8698a2ff01c413a48d79052238c46b443d885210f28bec365028e0cca8bdc08b012200b28bcc0c502350e9e1d383bd074a0ee45e043a7a2f232b41d38bd2a2f30eac1e08bbca2ef45dc8bc83c307562bca8bcd177195a0ea45825177877a0e941dd8afaa2eb3db416b9084a2e73d847fa82d11fb145c60a386b5066545be102820d03e145b60d681b1094545ae103820f03e13ffe1c283d2849b08e412643419ffe458c1a09019067a440a804c7670ebe0acc1fd4fffa0120d4c19d834f1ffd45968b28353069e3fda8b4c7670ebe06bc1fc434186820d5c7fd51679fca0d2c8475163a012458a87fc147005a168419a5009a0120d1c1ae8ff8a01340241a190fea2cb3f8c1ae90aca2c7400487e834b222d458685d86832171457e1dd83bd12694576034915b80da08728acc2cf05aa3f628abc2330875) (ReplayFast.packedGroup 6 0x1f643f052fd8fba237a8f9c60723e54bee04b812aa5f3181c34a52f781fe04ba97ac1a90e160faa979c0fd24814bc60328272a5df03fc25f869925db12040975203a406076a975c5db04e54ba60bd8198a5cf06c429e52e5841e04a2971c1a50a8e4b86382852aa5bf11fc09752dda39e18f295dd2bb0d114b6e0dd871d0a794b663eb8880a5af089496752d5a58e4b4e41c92d1912615ca967c79108794b363e18838a59703f48c852c9887a0b7c4068836a58f1e4c21e520da41a076a40ac89310294b1607e92b2a5871e4c21e91f10ae14b0645b868aa56f1e4c95b52bf816203a295ec7110a7922f641d88bca57722ec2b952b98faa20e295bc3c5107922ee44988baa56b03f415692b38cde4642958c67923210bde33382f6a55f02fc31782e68f8b04843e2868aa55b21ac42252ab91822232954c2851fe54a9e41c889324e9201e40387e6a54b1e9c44552a380c2018c10e52618f461f9292bc5bd0c11495610088a0a497047c34487c58f8a22f291bc66d097d48ae00d8098a44716dc461521d8b7a49928f9c66d0d31479e7f385b71fed47963c291e18a924a828e4c10105fd47063378300a37b054c35f8334a3773cfc2d98f30a36f1cdc2d887388dcf10c43734c178482305a3aac0490ea9461607c9184a35b01248de51a1886648728cec55d235945fe22191ba860709041815179886a45fa8abc24124c102062218080a1ff00d48f0456f8f1615ba636c24323412b962dc91b6959b16c48e448eb885247ca474c3b72339239e111917891cb091487f48e3806e31b23d2c0a90f49238616a925491b710bc92548d9886a495a46ac3a915c9234e5798acc8f8309043e048cd885248da463c443244522e630b922a914b111445248958b724702444c23923c921fe02091e6849308e4124443f885210fa17ac42f05e90aae11e82aa855308f415445718aba15c2234c44508d111b6222846c870710b41c1425d8476097212dc23b04b50bde21782f68927111c249437f885a0dfa127c239049d092e11c824a84a308e41284319847e0c6241ec42922ad10ee214843a887310a421c4437885210da22ac44308a9137622484dc88d7111423544d98892136226dc44909b514ae2af852a8967158c25947e3907a1f8a41dc83d107520b641e882c904f20f441347d7907a1f5a3e2c83d0f89080644a82008fb722543ed485f912a217a417c89510fd1f0e44a87c28fab22543ea400f905e003a3f9c82f0fe51eee41787ba8f6720bc3d947a391121e8a443c889110d1ee644487b890db222443648b7917222da42ec8b910b9204e45c8812901b22e44064873919a21ca30cc8db0c31230646d88d89057236c415481d91b62072405c8db1015226e471889a8f4f238c3d3487b91c621ea437c8e310dd20a64718828903f238c40f48b391662302442c8b31109220e463888290cb231c4324859918e21623dbc8c70f6d218e46a88629133234c44c479991a61e62434c8d310d11d76475875c915723943ae48a191d21d7244fc8e70eb9226e470875c8c3322ac30c45879136161a44cc8990b0d1f9e45085868fcb227c2c342018fca08023f1c7e704011f7e3f182008f4f1f7c100400f8f4e003a3d1c7a3001d1e7e3cf800e8f331e6400751d7847216c48eb43e788560f9a1f4c42b07d10fae21583ea8a53157c29445158ac2145228cc5610a31145e2b085168a37158428d44b58ac612d2248c44709211256223849489bf112426f52a18aba15ba2b5c55d0ad515b62ae856ca4ff159493f5275846649d2937c43124dd46662b29198a4b7090492d4bc184862f02929c43124a5487e2f2921ea46b08c491a529f8f2647ba3ffc6170ffd48662279218a437113c90d52278d7e489a8fec44f23f946ce22191b2a38716d48e15207889e481a8f1c44523c547ee2b291faa33f10d48cf51978862465a8c1c55523050c0621a8300860f10d418344c18ace130215dc24305750afe12182be857b090c15e45378aca14da252c44f0949127e227849e893b113c24e517d848a45f225dc567097512e62b384b8897f159c25f439b88660e6a1cfc433073d0e8621983a087fb10c41fe43f788620fda1fac43107e909d6120827484e309041384277848209da160c24305810cbe122832e8667091419944e988a213a2137c24104dd0e662198398873b10cc1ce4337848a0cda198c24506610cd612283348587090c1614475889a11d2250c44f0941128e22784a28a7f159429f453b8aca14ea29cc5650a7114f62b2853ca2db113c8b6527d889a49f2922c243248918ee120863aa53b011c92f8174a53716fc36e52998cde1a6294bc12f00d209ca94ac1952527223c3e8c8cd0fa10c0e13782750bbe0c0a948c2ff020a03f404c47e18fc20802947c04108b54a360b1880108b54a2e2ca86dc8ffb23343fe5289904a21de44a8876904323344105287835e07aa461c6cb08b62014461528582722bea941c7cb11854a0632086470b4949fe0dc9198a4fb01c42f28474a4f70914389870d066d49e608281010059116e221845aa4ef165c0108272a4eb15743c9856ea4e73eac85b81cd1efd40260db9008a4e310d407e919e8fbb20f43ee4bd384662f4a937c71307ed15ce2ae8572a4db19ac33485a4a4d7223c465c8cd11952bce579926b15920ec4563526b87920edc5de4af38796)) (q (ReplayFast.packedGroup 6 0x10cc21a849d093e51d62c9801b04ed51ce30f91fca8e3006c071546f813e1fc43dc80cea8db4d9c128452d8a5a47f2a35c8250faa0652a34c78111d1519e218843328cb054c35f8336a8c7187c3274637915e18daa30d4510195517e00180050556206418c545d886210d4a24545b984a0ebc6045459886210d4998545782c24a0c36554558d6a0cc2a29c40318f145fe2d9917ea8a31edc3f6544f88660f4aa26d2892821512e5a98b51080a2d72a24c0af057546a60b091a91111511e2e7805708d9511601f81612352093aa21c5cf2479510645987eea87f4a2428d43b3a87e0eb41d98ae6a87f2b141d78baea87b10cc21a943b80ca09baa1cc417119950de2158707113550d640f8830a60f1e441179306a867010ca18c45526360932a17c24304820c0235cc6bd0d7150b63838738a73f00b493c939ea85700fc12454298d9e1b548bb5427a3220c1415882630b4950963b087710d25508e370817b0a35508601a82870b720d5c04291db049d507e02a8037010a489422b541d8dc205ec3c5822d032a1f3c3ea886f119e146c37e8463283717a4245541983761c7429d52ab8f0a4aaaa0bc0f901f600b2966d2cd087d50560d1870707d1504e37783a0a6d308c42629368a8231bac0c18382a81f15240ed540d82f61b8428c540b8fe61f9aa04c3090d860dd2a03c2871fe550162dd845aa807150c69154019e5a42a41458fe2a7ff223c44888cb116e1bf43ad8684904f15cc9fb8827112d4ff68c3802d063a0e729fdc32107f147b6057824323d94fe605780e8a41b483495053eb876e4faa9fbc3b702f21b8c1c153f59f020b5c7f953f39ee60b5c7f141318262349a9f8c54315814fbe1168198a7db1b8437c53eb82f24f8a9f4c1ab03d505460a8814d04394f9e58a8549156d4f960b881eaa7c71e2c991c22d26454f86008801b01d14f7e11584170f0e0eec21d53dd886206bc10e536f820e19b49b7537d835e0fea963c75f0e2e1c6c8c085a49a771e3c31987050a861ce2555c2bf0ce24df2404c8091a522aac69bc4c31a212aae9638d2c95432a846a58aab098a34ea550caa10992131c69b4aa1954e130c55053d98cf2042425f53d5859237929c9cfe51eea0b2483b447b88f611e414e52f588020a9c97a532f86724eec1a05325815e0bd2406d39308b5202696393d1046a4c3217ac621057d0b7632f8401054e0b74404880d242620dc17a81fb259d4b1e3ca91f327aa08d43ca9325265e4be432093d926aa33846948d1118ce33cc61982330cce03dc1538401258e4f6e90a82f4a7b30afc05980af02594f5e11992c6a7ab1e546948a9b098a47cc688532fa6e64cbc9e8d3d115354f4e0d79252a7a334a42648d2ca47708bc91d879124264f3e418843e916b226c45a520384461f0c3ed9202a79b462408f53658f1e08c49b253cb83061bac100882507010416082826906094f26118931902414a962ae817b254a15ca9e3c5c30db94f1602a825ca76b19e49da53c385fe4f0610a83a0a77f1c1439c53bd9a5215245c653bb828e0cba955d2a125561cda9dcd27906094ede228844f0a714ed60848304a76706bc0f753b1897a491495853af803a05d29d6d3a303314eae19a839ca75306d410e53a78ebe1d8c9d2c53d041e1fea9cdc7610ec64e6a97ed2fd03b54e8e3e887dea74316b422d40e1809203829cfc2af23214e76107853ca733097c18082ff0ee24e629cdc25f060a4e6610a839ea72f0ab4958c10925614e5606587bb10914e4e2fa93918f3a21029c6c1f322d607c49c68128a71f1dbc3a8538d808e02349ac538b89121a6298ad315087d4e2638d82b507f54d2e218934aa547011c951802ca70f4a8c04c5385a5564a829c1c20f025d4e063e8937f906a10fa9bec62b0ff54dee3258696a6f311c425d53778fb2076a9bac1bb07f14dce32592f8a6bb0acc9ae537190e6223a9b7c471097d4db621e81db26d71f6c41c536981e2047a9b3d31b08b54d9632e924b81e2492a9b1d0e905aa3fb28ecc7950c9647629b0c86f111615ca9afc26926bb0c9c016535b82ae06529acc1ab035a00b29abc1b3043922d645a8688a6ab06bc9245353835605a40f752938ae64a4c0cd53518ec21da43a848b18f7622c29a7c6070d254d361539076a6971c5c1fc86b98d721df29a4c66705e94d1e2fa93458f3a1faa99bc1af266d4d0e01e80cea68318a4161533f8e360fea99ec0ef0cbe492a99dc41d0f0e10f2332c4110cc94ce6077811ea3ff224445b86591116484c077865f23fe236c1428120a66f0ab498193358ed60fea999c1a30e0e0faa998c62105794c9633780fd0d324c94097532f81ba4bea996c2330f2615ca995c787265310f439c9327918220ca992c295233d4c8e2b9929303314c063c89300a6430bfc182867305814c7e03a812ea63b093c98dc7f310914c668c485728f7b484c3de40918122036c095531788764c5695c8198a627461c1cf53118e3a14fa987c6070d314c3604b92f6a36f19242d248ad81b6035401646e98dd6060c28d46658e0e068c21585490f0a089c2ae888b111a20a43ec88c107d60fa40ec81db0e721cdc8db809d0c221a9409c8639115a463440b889905520c5c374866511354b0e26492c2a61703bc98353098092038a983c43d259a047a982c0fb025d4c0e1569190a6034b5c45e8688a5ff) (q (ReplayFast.packedGroup 6 0x4f3c2448ebca79f010c9b3889498c3010c1878c6125b309ec6bb52d1886210d418a4efb886610c49dd83650672010c6bb830f04f609f46b84ec5861e10c4219827f1cb2010c77d93bb06723b128c5c6f70d953bee6dd8e591df6462a912d2d90331462e021830f04fe3b1277dc43108660ce41b083310d6a3a0277cc431086a188418a4ef385ae0932566c61115993b8e28f84949db3173c02b85f30106131c2354ed19daa092a74dc0571d353b1e2e78eb38d0617ca757c083249e17ca751c79b08d53a6e254846a9d0b0f74a2f4da19b1a3bb46d04e358b9e17ca70ad18b0925382e09d91af0d9a151c26f4c6188663acc8b88e84861f3854219843518c20c3c92682951c16396471a8043006e358a71acde51d360ce41a7833d1c6a3a1a74dc5bb086610d49268279052a093c3f88805118e35aa746c13b086210cca3383370d6a3bca745c03708b648940414e5d8b6e0d5c6c14e3385da0b8c31082c29c1710cc21a924d05263932428c7a110a1380e1468037109221043d9879d010a0edc91e4df9876e0f246014df58b26195a6f8c431086610d415e9475057537a63d886a6861f31841878ddf9bbe16bc2d68df49bbf3b1c2dd8e08861f0c3c73c48758b26193a42ec85d10e9161e1bb8db306dd0c3e70a8de5061e10cc13c8289051650f41eb8d70861f0c3c6308e58861f38546308de5061e161c6c14db3886210cc6bfc147066d35be0bd93ed1ad346940ca4bab8c3e481a1d9c3b31755238e0218d69049d1a9e02b80848cff166c36e4587867238d42c38df5287e3a2a2c3c587067238d46f4867f289e37b233fc33b1be1161e19c858706860cf4a278ea28b0f38d474d858704f20a2ca1e8d6e8b0f50cc16294591c660b1c743430f861e161c6f283391c6a0d2c72445879cb20c3c33f86a71cf2161c705804311c635fca1e829104f23abc12786f71ad31fac3ce944291c7010c14592d108b5161e73c8de50d4a10c421984351b0609e4145826f04e250f42c3801b0b2618441618d688cff0c3c33f8e091d36010c70782791aed19fea3d867f1bf23a3476c80431c1e09e412787f1100a48ca33fce491c1e09e433f8d831c1519fe707827928ce173c2218431086610d46c18e030d46238c13b85930b2a0cdc0118147058636cc6ef8041047a184433f48e3888610c42198435009e006c00e8065066e358c2cd88e3058620fc6ef823d1da1383e2188433086a09bc138801d2915360e0218d77a6ce093a187c431086610d41878d771cba0ce47248ee3003a019419b85950d6a09c47658d831c1e09e401b9477049d3b8e72e8e59086610d41378279067237940218ec5a6ce222272ece491c6b10c421984351bfb0cc41978595003a09da6bdc43108663b2ca2a8e8a9aef10c42198ec71c123bec77c8e9b00861ad419883391d7a0b54a36430f861e39e218ac0af05850c4e04e80ca861f0c4c6f28e591cfa0c3c7308043062a09e46bb879b109b20fc22d43159dda010c18a8d69059650c218ac043086610d403282770b260c54a184587861e010c2218e5d047e10c42c387e7109a1fcc6bb82791112093419e82c5059637f49228e35052235a26bbd47b086610d41378271287a013c00d85931aee35ec25084a711490c3e02184431cba08fc246860f1bfa354c187867f8cfe1f9272ed47b086610d42e485cf04ee01946bb4dfd8ede10c43bc8433086a0b1418a85930c5a09dc00d82ba9aa7010ca36467f900a116a187c43108660c3c1868ca0862b10c421a82c505960af47174313a8f610c421984350cfe09e4145826f04e237d46fc8e0b009e006c2c985c9006e0b0c6ef83131bfa128425388a50f3620fc46343138c22110c11f8431086602a422d883f11321e6418a8313194119fe33f86a7a8f6397233fc4271d8a37d46a98e0b0d4e19fc6fe46a7806e173c02b8445047e183c22d883f109221043cd88990f663b8a33fc0371aa6173c02b8445047e109c7768ddf0c224f3c45387e50be617d435686ab0d4e1e2433f88a110ee116c41f88490f361ecc236940d010951de3f893cf900a231a762c5cf00ae00d49e794770fd21fc43f5879b0f621e7445280830be6131c7625477911250fe1a18eb4a79f231c968c035086621243f9888906720cf41e98e4c9ddb10c421a8ee98c5602ec1614ee38f3a229423686ad0d561a9c04285f30bea1974a06878910ee2282768c5cf088a3b4276ac7ed115e18e2768c79b1132229430b8611094e12847714cb58c2e124a659cb13196332cc65d4c619c2a51ec3bc8219097e3184a3e947698c3318470a947b086613b427e947d1cc232c476a8ed10a3e2c346918cb502f64fdc370943e99633854a3d82190ef212fc2198cb119da2c3468f8d231a1632d43c6822b27ee12a4968882499633854a3d82190ef212fc65884a91dd132c62198ce91a1a32c46888b09045a1e2c1d893f7103e4f3a774ceed0a3e3ba2a41c51f170d32ce1d783b719e5318658584331c2a51ec659817919d608ac2188cd928fa34540d4843518c21de410c8427097e346c684948327ed522e2ca8336a913182c903548790d621429a3c5af268e2222a42c5b90696093a8edd1db0499520e41294818ac603dc1004a3d947a0ec451f547f8f362292a3ec76f042213b427e853aa8f710cc21a94798bca01c413b51a9807e0d540c791a8a8ef) (ReplayFast.packedGroup 6 0x5fc099884b013e1244420879d108a221445988490f7615ec58f854b0e521b243978d73279316b414585f48e531bdc2b28d1f283a2c322a5c09f0aca01d4023854b0de61bdc68f8b0d27c6065c25487cf10de146a2a5c6c90d961ca419c8175037e03242a58d49898a03c49e44b1f9cea396c01e8e7b0b5a116c41f851f1096027c2488b1f08fe37ec2548e00963f39d472d8583007a39ec2d6845b107e21a428f84d909be05fc425809f092221043ce8845116621243dd857b295a230c36485f10bea1ca42b28d49163e152426183bf264601fc06454ad9cf61bd437985831aa252b2761c5670ba2173c70f927d1d8552b6309855b0c2a228443b851f09b2137c0bf851b08c6122a3dbc1cb022a1edc06454ab888e527c0a0879ea953159c716927d1db9529e0a383349daf159c2e885cf1c5249f476b54a59096213245dc8bb0d11528e2d7803b04a152862838dbca93f147c18843698d6a051c1b48334a91b16ec6d253338aca159c90d52838aca159c6854d3f8aca1d242ac47b78f6e020a440c05f0ba611aa435c6a3250646ba3cfc86b0f3d21f6116878b254220b693586fc8d5715948d786cd0a5306fca4640598d4a1f342db8443069a21fc09c86cd0d9608840d286ab06320c5c2a38529082205e443e8881104220b43f193f700b24cca69ac55b0aca159c69f8d350306503407a949d90e61f7aa4dc3cb234d5266033922c8f431e844224df58b1237d2a4bcc8d16aa151464554958b6e2bea54fc11709522a7a566c2d11599524e2b28567093e1274011859b09d152462b28567017618ac252548f8d6a0cd2a46c7210ab112be2898511096212bc92a548b89fe1d32a43c4c3162103d607980f50f3151f646586fca8f71594a2a54778a8a2c32941d2830d992c860b881ee963b0e741cf831f04ce169255dcabb28ee2c742a48b20a8ef15142a38b24a8eb1db43b2874ea69303dc9a4546d8aca34542a18d1ca8cf515428753db8d861d3a8f7c79323de03dc33393da8f6f1edc3d752c1a58210fa345c8bb0d154b069608836a64f4c9c39b524b90921ecc92586a6a8bf0e141e7545588a2489aa21c361049d492e420879d10921ecc41f879b0b9e3b6474f80570be6020c32e82292495367e6cf927d1b1550fe2b285672863187c24e542b986a30bc2a18c2c8e771e1439d53f18e3a06ec1fd53298f0e1c149944c618b663182355c6ab0e0e0c629e7c24105354db693586f895772aec9f88abca3ab1e548ea52e5a72217ca96cc20325c94b4602f825aa55b176c7214ee3813e3b8a8e2c4dd001611b2753d1c51d4d466e24182a29e030d7416982509df71c4429b4ef98c42194a765c2d31e5d3b268d582509d8f187c2504ec5857e164c1394ebf8c56128a75ec5a91d8e4d141264eb5822e0342753c6830c713a6e04f8e9a9d3f173c02b846a9d37183c2494e998b9e3a6a74ac4df290e2292743c61105a2320a721c38504e9377e2e893c49b8b173c2fa4dbf870a0cca6d7c7690ec236a636b874c9b4b010c1284da1807600d47804d99856606dc1fa457982820d0c18c8da104a10aae01f83dd02720aac401918d10361fa418c857904a1365601180e89b0f4ab422d47e786d6513a12bcde50146396402185bb0fce36bc6ca8d871b32390c1a4813904a21fa43f887ed0fe6205c3e588af02c6074412b8da9063213cc3568da49b5f36bc6df8343069237126dfce510b76010c7534daf8b76010c6df8e8706b6377c3f887cb1d2a074474c47e78b76010c3f38daf1d3e3a9c7434e9f8b76010c74f8ebf1d4f4d9c6ef4e9f9b76394409c86a50b76010c74f8dde9b5f1f9c2dd80431b2a361c6cc8e431b5e04e412886a51d3f1fa43f887ef102e1f2c459831910fe10443664e9989fe3a6274ac163027613bc74a4e8d9b661be2736c89b11921bf23f3c7e71b7e0d8474f4dd9804603926d5c5b90d4a093c18b8da1902e1fa26c6c02305853176112936c8fcf0d2c1a48dd88623050435684de84b35204450425787ba36846c68139088610cc21a81d10822100c6d4919b1b561d246578c5d06220c3c11d8431086a096412b87e70f32182c04d82c29c870b1416382d51b1a51646d54e3b8c3e195a71bc5bb0086116a6efc251058a0b1ca2e8e2e9b9310145fc4db3907623426cec78d0df2365e468883b087d35ee3c6843e9aeb107460c40598476028402c800e99432d84652840319411ea63d488488a5715f418b40a39bca0c2418780a31bbe16ec2dc85b51b3a35ec7658ec906720d9c1b48ef91d4e3ad46e48e3b04f600fc29582c728561fc43e58161031e12246ba4d77803603926acc0150046038a630c45b237218e2051cc611b76028c72c830f008609ec1aa8d768a5704cc74640a39cb2318476280a2884f015474540a39b76364421383610145109e21884331d02393435a83670661028e0219467084e09447368d590145109e162945d1c5e0b1c72840a38d4604ec224830f0476109c3f487f10fde21a43e588b309ba137c8d781610d961b34370817b0e0a151c0d282210f021bf48d388cf00aa20bc1008799014614aa630cec51cb210cc21893bb06ca0ce4187804318c223143f9824f04f63932630c043086610c49dd836506720c3c63092d91b2d3186219843127760d9419c8db30b361a741848efb25a231843668ebd1c6e1cbc2808e429d7b)))) (q (q (ReplayFast.packedGroup 6 0x4eec1c28d551c4e38847098e1d245a02a4163835d009e019c3648d67049600d43f487f10fde1e8c8c687b1116604f409f87ff0552021404183df01de08a43f1875d0dea1b2a34ec0491cf617442e794a90b9216bc3db82e1015e3884916804f00ce38743648d6706ba00d412787f10f62474404145699cf6379c2d78dbd06ca051ca3d94a1001e1ddc10d85650ad236c477a804928e63b9c4728e2d04fe05d40f48ef70a3e1a74170830526491a76760947b1dea112411c876d0426391c1fd8617058e0cd434e88990fca1fa4436824d000a137a472c3650eda084c1c287b707f64eea2b4c5691b7a0d941c293bb001e1db410983fb0f6e364a42fc29124b51ede17087b726491ca63fa87aa8d9309fc1458d668ad339ec6f385af1b7a0d940a394a10eda1d9410987290ad201240ba81e90e9e217c16282e101ae1b241fd88e527760cd402783790b361634327867d0be6228c45487f50fe609741258a9f86ba387242fcdbd0ad2528442f81470eda1d94109804902ea07a41fd874f066a22ae2cd858d0cad217e00793251b251ede057804906ca051c122838522fa16840168261079d043e2b3810e8f6b02bc15f47298eee086c1824709851635b2364c27f1c2d18662b2856701621292309c21b041604ba2b4c00f1b2514966c794911b4511761dd8459832a4ae421d4311a436398a173d47b1cdd064e772851f1de1031e0b880e6801f003ca1f8dbd0326031c0078e7b292237842808e0705ce14146fb42e78c220b4404e85a9088600f41738e1109e2381422c845d107e212442183db10d21eec4578369019e18f46f58547062112d671e927d1c250b9e2218acd237211620c9ce0d018f003c73d84b50a4a0b9c6eb8193018e524c77841938ace17442e78192818f031ca4884d90b5e08e42b285670ad2182c24e40c7813a524426c803b0b5e15942b387b50fd20934a5181fb04f209fc19c8d811c56011c931810d018e06fc24f8585804605d22b4c449231a226464186ad0d460f6c74e83691df9152e1c2826e88cf015487f42e78a4a184404e800f292212d426c803b1cf616bc11c80bf05ce15942b39493093e1274737801b0b2648b472f85cf089215942b38c2d185230ac26a846709a64982292c00f292238c226cc2d70592391225ad43f001f003c6de8de7007639ec2d785091cb6116c42487f31caa12d42858e82896b0b4c1ae94a2891f051c0ba44698952220212dd39108b507ee2d791ca83273b6c93e8e2a82fb1884160410f8ba2173c6ee927d1bf503261198793254e10fa007c0bf1cf6082c109855b0ace52840078dd51b9e353c0f68ddb088e027c2d5810f1b9600f422d883f109221043fa884b0f661eec3ce81cb032612542c286130c2a07ec6e6927d08fe36dc6b0805501920a143cc923d010a09740be86f30dee1bd46c2819483f7376c6ea8dcb0b5600f422d883f1096027c05f820b042607b40c98491095237420c9c1cb0b5600f422d8845116620fc3cd84471a9e156c2b2851f0a4a374c22892271b8208fc35281930de61bd444c8613091e228443b81fb0a2a146402e846a83f7159c69985451721072e2b385d10b9e36dc93e8dcc83271a94364872f1b8d05fe5c685451a51043e2768dd30a3e374405f821b041615942b38477090a37346b08129153d003e2828e75294239ec2788e5b088616b401e800f021e3b8477386a308b620fc08c8899047237fa08cc5670ba2173c711927d1d99043e73d85ad09e239bc01e94a51dc5003e00784f11cdd003e2c1857b1cea528472d803d1cf616b42ad856708b620fc434817f1aba3b9c0c98d7d001e0c4426c84df001a002c09f9283021e388c08ad27d0915032601e81cb022a0322087c83f0fea00f41428ddf04b61edc70180f72795003e6ae803d0b5a116c420879d107e1fd43cd857b0ab6159c3848523001e3a7c766927d1c4601541428ddf04b6507c2fa8e8b0be61b8c32f81790dea043c08a9254801f148c3848d5d007a16b422d884110c620fc42485850886156c0fd84691a2e135400780f5013a0462007c56709aa1ca40078ecd00aa49f471141198cc235742ad8d290de61bd445088ab10be080430c84b302321a0c267446990d2160c09e84dd02f62c3a0fdc6610a461c2401e85ad08b6211445988490f7620fc434879b0b06150c36486f30dea226c450888b10be07ec25a854b0a262c7a0fdc1fb01e611a42b9454b90be08042b484b2832752840bf8ee71aba39d472d803d1cf616b422d8845116620fc434879b0b0a160c2bd84430ab601d42a587090a4611fc76681930cc22c7c26a85110a2603d475585430d921bd445082010ad23b7a755c55b161e34a437b86f5032e36163eb875c963f160c2bd91c48e531354233879888d300f42a28728832711fc76680751aba156c2b3846908d6144c02d8edf1a1a2c242b493a30325152e01e85ad08b6211445988490f7620fc43485650ace0c4426f8e91001a04cc68580470aca152c37b8eab06ca3b7c0ba8d1f037e1ca626280c88a971b243978eb882ff39d4a508e5b007a39ec2d6845b107e21a442585830af6027c28f849109b2137c005817f1c22152c6c2847f1dba12a4777454b90821e7442487f30f6600f42d6828b279222242f987b7010a1e241e18d6e82ff160c73a8e5b007a39ec2d6845b107e21a428f84df09b2) (ReplayFast.packedGroup 6 0xce415440c18afe010c2d6813f0a0e36f422d88490fe6093441f8119027608e4053844500ae3a2c3cc80c11b2515fe0538d890afe37ba2c0c1cd02c515fe09f80a10b5a17a4007803908b621043ce85f50be61e2442487b3107e21a43cd81190276029c36180590ab635442bf8d6500ae3a7c353846d1d1619740c5818d0a224fb407888c911a21f8c44d85270d52137a2bfc1570416084c2b3829109fe380470381ed039e2ccc2618b348ad34fb425ac86f119112561aa824e814f029c08cc4ef1cdd029ea5081191cfe010409f85ad08b620fc434884b0276125405384ff1c0d029e2b294731bfe354405344958aca51cc08c84b5092a01042d6845b10921f3441f88690276016414487090ad2058c0df8d3f1cc639d4727949f05530aa472545698512393c02c82a909b51256020813f0b5a116c420879d108a221442487f30f9a02fc02c80a10aca17d42f987890afe51cc2e18569027a1ad436e87210e9212541aa835b24963a941548d728aff04fc05085ad0082116c420879d0bea17cc3c488490fe60164706824f06aa0d249258eb11d3a0aa46c044959bfe381c24a851f0a9915a609d8163049e06fc69f8494896b528419c81190b5a010409d845b10921f340b181bf1cfe34fc73a81d11ca9046608c85071b7a04ec25a44db8692392a25ac5071b7a01042d6845b10921fcc3e684b5027a058c27f84951b4a0b5472a44b580b20e1424ec36707a5125670381d11be504f609e8deb06b63a2209ec349068a37ca08cc1191c9e0a246f341198b5a141c6de804108b621243f98de7049e0d5472740598bd201646de800f1b1637742788e270b5e08e409f84450142127471686a3092a141470f84b508b620fc2808869113238a430581190c3238ac711813d293e386224ac49d1c5a01646de8ddd092a16bc09f8e1b05121bdc28288e31c3d127602c94a0892b141c54f8e2c80b3127470f84b50b5a116c42288b310921f3402c8e27092a38a427f8e2d09b60d7c70e44db8d461aaa24ac13f093a387c25a85ad08b621243dd883f10d2212c02c8e270ad235542b28567014e388ca48849f287e486c709809b1c56362c16891b4814f156c2b285670a3e136c68f84df1a16160c3548495161a348c053822d0f1612ba24ec0591c4e140c71686a30b5613f4714813f088a02842b285671c4a15fc71194912666384c6c5823d093a50fc3058e2b05a23a9a2bfc5650ace12a428f8d0a80b301642768e1e80b304fc22285ad096a116c42288b310921f3441f88170aca11449138e19047e13442b48d550ab613ac2778e291c5a0d3435280588ad3159409d81391c4e515470c44b580863772154c29128bd072e74f88530fe105761af875c80b321fc4618afb0d9a0c5c0e281c900b2152469a413f8ace397c93e8e168233182c30786191c45043ea268516814317242e885cf027e0284364949902ba36f408781cb02320d2c28394a8839717242e885cf01421b24a4c88e529321f920aec5d10b9e0284364813f0b923884087834906aa04643db82a8814304fc2e785d1014252a4087835d0ad23ada08cc5670d3902862e785d110be3b0c01b8b1f0b9a15d42be857f0b02156c2b38507039613fc277845b1dae1e8c41f813b10d2137426f851f0a460464a48815d031a062c28d88790fc601443cc80a1096905762e885cf09de1e8c27f8ed70afa141c0e5813b10be3b0c01b857508b620fc43484df0a46137442487b30f9a2c7c2e6855b02ba151456685eb16452b3604480850446014c028949d0a352396154813f0b9e043c1a78eb690bf217c23b85cf0ba2239428194a891cb04fc2e7835f1d6d217e2828dbc827f173c09f8ec308ee397a3aec1d10e5e21aa1c1c28b049d04fe56680410b9e174409f83a3163e17342ba857d0afe16042e4855b0ace2394a54845b107e212443487cd10be49f4916847f009e1b241c18e1928f60d9c3d1813b09be137457d81630f3206940bd851b031a1d74079949c90bf2b340208575027e173c2e888e52952116c42487f3107e205c1d185cd0afa17247108b9110be1b241c18e8f06ce32442f5824f021d0e0e020845b107e21a440b813915f60c5c0c58383104a13bc43b87a30a3613725c8c379070a3a3c09c831691cb2b3402088e5021d2c7e2b38d5b24fa3552472c5750afa2392566c5cf0ba215d42be8dbd021e141c02194a911cb230c22d85eb263921b6a20824e8fcb38843dbc29100ca390a365c843115e18d234ece8f24fa386209fc5d10b9e0aa409f947b0d961b24146869d0f4604ec8d4810e8f47159c713927d1da51a7634e8dbc8d97173c34e81cb0d9617441548575090a3b0c9b386cb0aea043c144824e8ebb159c64a84ff0a8a3b5a365c041090a3b0a09fc69d039604fc01f810e827f043c34e81cb0ba2173c15485750b92159c144824f0fe21ec409f927d08fe359c0c786ca827f17442e782a9051215d412787f1100a1a740e58e8f027204fc8d486c8827f15d4242813e8d9748b402780848d93159c6bc927d1acd1a76283810f0ba2173c15485750afa52a437b85051d86010c46145698ace49f470e42a98ace3aa493e8e1a827f116c761413d801e39ec2b385690ba2173c6cf8e7b0ad21744a5085cf295217342e5857d0afe17242bd8de71b7a1594a3981190d3a16bc11c836528f61db4109855b07f6)) (q (ReplayFast.packedGroup 6 0x538e2ea8608a9c3025c15154df8c36194a461c6751185537619183f8a9b70eec22c54d988462cfaa6bc4e11ae553568d28acc88b308ac22c54d38d864fb222cc15b082a1162a2dc76b0ec61d326fccdf928b51afe12284510d7e169248cc917123216924ccc997133216923abc31f07391bfe12182411dc91bee37f87570df5534637086fca99f042c10e5243911e223446588c10df21d6492154cd81660afaa65c17b25ad5326008801b046a03a2a63c097298b045414e54c388360f244665385a70a50b2a50c8cb118252828e5c3c92395528636394a0a6471e1499154c1a9820f241de8acea9832b4c1e18bf8a97f04ec05354bd883a2d12a5dc6010d294a5e9789296a9730eec9e654b78aaa4b9aa5acd690df1317e63284c518bd52ce3c58572a96313ac29f54afa5e24a9424554ad83061462990d1c5264152ae03a829c94e3132453854a984be0a6a538c4c314e15296116822914c9528639a87590df1527603384baa9330c6c1ba5481846a2c7a8e6d1cd033151f62a4841d2305517e2ab874ea89b0f341bb5435898608b4342542784be0f3414d541f8636494aa0ac31b281f494ca03c20d07414f8e0bc8380a79b104c8d453cb88322d6a413c78b045a209a9e4c78f0ae54efe3c7856aa753107460553a38b9e4d1a88bc057222e38d29cfd19303114e463bc87770ee20e841f6821ca71b1b8c1db86fc8d0b1e3c3428572a6db117c36d85c6a6cf053c10e5365a34a06629b0c78b0332469437c535f8086093a99dc76b0ec61d4231bc6370fd94b462e992d0a5fb089420e88cc9b5300ec1899451049907e60d292fd277d07760ee81f703bd066e3b587631b51065e0cd81f9032d07660fe81d8a6730d846a9532590420e0264bd27d24420bfa53ecc9714fa131464e51858b16162491c9184a63b06cc8bd4a678f1a4b5a531ca6714c64c5e2618a64a61701b413a5185a30a04b296bc22b262d4b1e05880e4a58718cc67a52a783760ff2952c07104e548560369214a52b18cc5f151c5820247128eac78d04564752949c22b23a14a0e363936d0ae5455e5f5915717a149863c086c70df1492e0328063074148f63c5822d0ae5489e1dd8b9ea42b0e2c13a51d5a7ee50d421d4f1187622b4245fc0331e2103d607a88bea3a310eca3e8834a39708ac8ab51c5815e0bfa8dad2950ae546ae2e885f2a35308cc8ab51a1828e0cca8c5c215024d461607f867aa30749d48f8883ca2af1e4c969883ca22f493c04140d182f22b32066c6e30df9000e0688003019943fe09d87989873131461c4ef7a4d615ca779c1af07f139b63718e6c9dcb03f417f4685912222dc3424ee38d8e0ef488b4edf85f619ea6e4cdc918333b7c20b83ff18313b7e606840b184d3b7607e8235025d3b6e05780e49daf30d4607840518353b461fd937d036e03a26e4cc011b922fda761c04501c93ad611a81ea9d6705ec9914eb1a5ca116a756cbd5084a2cba755c60f22fd3aa60b1800d019d186609c86189d4f232437c4ea58b1a16241c28e431d1f007419b475584821d52741c20f230908fe11f94aa9cab16d476845798d5a15e2155c3450555392ea17939e9c8f45dca134e45845a4a4a71ec76b258d38c611692a49c5b09149af4e2b8b424682714c5ab2315353e1178d4e821f060c0874e278b523aca6d5c34b1b5538960188eb49c474fd487b4e21898e4d9270fc227281d3876117930a9c3750f48ab4d618baa358251cc2271471217e118885e870716bc1c14e1980763bca24ac03f0929385e2d6928e9c2710c48ea4e07807a116a701c42f2901377e11793389bbb08c4961456f8aba15ba6ebc78b11d1356e0c38d5a9bab106496b41fb806a07ea6e9c2851bbd36860218da09b971044a0a4db7844a4cea45cc23d117120f63c9883c9b4b0b849924da381fe48da6cfc565230527ee101820f0259277e2e785d120d125a64fd8d9f13be100c4b44d9f880a10744a549fb939627ec208894e9b1f16b44634d8b80964afa6a9c5bb1aa536165eb84c517b9360611a938c9afb17542eb877c87031b8c1c04d79815e02ac8c84d73836214ea6b3c7710ed61b049364d618c3616f42d2406b80d608726adc265073d355614694069a9f10dc90a88da9a7f08d407d821c9a6b04e40534c8386ca07ba5c8c30f04fe09ec7564b33861e09f46b54b1f8ace03fc10e4acd8456065254fc241089a17949054a398a8a4a82475c225045e08ac51c48e587fe100c5ac48e38c5602ec2aa84a2918719c42d2485f81de13249e6923490a71e4c47547e5815e0b023f1c7630ed61d2a3dbc56527511e8e11381d88ebb0ec41d78b228e131e2c9f646c9912e20ec94f46ab807e0d84435469d9dce524472346198d4a0c5a2fac78b045a4d84a0645eb86c20d346f545c98aca16062a28d148aff150c58a44db85c20392154c3670665046609c834915f5030635a86dc814f00fc8d5824e80b301642818e5a80b317a42d680a70232016406082891be636240078039039a04ec1a8928c827b20040b140c180b2046405394a10b5a010409d845b10921f343f984951be636241a8858080b3046472785071b7a04ec0608279014e016409e836728bd04f602085ad08b621243e6813d09b6364c2c08e54827b36246f9813d0b010306727857f008616b402c85071b7a116c42487f3049e0d6c1a480c11ae6) (q (ReplayFast.packedGroup 6 0x36ae09c8daa8d131e4434452d38a020dda507ca0f0ed61d8ca2f4a0f941e192c34695d0a30b4b4c94f4a0f8c36283c8c286532482037407c812b05c6561c1615185846a165c3bc876b0eee1d8c2c895410dae461407f874f01a6078c0f4812f043a45ec0a58374941f165c30d8a0f2ba6024404b812b2a8e035433d89e32baa5722507c5970c36574c0488097270653dc095954701aa0b8433d924901fe4c3410f9551141e0a6412095612ae5283e2f4862f0cb60e8c14995952b92575c94f8837116e1a1c50755d792be275451584031b51554630d80972a8e19ec09595512bab11c4ab955d38c36194c2de95d1812e0a74151812b079a4f84a9b52bb8f1e4aeaae7c8bb0ad953e611992d58f264b52609cc1316de10045a246878f221a1a6d4c7910d0e22f49674c158832100c60a4c138832100c6094b1d879a53a458e4b9b859236a25b1d26f29f2494a55ccabd15720e8c5b19533160a4f5c9678d4a96c72afc66393d7083237e456d4ab9886e10fc3c88b9a8a2b1b8428a4ab390422d8c5598ab903060e025b1c82110e64f8ca118b6297372e6c20c8c48957b557c115822515795736ae68405083a2dbaae6cce708062e625b3c0bf05c52afe5b383af157d572e15682e4ab931dac3b8802d2b461b4419283752b8f05243604cc78eba331aab6c1b52ad934de69b8d2cab8b550487e54398b860302930d26128714a0e3c592829def1e2c77b870894ff29ec53f8a4f28fa29daae1c7790eee1894161957f01660872ae0c38103fa0fa2adfc5510e9556f63638db327bd472e20191ca9b6736cc37d52619b664982addc24305c556e6547842314ed56de2628b0884bb017c12e418b83161e9a9b2c17b26ca4fb2adac385054556ce0b881f2a3c31e048f055b18da20dd2ad7c40908162e02528c41507fe2942ad6c32506e956263e688a890471e34ac448139026208aad5c0af05c9077e0ad81deab530a8c1c5829cab4f1b1c3c0822f077a50e46d993ec9f970d6c7e555a59192498287ec61b0c9d3ede7db90fd06924002ad1c61b2b4319342d25367a6ce00b2acfc76b2a9a192c0cd926c905b1e2c416559d9ab253c2546c489053128ee51d959d151a0f0c51f559d87760ef45234a3b992229dc1e48a3aaa630c6ca9883f8950b1b8c1d891d0950313246784a3d950a28f41e483b715012a165468a47075e2a12acdd59b082e1074527559b94b2105453f5599844a56628edd1db0109566620a91d0ab2f005c01280e2ab2b11c40395593863e1b02a38c01128e153ce3b5876329e556460f8850103d5563e0b381eaab1b180c3248694ab172ad41d88ab2ab131e04680558785c6165c4fd958724a54e162a49384ab0f0914159832122f556162e1864eab071b4418f836ea6cf1de43bb814b26cd4c760db931cab030e7414883a0aaff02dcaad5361845a4d82abec78d0875165e2268596aaf72dec66784111a0155e62a28cecaaeb55d45c79577880a2daaabad47d0806338a9ded3bd1a6155ce07f861b097651ccab9864f0c0a171424555738ed61d8c2a8952caae3177423a556f8fea374aab6c4e30a7d334635a83328b2f113c2cb8b7d81fe12ea2cec59d190233442048b7caad71e2c3c68cfca3a31e348e8556981f601caa91c76b0ee21394a9155678ed655961fc955aa3bf00d48ef52938f1a4a4a124c03523ba0922ab1c06d2a6d55862268771053255740389536998b1b843718cc4aabf08cc113822d156955766ad93fcaab718941615559846a0374093555780460cd28c5c2052315555607d818700e555062c49540aaa7007c00d801104ca461c0395551853a0a8c1e69536aa9f1dac3b186cf0e99207640e8832aa9b1b44669554b9ab638aaaa4c2450b4a0cac456550f87fe105420b8b74a9ef0814a7b536b960608845bd445982f611620efc4152a1e4dac0ef55478baa177c14e554599e233bcaa1c4c319d155062c5867a9dc7151c68f47e38daa1f8a63bc5b31d152d6e20b8ee28b3b16745ad840318ed167620a83ff16e1165e2cb859caa6f1de43b587770ec654da311c623094154fe3bc87772a7b02b4055821c9b0b3614530553b8c4a0afaa9cc0b7043954de92c8276aa6b0784074538384064e0aa99c31b24a654c6106839caa5f4f8413b552d8db21d3aa95c4fd0e9d54a627f84eb1acd549e10783fca9eb0814a7a552582ee0e82a91c6cf0d8154862a18c8aa4871b1c3c59242a33b15140d2919caa3f189415e4d698dc205ec6b486fcaa3b18cc649551b8d6605241ba40cd8bd20332a8cc3231de5535e2a994d6aa2f1b4436055158aa206f2a59c6d90e9920b6a5986e11059544e2a0850ea787090c1208245278554464c3926caa1f089420a843aaa1b090414c550b8c0e0a8aa84c231098a15caa83c489025554162ca859b0cf507660ad8415044210ec41a88390fa21f6c0ec550387763242a80c55123f5517e36c945ea9ff1dac3b1874ea6eb0c8c9ba4b3d967a2ce42018bf6967b10541ff8b3ca9fb1b741a054fb873a0e6c0c38272a9f306dc15f54e58f0a056ca725325a64a1f7aa7bc215025d53d610a812c9d1b0f249ef86c71d1916762ce867aa9e71b3c3a554e58a925392a78c04902e953be30d8650a9db06bca75c31b07f153a612082450735539e31287b4a9cb0884950888f111a1f443ec81d983b20652921d2432541) (ReplayFast.packedGroup 6 0x22ee2dd8d828b2f1b6449e819b1faa53d44fd8093011a122431783a3141e1dac3b1865b0ee20f5ca0a83a1048a0d9418e831f1d6a1d3c55e85411176165ca0b802d122a19344618b3520e6539caa280c91712100c7918ce4922b1504a8f80bd29be550424c891520e622f4a058b05019217bcaf18c1a922b3d5c83389e919dd22ee55e831f048a1dc4a0a862f141e196c33b86791176568c48a892120e603244eb8cc2917719e43b894150c5e196c59a9073117a502c0649543117541ce9df90b8927b066c5079072922b2454609893caa2b14041ba54e79fda439c13f904ca77f3f9413f90449fab283c0cd8123024a41cc3b5876307ae1b648e583871fa9472e3b883d7282a1b643bc876b0eee1d8c10e953f0742053c3a781e32a2941ce3b587770ec6386c1c286d90ed61d8c7ead5ed06e93c8e34385ef24a1330e5c58cc304562ada661c68713f317bc5c648bb8f1e22ec9df49f5880633724bfcf231faa0a2c13e907292f7539c1eb49758bbe09c2343c68728bd22e60bc817b1985201e30b8807117124864fc89210bde27d24b8c78f2b9d24f64bf897512f624f48e58970a06f40dca2f4bd1863649ba59acc13166a576495d80c917a1304e6098bde9dbf177c76f505da0ba3cb2a88c5af00ae4772a73c36707412e965cf8ac307922e92a57d173059645d2980d0f71e233cfc1458ff498272f742618bd6917b304c7884687917a1a1a8abd037259d2cd659a9156a06f22f43444cb5815232d25b8cb7118453d6e93f8ec6966b3d6c95d8b349eb74aec9808bce9e473c8c789827f1eb5066e0cd812aa0631714a6f4fd5a0620a147ea4f2984d20f5a78ccf1907ad305e2db903693131dac3b1952a8337283c3b58f290cde2624325954d19a6066c9c194f7182e1dc406a9267073e0ce408688d32ba1499e1b3956705c93c5e5658be107922f324c4d267141e53dc19c810d0ee252bc4c495d1073e234a4ccc2871e2d26267949267297619bca73866b0cd20e8c99d854128b61b44842899901922624a8854af941e3ca4a7b93830cde55c4af852679e5219bc3358a0f067204343b8868d270653dcab894af2be2112c93354afa9ee1a34337866b141e0ce40868771295e122c22692679fae499c1eb88d3215216bc7f155718ef21ddc69f93e0a4cf0f5c4698f2d208655c47f14fd78742091418f928095f704ec57d4f49a4ce25ec11989749e531b64af78f290ed61d8c3a682e11dca165c3b587630e9e1d3406a80db141e14041bb837507ae091418e9187063e22b4a0b95a30bba01ca794c76b0ec61d3c27e95ef0ed61d8c3a682e11e52283ca7195d49e4b0ddc78cc38506e93c562dc90fa9e133f5c78c8f151e120a0c7864f199e320a2413d8f249e333c647a44fd7a0ba0a3414082871fad57562ef848b2baa52ba82ed05d1f9e0a14803505d851609f482e55ef8db257ba81ac5b30b5a40d28a3c5af0b6a16ec8a355f18bbe09caaf7d45b1e52537a78cc27f1e31575633c95d4a3cf479c2dc85bb219957562ef8c969e533ca4326819aaae309f4aea52a98d4a1b32794c19b0b8a16f4ab88f289e7b4aa479e95eb1e154aa6af792a91f9957be145827d20a157b6280874eabb73cf41448f0aaae319e424595db046a4f84ab84f298b7a17145078589021a3694aa080ff025e4e0c24594af046a12dc7944d95802a3652af5c28b04fe3c5a794c5c50b7a1dac1fd86d70b4e0ce43b1874f0a821404275837707463ca478d8b05281617bcaf195e0a8172dc46784f29a0ce3cbc85780371e51419eaec8f5781922f327a8c6a30d993c6e7a88f551e1e09fc78d4f519ea240541428fd09ea309f414590669e9b21542494f29abd63d5c7aa8f0f1ea23d3478d8f291112174411c84490d46185ca0555ebabd63f44213900aabd7093c8ee87f100aa201422d905eabd33cfc78582cb1e4d574685590431e5a3f8c13e95d0abcf410c796827d1fc557962f78db2abc7420c85c82c71fe557868648d531fe5577e1d083d6abb753dc9c18779025e2c7c07e9540a4ef1b5caed4c178ef21dac3bb877124ee305aaeec76b0ec61d340cd95db8da249b2aeccbcf166a100c5e355d78ce247f45be4af787622bdaaeac05523b9574602a95d0aba70beca9d55d18b6a477601a91dd049d4d9e1229366a447010491155c980ae0154824558b85ae4b72783c03f1e0d561e2d9914aaac300dc6c7931b07053c467888b7aa0d3015c02a906893af100c4eb5085a10a5582ab9d07905963f9a9b5cfe9059641ea842d159210a0b1c7fa4abd957a4daaab0d07721760b2c7f2555187922c3a97acdf915a5283e36c8a0f28b53c46667840d1841329e1db8ca6998f37e47888ada957f331c55f49e98ee227a4418882917a630bc68f8cdd25ea31929b5d55f26d5551e2018419181d36ce3c68db3087d30562068cca96e330545a3840116e1331e1e4958a95f3005c01280e8957308cc4f8c22b125927a655e8ab90f1a10f23aec75d198e0f2457c492193d224844fa943513e12e6e2d78b9aaa2f1dac3b89516a8bf1e4421f54338b7650ca507ca0f25f52bd61d883c915e9283e50786ff0cee517c06d80d505c23b9412f82612a8e57221bfc6e306fd551e2d0802b0896113404b9383091649241498337298f1b641b7545f941e186c33786530b8a16f4a2f4ca9a7ee32a2a2fc679298d))))) (q (q (q (ReplayFast.packedGroup 6 0x70408d5673875e40da0fcc54703f1512ea25950f2b5e2da2b38c6b9066d59be2c6864eacdb131c8ab566b8b86194a1f3c1a307cd515e351813b28ad3c062dc8f00acd308d40f747298ba6020c39493c4ac0f011cb035667961e521ea438b08accb1e1c0d2854718b94c1e0789306acc71bb41cf83a1063e0f62a6ec71729b959861a68ff6acbf01542d68e8aacbb25d49268698ab4b102cad25539857602cca9c565b878e4a7ab2cc27b04fa3cb24ccc99920851a2e32f878f1c061324345565786ca0f62494c929124a00b2b2ad6552a062c4ab2ac3bd07922ba2b29c197270308ac9c0560182825802b28c771122a0e7ab27c61f09454e7e9cf821cac9b167c2c88656a5eb4bd461a8405181d4bd620d840119c5331e66392f4a23b16ec2d7911c982f16b460b564b8b7a193cb24c5930b161822b23c5990b221822b22c59f0b22193ab21cc1b186659061e48ad4aae3090cab8563f863a0e62a6ac78d02f65354a68563da4da1a4ab1dc039039a033ab1cc5b51daa3862b1bc4111995290e115822f1485574641a88cb10e61f441e482332c521e2ca11817b29a21c24ad193ef0b56015cae85635875a095482154b7a96e3d7c0e88f74ac6708f404e8798a72b4e544634f4d9e9a38da436c5b910da3d42a50c787077a233441a94a1106558c609d962f8d46137ab16c5c528c557062d7828b03f64d146e255a587560c2c37187072b4a207c41495c0ac57152411392aaac53380c8f8945eac4f10d433b877cac4b08d406e81f0aa9b49b434c520d844e48320dcd54d248106d60dc81b4ac170114b0556238e2a169424b853c8d671ac43598d72ac2b06ec38e83f883bf0eec0ef539d889e170cb0a41b5836a00b2977d2ef0b494c4625c84bb0ed64e7238cc1bb26211c5638a87190b4958862dc872f06ba3d42b0fc0ff097d587605c84a2ac3721842655619809602c407156178c3a187c29b56158c3e1692432c865109d584e2c986529c530d64714485790c6215ab08c38b031134ce2b185610aba34cab07c5610aba345ab06c1e901c1582e058802cac1302ac05887fa90cf020c3d98866892b0a2424a5607829200b2b02c79b288d580e3f981faac031ab418b5325803a099419745718f1e15c264ac4c9098e3252403c23d100d04d609b813502724c92affcee90ff546de32191b6a93708a403f949aabfb188432b4ebf81763afa6ecc0151bb145768ae8276a45f48bc12855efabde0c02afdc6b9066157e600d810104ea467aaf9c63f2be6128235bc6bb0d6e1df2afbc361014d57d6763863f2be704048c855ef82020b02af6c5db04e9235e46b83eaabb3219442155d58d621abc3be52b98446109406281da9d2b08bc354c41b08791a060b4816f24f10bde0b3816d24f103de07b82f68a431e4c119843f106a232c37086fd1072224c2b9817b25720f2437087930466157421484c30d02032421f883510621f44439889b159a508ca0686a90a4204ec02b8e94a5730f2495c55d1906a20e443988932846542471a918f1149573e3258694ab9b4e040ca55a3878a568aad0c6452b414b3611792cc8f8b08bc07887910cba131c3e252cda59a0482ac4d58902c5568e03f92b9a7de4ae494f4e038f1e380a6cbc78b077a365c3844e03846213242b948b187924a7a293c667085e157c41a8839106221cc701889b0a4e1462001c5771162000a977c02509453f563368795046a4bba044c0bf04ad021e0448001010d220e8d988830a993c5e78b8fd505120a0c7e644a58c3e1292ac7c5e10ef9561e85390ab0e5642b2abdd42f005a49e40328304aae30904183556b845e36ca2a7c8830a9d4c1e26393069e2f42a478b8fe2aa9b081c10780dd1d6a563c0b69416aa8f187432855418aae1d4aa9fc76b0ebe1a4aa95c5fb0c02482aa8fd161216946161199184aa331dac3af86968c0715042b741658bfa180c905405980b239ea0afc5bb02765112002c165000a057aa6bc5bd0b261822883c13b0272441a596c405165952de0e781d31f4552be2e2864ea7f702ec77493fb00594f8e5978bd508222f0a9dfd5cd2af54dd617d89149a0b1e3c3c28d04a6373e0416490828d5716e4355525d8566497276fc6251dbd40d62dd9034a5a718bcac348238f16208a952c7892ad5499e386954c8eaf1bb43ab51cb876e4f8a8bac71d26e90e0e01a83829c3316d470c51738e2a535a833c7172a31414638894b69faf179495244af8ac612ba7ead05104f63fca7b1c74906ed3c5e13f904299bf42ac84e8f731fc616cc66f931b2385165e78b8f630b2e33ca7b1c3c707962bfa66fc45b1c6e00f47b14a0f8c6a46e422a419b8db2066a4bdc17f1a45066e0cd92d329fd165e1e28b128337283c0cd85970cde24543b5877119be192c66982e505da25ec057820d24cd337e66f859703363d26244869499bf1b6466f4f238192306a66fc76b0ec61d3c2a0819b141e165c346866f122a19ac1d1877107ae505466f89fb29ea0e847eb83651d6a3d2483988bd0192279a66fc19b141e165c1eb876b0ec61d3c337891502460494a8a83872395330e8b994af22ea0b247c14b35985230bc2618c3093d327a45984b0599e2337c2018b8a93d32f142018bcc93af306caa38b408b2f1dac3b18597296517562ea867a927b3fb46a990c2924316f4329491580ca57c2441c8831085) (ReplayFast.packedGroup 6 0x4769af919c81eb08b422586d908a2143c2a0856f111e21cca11872110a223b47dd805b045a05ec3708441023a3bdc41681590b561b2407a86cc90a308b42b7888f10e6508c02d872101e23eec77b882d0d9316ac42888a48c07154477d45a183b226ba2c7c1d9003226bc2ab844b08a21b64b5841d9804205ec1e186e10032279c3c6822b08b207649bf83c30fa2232c0ca835f0df10766115878d0786112c228843b08ba20d441c81571196224c37c86c30a1e15042ab927512c1047622584510f1608b4a5a81950d861f44287888f0c05009e26484c51226258a00cc019004e26ec51b89390786241c2d0858f0dba112c22889e70f1a08ac08e850f02ae573208ec22b0786241c2a08a31230615bc44787d1119606541af88fe805741d47f182cb21550066015801922be279a00cc02b0b42163c01386dd023a24d44f387870031047601587810d8e279c20b8a010dc24fb474688d1107620f4497402b804e246c4f3802719220f244da86c924ea150ca3e89b1023a251200cd3df1072224c00c8967023a28bc513854324e90066015844b003211440df81d902ea544a4c8c17b159925ae41d843892bb41d47f182c91ee5256607e967492a715245e9492b8f0a3a548f89508922728a44ab4371878e51f208ec5532d4d009e50680211436047401389e684b30c6c1b84027a8fa0f2450b4021805600840138019125104760158021004e00644948a17045a286c3c2811d0aba112c226844f08a2244c3e787d110de223c91e92a10a82143c0b8825912ba1c64988894d12ae50dc255942312b1244e50d811d089611447dd892b02e2143c2a0822d0f0a244a495c22d0f0a112c226845104b225640bd93ef032a01d40ab850f0a824a8444788cb28361bf2489d2a1112e20ec45889e6921f223c3e88fbb0329241e0bd8a22823b047450d48ff8e12288a08ec6c3023a13fc4f388ff12a6113c228841d28fa152448983c90e021c1429b892a91ff113c2288967083a152448987010e0a14dc51342598dc225620c5c66704b104764b586c309fe5a9c7dc811d1322062c93a89e683175a9c3c2888d112e230441d818b045a279c20d94c3293e289a0c5d6a712561c146e18736823b00ac0108027003224a40ab8785045a4a844478897119620ec08e818b035e285c4f383c92afa4fb4b61418ba4d2113422781ef040e279c25d8a1707924fb450e411d8f0a08b495088971076224432c888d1182055c0f980bf24d25a9c08e81ef0316081c4f38a27121e527c6ef8405134e4cdc4ee418b845a07cc05f926903de081c4f383c92afa3bdc20289d3120e4cdc6ef89a4823b1e1411692a111221964445815703e602fc934855d033a06bc4e788ff0856268c0c5811c92d713fc4b581711f323f04b538fb89f770f244f34f99ad4e0ce46e18f991f73150c5024f9988963f1c6a98f989b87106c4f3496b8a0e25aa489d62b255608b4489496b8f0a1134227845112d63eec7dc8dc31f7e3f042a4895d12264edc29b822d033a083c380876b09822564257895692d75b044b58faaad83113c22887192d82253420e89e6acdb1974b3656c79fc65b16a19909cad8710144e943198d5a0c6250ec907098a28724d1c0f101de268ab60c40513cd5afe13e8f2aa93f1c143c38736a6bf10a44f34e9b84261df26c3c0430b76361ca4f48198b764d7a18cc14107ba0c6440c87fe90ab12a470388551d355af63d08454aa1f06bc1fa5453aa1e514a8ffc78523391b9e37384c923fd3b5601a85b51daa0932b5dc19b25955ae62dd824c9347268cb5689fc84bb174c12e56b78ed21d32b5ac44d089e2df2b59c231023d28a6226844f2d5125ae4ae8a2912d546268c49234945328c42a28a28a9371e242f7949a9df7113c2288efa944b197495d495d92ba151c2a48a2492bb25842a1895cad6305c428756af86360dbab56c679089a113c08484c0ad57083410281eead5319b425c56a783624eda3ded3690f7a4d228adc10922b55a960d5816703dd5a8e5d28b28ad375a6c5ee550f883a512aa29d44b2a1e514a891d123205e0d3c89b56a18e8e1d043be569f8b8640d2aecd5d909995a760f581af1c655a6e598947d17c55a6618d83d8ad2f1e546fa542d863638ca5dec405285914ce299850e87530eec1d48bbcad2b186c30e877cad2705e41db93eead2351f452554cfaa7a533a43ac58910e94d5e3379680a28f0be49ab817ca06b45dc2d286212321310e1b583d898734d6411a821d025a034c8c34ba78c3618849654b2997462e7c594947d174d29d653a8c3918852fae9da8623206919fe2c5867e97cf2f9c2628beaa06b18fc180449b8206126a80fd147206a407c2d4901cad1f4ed431f568d886a040405c821cad17108c66a5689857e0aec31483f8ad0f55b42ac56798c4259e2b42c03d2d0716b42e88eb0ad031e5434c567f82ce038aad5d5ab05d9070e0e1813702c559f63b087710d3159ee32582e4acf305f415e80b30609126e24d87faa39b05ec8e69422acef03f41824c6b81fe19b43fd485d8c420b843f243b5876a31aa259c6e102f6131c32e80f10966217428c48e191c23fd41698f828947189c29784a2a2073afc958849e9f8709d49268069232137a66f487f09f670d2c1ae83611f653ed67da834906b6440a7dacfc306863ed2b3ac25f060953ae38e94ea8383)) (q (ReplayFast.packedGroup 6 0x96003802513c6286420289cc804b278c50c81f9019a09043c3843d10721f0c4bb95bb017e254406e8025121203bc117811b208a09f47f24025819a00a400f8025002e08cc47e80ef023601fc494443d887a4f5c4f841f9800e06fc4b48a1903f2068c4e5895313a907e600381bf12d228642bc81f9107223746db89ef0fba090c4e589ef0e0e1e1470f92af0e7107e63ed8007037e25a450c8579048607e44f78b671c3d07e63ed8579048a090c6db8833118207e44ea85491c3e1e8c05f815705d618bc39d86c306ea26a47d989af1ff507e60fc8549141115e61228987130a265c3c38db70e0e068c2a48839106220cc3ed882911821e8c6e5873702ae0d343618375130110e623e961e87b7090c4d841f99b6e20cc46087870346090c5de92af18b9001e50c824504860fd40d7890307b6033412081f908721e9412a86ad129e105c4a1882f0af258d47e6903b20821ffc30b80a90556200c8c68f9b10361fa41b5800720a915e600c8417019a23b412a85a30b22167c1208599112a4bbc1ed82450482090c8378fd3207e4164398872d0b6a184483690710af213cc8354895a8e6412a417c24504860fd40d786ad05c624fa003c00711291ab6066824504860fd40d781f90872240c3d2825511da10744f6854711da09042ac904e8af31ab474285788f4b26fc20e8946887325cc20e893a83f303343d2843904aa07e44b647a5848a090c1fa81af07ee1c0448188ed137e260c4e18947044a151c3d2443984823f441229057048640f41fa81af07ee1c0447683db121610e40fcc24504860fd40d788ed12e625e449d8787044a07e23d2d665255e4caa21cc3db11da091412183f5035e090481e819d019a246c4a7895b0f0e0eb421c8839106220bc90980f713421e9497049a18a86257a48dc241048609141fa81af11da246c2ac9064923723b42a38a029217261c4b68995127e0eb42a382252cca246c994803b069616e49178e8692070914120824307ee0fd43b494068f8b18bc2d0456384fa3cba1f0c6d90ea50df61f0889a819b26841be80cd0dfe240c4dc84c51452242a066c9a1019a1bfc47e40cd8ac61f144b989a10ac650bc3b893c3137e26841be8563048609048e089f30f1e0334120829900ea247c9f589f6819b09041d1891f13ee4fac91e8075111e0a7446580cc8ac70df411892d50ac6091412189d1a12a0f7483e456393420df42b182450482090ca1791c105fe1daca9389d8937328041208243238228822b1c23125aa280412189b913a2158c4c295bb05ca02fc3178e208ac7090c2b18e21059e0b547ee456384860b341698fdc86fb26845008a1f145228ac32e8563048a090412186ff285e0bfc48489030ee21dac076820f27860ff44e289d513de10b4122824104861e44117909520fa41341f1837b87ca0dec1be92549453090412191c08f8b2684120824323821f12513c6df07411f164d08a010dfe1f145138903121613145104a27848226841218279002e4a4407547c593421bfc5008241143e28ac484890301d63fb4826807504fe1f144f74a2381e24b32481c9a11402288c48189089447268450084c9098e287a50ec8f30992265a481c4c31205286e11984c312e1285e2028984941b283449f8403130928362008419129526e6122824307ea0fdc107876b2ae126ae4d589b9080a26a2502c22f2cd9280608486792ae127f632e84c30d11269e121939283f3090c17282e30c5e02fc0fc47dd8fba269a4f3c47f1b452776383932a935f055c1a689ae93a70914121950e939f0374add49bb848659ea4dac241208926c6b2282e4832308a403f8190935f09147da9018934f089c2a4889709a523b60dd88ec934b0914121926e8ce719cc18349a3844e47824ccc01925b203649ac41b9803206e24b3c233079a32e46968963a6fe258637181790fa22084465819523961be40ab94088c4719e431149579a6e34a24a6c5db052a496a4a4c3f907ea18a43da44b5a9a212d4a11494581624c22365c57b0d9525063379650927316ec2d68ff2926b1324537492f840e083c0f7491b8f0e4c9c21c4913882e2e3a487d1672179241e308803722fd23fea5b927291e3089c1128223151523b612282430e3a0ff239cc5490e7123ae475843691af1e4496048518b7a193a364c5b708b5180e11885a189924cf22c7c2352b2115863c991848a4759644cc44d5883a2f4a269c7852541114607792ff2571113e3898cd2889b1b8c1d886f888971da43a74441878e57920fbc19b0d2d07660fb88d6823b122409740198032285a07ac22d2369006600c8a00804308cc1de8ef68033006401040278f1628e200cc019004e180c5024027941a00642d086d902f6163c2258451045a009cb5a80f51f7606540ab850f0a8215bc44b883b253e279a07ac22d0f1605ec2b087cf0fa221bc447940d284615bc91e8a390a464d7c4ab84ad0fbd009e2d0858f03b20064116878b02f603d40ab80271f7646d2013c11d004e23c208ec22d0f1605ec4878a3881eb08b43c586d902f6158422584510a1e15042b7888f10e6508c22080f5023a113422780ed095a12ec4fe4441911e208444588f126be11043d380f101de255cb568940888306740d4894d24a6507c18491cb129103d6116844b0db2114428785410ade223c439940d09aa134c3c5817b01ea) (q (ReplayFast.packedGroup 6 0x4a4a301c3bd2b311686376954a8af31e1c746455f88465392291c65d28690f961e48a6685570b1c15543e38dda38aa1edc28b2a210dee11091e085e70ffcad742f1820e56520ecc3af23a905de9588c968053148c7e68fe305023c2a00bc4891e4d001e0668243002e07649a68029000e090cb3d898c805305dc01483db139e26320bbc24300520f6c4e785910b3e157a014c24302ee0b9431782e311fa00a4118822f13dd00a61208017208a090c83b85791ca602fc01482f10f1e1e444f742f193e61e4c5154029819a0bc40ec83e505e60f8c00b842f06f616844f989c7005228aa2d0c0cd0b4228220bbc0170af2180c0ec80cd085e0914120824311e6266c4c380ef0cbe08bc3c892cf20ee4114729883107c60f943d3837b113605dc51389828c07076400b80cd04864d322afc6532109005e00b8007048a090c93789cd0802278a00bc98d002e273c1ed41f981fe1fea00bc01703b207e44f184010c06157c0d486e3045e0334077842f122e26743c683c9087e20e4100817b1325180e0ec89e30802001c00b879507b6180c900864b1319180e371899483f307640038017048623ec200967b11e500967b682c71ec1005e0fc80170c0607e400b82450486001c93780cd11f227644d489d5045e197c20984c9130a0094a2f83bd13b5180e066824308020ffc4d988f5130226dc39c873486fb1e3c3014017802e07e61be89f2802f0f6c1228243000e49bc0668689002e24cc404890d1466276c114865f08022674012945f0746531a00bc1f9002e25da344c1f9048a090c003926f0e02005c4be868912dd005e00f8241002e026479e46898d1217bc4bb47018f1a091438087a311de08ac1e4945f106a232c4b088f7079a2414a69836e8f471c0411787a32c5228223d1c3a3279d0df61228243000e49bc4f789cb11f6247c39c837c8e7748f42aec3b712c2223a1bec9ef09920334077855d0cbe10bc4f58e0313ee38c4370837d11151cd611995bb05ca02fc3e2470194561e4c122824112621c0414f836d00ea055c51983c92ca51c0649882330f260e8c1e6929f14661cec4e34689848a090c84b83dd210507e62f480cd048a090cb2381f90e6a0dbc1d187010d124a943d2865f0f451e96122836f074628ac4b389308e6b17a438086c303f217a439a47a38d0e235c317915905ca287239ac0cd0d1236cc1e4892d11de1a2c4984701819a27bc47d868b13e51a260668a2d121a1a2c51943db93c625441228243000e49bc1ed840313990f6e38089c103b226d41ed86890e6a1e8c2bc80cd05e20bcc2ae8007085e090c1f1837b2cf61ce23d1c233044e253a39cc7930f1e27ca39ac7010d120f6c1228243000e49bc066842f048227544af89c5034615e437189ef145608943c8865f2c1e4114178837a8e03282438083db03b20f8c2bc470187b60334120870105e24112380c55d048a090400380cd085e278c11993d7106a20e4465820102ee0e641d083a30ec21da45e985410e9e1b0c4ff870914251b8e4dd80068d130f6c1228243000e49bc06682410d12261449f89970346089c3718579208a0f9417982f10e02260c01489868e03033417882f30aba10bc1bd8793130d1b8e1228243000e49bc506898680531574066842f048a09043c993d7107220c4100802911351a261ed82450486001c93780cd054e252c344841913951a2657c89a687b707644f183db080625421edc24320ed07661228243000e49bc4e64007800e0b14121964d210903463838787177a07649954025906e22dc41c87c3019a090c34492af1bbd001e122824313c603444cf8007004a10741fa81af127d001e1ed80d1133e278c00385a30b22167c2cc86e312320f344c1899d07461e1c115873b11991b8e06885a30b22260436e86e321790f6e0688917133e278c122899d0e020f244c0909b06da10740b8893e81a3278c00380d107b64f3a380c5a3048a164419c94fc87b7181c1ed46ad88fe42c2068ca1901a21ab44e98701082e26aa380c6ad0f0e03441d1824305ca18bc4d686e30e021c1c39a896b11bd1c064e989cc8dc709148b346ad81a20e8c37186ad135a090c172824522ce4bf441988c10f0e18bc39c87348d5b034437189430b46164436e86ad12c91b8e20b841d128503461d1824305ca56ec066842f048a0f3406887dd0f0e10743d187ff12d224444b2894711da0fdc1fa81790dc651cc4ad8701033a157c0c587a512a91ffeadd87dd083a1e8c202878713a624744de896313b51f764e48937146a08ac3c689628f4b565c635964481a303444e48937146a08ac3c6957d0e77258441a40d184860b9431795bb0f0e1cec3d188cd106a20cc3d288c101a21cd23d2c24504861c0438383f7123a26f44b089da81a356ec39d80d10f4708bc11588ef01ba2442068c2450d860dd439d80d102e2251a068c8cd106a1f4412286c306ea055c0b880d112211cee3c3824305ca18bcadd80bf048a089497e883910661f6c46087390e6a1b0c1ba815703aa06740d183f513991ce612282430e021c1c1fb89cc8e6f056c7d146ad8d8e42f22bcc245211d10f642c8cb483f32ae44f7822d123d009650b8986800f001c0128987133e25b44c289970f0e10142ae823327ae20e441880cd085e09141208243208a41dc847825505e60bc41f18983286e0804014c6df2a49) (ReplayFast.packedGroup 6 0xf240ea45ed87760722293d65519e62bfc1e18c7a80fb04742b2807d03a904762a0876d0eca082c109874f0a0e07ba03ec07d001e1ddc3b2930e80fb01f43c5800f0a8215942b38ba117b62f5c5ec8acb00421b840bd822d0e722ec45e68413279a20f46c28527023a2ea22f5ca9d0a862a5203ec5410f22211c19c82330f1606fc10582130aca05c49d9873903da4bd4a3685eb0afe02fca6592b70dc201f441a883323a21f4443988cb101617b41458991281a1c2416f872b10d5211e13c83d91c9d047610d87650416047494c479184f215042b28c1b03921ce463d83d9048e37ba39cc76d0eca54b20ead4031a610726676854319e900865f1854317b5003e0e481bf13b21a1401081570a821db43b285650e7230bc68f8d27161e069432e822119de37543c88419107232343ed86d903aa1d2c45b800e8e7307240df86850aca0c1c2a282271a4230b49e488971076375467641c98042055c2b281c913da211c4ed85eb0e7215fc4f8817113a527c6a36817b0aca159c4f88d1319ea130ca5c49f1845a150c210845d19d9276e32a89da93db008428389eb8a8251d23c8cb0f0456345c0bd87910826117245bc5e90c5e36a207ac17b01e915fe2bf8b0c839315943428b8917160c1c55b8b890f1e276434285410eda1d941168573112222dc5bb89fd0c5e1d42010c5410eda1d9410582130aca07240f6868513b227b418389eb0e9e17244ec86c30db2216c5c6802116ed27be11683c31ded27ae0e489eb1b7927b62a08213041607240f68dbd171227ae0e881cf1b3527662b289cf939a34ac68f8547171127364ea8b8f0a862e1a0e4c1c90a8227344e789d913b704c473f49d98aca15040e489cd139e211c2b285eb09de15944ea85410ace27642a186331a163bf4261872f29f233b24ecc20b042607bc5c749d58a8a152469249d38aca26be4d78c92939f1db43b284ef0e9527364e683118aca159c18849cd839239bc2a0820b042615942b3851f1a42347c68584c3139a34942a481ef170d27362b28d1f1a2a15043b687650e961b0c36c8c8b1a460084676485b8aca525a2f5cc2d0a8630d20e4c5410eda1d9432a81c90e9d0f7e1ef8ddb1b6a0d2c6e043df8bd63a841a48e10860f130c5c585451a410a9e2cd858d0ca5072631785650ace486c2a087770eda086c10582130b86194c0f785930b3618846ca93e107f613a491681c91b7a0164129830707be3ae471f81d1054d0f7e1ef876d04260fec288851f0a8a3904153cb6b16820a9c5a743df8eda084c1fd8565170e30b466d8c6303a20a9c71c41c98a82082c10981ef0aca159c90d85e907be07246e68eb71da60744a4141c98a82082c10981ef0d0a12a40e446858aca159c6858d0d0a8a2e0a0e4cdd10a82082c10981ef039214462b28d1f1712147c0e88eba839317a477585650ace147c6908b871a1619740e4868487bf1db410983fb0a82082c0f7855b0ace35746e78eb91c7e3b8476681d1170a2dac5c48b83171614441ef878f0986197442d49cb8b8a194a4e4c0111aed17262e48b848a6703fc97684be8a5f14bc29949c7878656f24e2c22b03b22a140bc82530bd252ac1f249c3ab1a23f44b386970bfa256a4e0c79526f50a0e5c88282937f1baca5649bd802648aa4ddc045270d26e694b94c904e5252e3ca864b12961a5a4dbc359031e515a4dac13b09b926ce2db872b0f4248ca4d8c5bf018126bea908c8c935b4254875834b1fd926ae7b08f7106963e124d4cfb11f3e0d2c7c8406b80de01aa4d3c1bb29d526864b181ec933f02ec31582be933b094c92c85db00b1266e083802c932f25e415a8daf0b492656263931689b702bc26d49938162012c0728d8b0b8a187c32b8fd50ca50006000800b02c1263609d84de8b3316642ed85d900e600b22fcc3cd0d3517de05695348aeb17e42ba85f6930f1774ac74985877a498200cc01927f5260e00c90349303006461c497d80325a7a4bcc0192b4125ce00c93b892df0064b03496d8032582a4b5c0192c451c5600c871492d30064b1e41b5803206d24b3c0192a99259600c957a8d030064340496380324d620b2c01902c90bde00c82f692c30064989495f803254aa4adc019236d255600c936692a7006493b4951803257724a7c0191639252e00c959e928f00649ae494380324c7249fc0192aa524ee00c955c926f0064aa448c38032230a499c0192a5124c600c8d66925b00646c049298032358248fc0192851247600c8e4a92370064a0b49198032391a48bc01927f9244600c91ec921b00648bb490b803238f2484c0191c59241600c92a2915b0064456490380324a0247ec01924d923ee00c91788eab00643aa47c180321f0247cc019241523de00c918691eb006474148f3803245ea016c0190059169600c85a491df59847f048ed8cce353a46fc1f908e9237643184cc85070c3c70482831bd9235e3b58698912b084474d4701844e1c02117c22f087d21562d9885490b31c44adf4837846658a222cc78d08b1168e05795668b43168c2d043e38b460f8a417c0432d7117862f0847490372ccc6f248038cde59d23ffc03b1e011f762dd8c16892b16bc24a47c58466290a3d2c22f28bd1e8e0c2963e8e731e4c682449b8ce2126a39ac01905de033493c47018f0a4e12371d5d72c3d11661e4845883bf08ac0ef46898792)))) (q (q (ReplayFast.packedGroup 6 0x1d9473a4059a38e11a2018c13d2809000603c821b0e72010473d93a1108622bc0009491287e4ccc018827f0e7216b40cc8de11b12016c706403180024ccca1f848d03321ce40208e7b2742210c45785ad00b200c477e8db10d3a016e34191be806300c439c80411cf64e8442288b30dee38a4351805c80630004999943f29221ce40208e7b2742210c457821b0062016c02ec001287e066439c80411cf64e84420879d0b5a028421d85f124461a0c352821280b71ce42d6800f1cea17bc2758da71c8246fc77840318002123439c80411cf64e8442288b310921f3441f88690b5a00c403a843b02761a8c8d7962f1ea22bec4da822125c605ec91240019cc6000473d821b023a35440cc8739008239ec9d0884110c62114459883f10961e6c2d680a1043610ec09f805909523844235817f0012002c02e805b24461b34248830b0bde47fc265400183321ce40208e7b274221243e6883f10961e6c050821b08760a2413f813f095211ac004800b00ba016c0008491061608840d2803100ea156c6ab93ac86230f24290421b9bce10ec45d873883331ce401884891cf616b423f8ecf1abe01d421d800f1cea156c2808dd100820c4427f84eb08b63bbc775883f10922114351813b0f3621a43e688b309ba58bc0b18e291ea2144c0d2822103321f3c43d87a725c6016c25888a48417019414a92ea831b344454d84c51a5104a6a3094a2818713245f24079891200c606180310c2637da018c0c31aca01e46c483eb1cf611f46fd80570a4a36d422180311aa210ec0078e750436082c2b384ff09d6384470285b702fe1b2409d8afb244620fc42488452c66063443487cd116637844da84df235e3d44a4881a50e0a1e046ff8e010252027c257811712021e621f5c5251b6a114c01883ea818710ec6b687390eda030cab08e7a818714942218035047210ec0078e7508fa397c02b84eb280a354c41f884905ae1f346de85650a523bc406190fe8acb003c73a84eb0aca159ca188e631cde027c87f476d80f2364a3b2c5011b791ce672d8613801e13f473a4529887646bc778407980f239a21f5c43b001e39d42b28df70b5a13fc2758d8f1c223814424884502fe04ec3e688b30d9a14a40b143118876003c73a8afb1dd613cca3d8eef07d63a4a03cc311001e39d427e87770eca159c03c8699091649f479e829d182501e60078e7509fa396c6b6847d1cbe184c39c8de7087638dc42487f3291a0b143e6883f0f3622ec03c807f006e003c73a84a908d615ec7a6800d013658340b08dbc8e7311f439c84a91cbd1ce62b38a908e171fac3ce8e348d0b16343044667806a4d1a2f6d26507410fae2db83ea8b930de41ea457985ae50ca21dc43b0af23844760835b0a4a376a2bcc00f1cea15e46f983610a02371a2bcc35d06be36d4292c00f0a0239d228fc2932559144600893ae874b2b1c1d28ac889b3011c247443b801e13fc73a43eb869a4a121efc04702e90c2e02081631002115a183c11727290b9e2dc834b255105fe35186a502fe3812109c5651d3a515477841a986ba0b5412587ef0fda22cc45781938d9a160c918417fa8f637aa08ec27f1bcd01f644886592d65003e007856503260b9c08e400f8a82064c0d4876d0eca1d3c361800f0ea2192c2b2807d0416084c185850703de1a142e4885b060e27bc0bf430b8aca159c68a8d0b19163484261879085cf1504105821303de1db43b281a90a0e1d3a0d4c19300fa003c2a0820b042615942b389cd28da274cb1281ef02ae15fc116817b035206543e88835111e07249ef932d1a26131454e41a98aca064c2bf807d0bda274a0c9c1a913b233bc03e8c8d05ce33741ff81930aca347c2a0876d0eca159c75d87510a3e50c475c42e799de064c03e8c8d0aca347c10981a913b22e249248415292214420d4c1930aca347c2a0820b0426159c0f8921b07be39ba0c9ccef28f621ac66e807d191a345c214819307fe34a4370878d035220c421d821784562c3a0d4c5651a3e06a438585671a1a086c2ad882911360fac32e8667054a349c9598c648327085c3b983a3073a1d7203ec5410416084c39c8192801f01f40078c8d0a821db43b2952d00fa003c64685410416084c0c9cb2113b1003e2b2830b28aa003c03e8d1f185e159c0c9921b05ce0f7e28f8e628617003c2b2807d1a3e30bc2b3830b09b20f7c90d819289b30c2ca4983de861713bc007856500fa347c617852503270c2c0c9949109b238341688de08327064c16b88468a4b003c2b2807d1a3e30bc2b3921b0326211c16a85119d72147c75d430b9b5a36246d382cb0a3e1492007c07d001e15e42e1851110d60c2c2cd86cf0cad0c2e19c8a090ef60c2c65b486b8eda084c1fc477b8b861dec3b682170eca1dcc1d0899d12061b72185cc2f19ba101c1858e888a2315e4283856528aa1504105821303de15942b3943100fa30bc5c4841f1b8e144475c48479bfe147c70243df8aca01f41ef8d1e8af301f458789eb1a56345c6948cef0dc215e21efc84707be13c4435851f1dce0d2c748486b9dea0d2c74b48479bfe147c702947b09e20f7a3c8c6c313de348a03ec07d0d0a159408e85c90f22216c0ea817b0436082c3c983bb29b62d049e68413098a4b5c98f8a548f2301f44ec85410e710756abc8b76823b51dc55b407d8aca01f408e857f0392) (q (ReplayFast.packedGroup 6 0x3f9433e810d1cc60b148578e69261a47cc3368c6b2c1208d43ca861f01d2195c02485c3117639be7d18361217939a693e829c9cc73f9485c8f2f216216bc01a91169cbf3f948228f2f215e01542dd8e8a943b025ca8544dda706094c18782351dba137234ec69d143922de21288b69cb738bc1638de49ca7137c24883749c9f3f8c16390749c973fb4723c2c720f90b36209841f08422e02012d393004a0b4c1668fd89b073f946c190ae9c830b14a2c8e289c7f426c7b982d31fc538f6320864711f236d2470c8e11fca3dd416b90ba9c733f8c718c8bb213907de3ca81f69c5b1e540cd86989c571e5432389669c5338bc9ea8d909c3f16b42d490ca9c372c0c67f942319f1384e0208f9099670e7470887610ee24602658c5b51e292bd6659890115ea2bfa480c901196137ce0928df29c23357c1ce4e0d82f251ac9fb4e098b7a195a702c2150c760c12700d3c1233d37fe6af83a09bf713842ac4df7811a4c126f9c123027a23ca6f7c5b70b764b4c81c4deb8b7e137c36e44dd8bb613726f3c5f10ca517de02485f682bf063c0af4d898862047409fc13f1b1137860b5802c9b9f1da46e74ddba6e226fa6e8c15109d1373e3168d5e9b9b51942874dcb8e3a4a9a349c7950d25371e4de82f49b87170c33f86509b8314840744aa780362a9a46bc75f11ad36f66f88207299a164c26e4db59abe0472645c01b191536c62ac84eb0e3136be6ca94f0819b0bbc0668435023a0c146af85e304e936b67b388bb1f1936a608e821b1abe09d26d3c23707ae0e2c0504d9b82aa00b26c9c61d1b131c5c2d24c8b8022322a6c0c54916a9341e2cd82c0995f32bc6834d7d898a33a26a8ccab1aa233fa51fc22d147d32a64398821284632a26b6c9cd2305359e0bb848a9acb10d438292209ac3068c906490192020edc6524d5f8dde1bb42d24d5dacf20c026abc6210b492a9e011818894af485c53d455f955e2a9c2af8a569aab2e9c32b4d51876e2c0a583c425160d353e0cd94ee9a7f082410c812e9a6f02cc0854943800e250c1fd4d258cae1c342d24d2182ce246a68fc74f0ed2179c47c4d0b8de215ea682c0af12920aea67bc0b91d8d336e37885f09217242c0be4cbf800e1e544af874c995f32bc1db8b069977001c3ca89510d2532e6129830f09220e4c2f885a4992f156438a94b0991700744b24c818b6657644634c63840e07ba61cc04b0cde35e461c4c5d83ce078c0504c17800e03f460b89829873039476e80e8985b1cbc2a64c178cde4b149c183eb10b92f965218ba713952f6e9e58c80977b03f421a80d9035e4f4c246890910ce27b25c8c29324c90876057821d01c11a763378d79008a259421a800710ba1a740d988f7029625341fc875f0d312e1e78c83d896cf3ab420c841b166d2cce190802c963b10d458e486590ca1332590d5d91b1d2c762e1897d14ce194257dc1bb23f52be632993570cad0876057821d03ca01b42294ac9827657da563c0a70016477255cc3611175237642084a911b92a462e78a30950b0cb42d2499d933a44da533c74309bd290e02580e4944f001c5134a3989be169251bc29d17bd28d614892f0946716ac0aec03302b928c62d68eb0945f16b49728e06945b0e14a3c4a2b80aa17447574a1f8d1a287a514c71707f1287602280650f6a02bc2c98a1d0575289e48583fa944314840724a1f800e17f42de868f07d6169250ec007005a09dc0d98327129128660a3802c93d71cac39890bc91df27ac4774a1780c25272506c8f90e9528261aa83591fed280e1aa8fec85730c9c15c802c940327c41cf49fd836a14ea4fbcfed1ef60b4c85a49f3923602f401649f18ec21dc434b49ef80721f2c3dc8ea893db052c0c443af99ee0ebc65f49eb86c23ed24edd36b21a927662dc803f2885274e9f990aa9377506477449b59ef63fb4164907c933b0d847de499389220cca4c8c7150a79261e8de92db28a926061ad835d1f6124ee7f183511f210cf619e8911a1360d6c7d0433d869e0cf484742d19fbe3da41689032920b06cc0164901875e0f2465d44b189624f8247ac18502a922de20c8c8490ff154c47a487ba47a47c4458486b856e06dc99a919090cf01b403480a0862f083c90c916d0ce212fa08cc03f0d922114459883f102e04e4352811905ce51a418b4307806e0c1a42dc3ed014104662dd81188c330d3430c480190fe2004364469b808e1a6a423c6d312f91fb608492368f831e2c9c691a52d251e4605b80a08efb3fdc87c828b1e811dee1e6893a8eef128424f86270a751dce17d955a8edb02844b1869a8ecb16f43e09546876716d4125406b874e0eca000c00100d51d5600093868e7300044dd45f9800217e2382c001130d1ae600095fa8d37000434d46b780025a3234ec001228d184e00094ce8be30004b4a457b80025a822b3c00113011596000939e8ab70004a9c4529800259c2292c0012c4d1486000953c8a27000435b44df8002575226ec00122b912c60008d3e895f00046be44938002384a248c0010d71123600093dc88a7000448841518002054221dc00112090fae000934a843b00048d6421b80024962109c0011c350666000875482ff00048d8413f800247aa09ec00123250476000877c8143000410e40799aaa576a02ec0b113263b1a02dc4a900ae219c266400f8af6124a000c001001e) (ReplayFast.packedGroup 6 0x3ac6372869d258a082c356801702460494022868d0d1e16f404685fb090214cc5d58e5d1cb6001c16288ab0cae18742f88ed102c2159c3784e5da0ee42d482290b11c2a42ca372c6e50d5a001c00b8053058a235c9c18eb10c4236943f280fd24e23b7461c83f909161fdc2f2921f11560c6c4be8e5d00f22d9a72ecfe5215e426c72e90bc9d631b949c188d700a619f408692c52bc60fec0b18e759fca3cbc5ba85af006a3f5c26790448dcb1b9434ec6ad024a005c1628da50d3a49c2372c08d0d5a4b1474e8e41011a1ab4b3e88d7024604940228007002e0b1473a8ec11bea121423f86e49ceb0b1476881609c83578c962808d0d5a3a747f285af0d5a42d400b867d208a41cc2e885f311461e6c23f8da321622eac23490b28d5b04ac3568795002e390400380531cea1a342fd8e3d1dd539d64fd8025000e005c02982c526ae38ac46b933107f20ca473a8eb08d5b005c0128621058a38243564eeb87ae3ac64698e3e9ceb0c8c640c329079d1ab646b89fb01261ab400b80250c420b1432b8df50b8a11fc0b183f91cea49c415b8909190139d600b82c5004a1884a66812d046a3ac246ac3f9056e2422356c489002e1ab43238795004a1884152800700a60b1471692990d32259c998866d26ea2d8c8398329177e2b2c46a8e749dcf12a485946ad802e009431082c50cae169c2e290af1eea19f408690b51c0e210443184cd094e18fc85984a90d593b867ed9011201a01648074ed3836a14e25aed0131ea60a2c89c4b53859a2d4c20d8b5c9333001c4cc81ee9d9f10345a94ecd880210645b54ec181a6036475d402180422f725a8c40108322d42297c52f28e5264e1fd81b313260fda75dc43311ee00b4050814f07413ae655380a09d633ac475bc41908362e3a758ccf5084a2dda757c1b52c393ab675a81f304221d247b1857b06ea0e241eb4ea9a09e439484090dd1c2a434a750c25501ed01e603c94009d3b005c02982c52be226e4b4b86989d372b2c5f08bdd283a2f6274bc5f725b12b9e5738c909d2b52c429e4e5d86ae324472e8ae787960f1c57344e789ce4662749c7dd2d790f960bd83e49d2319bc48a4d87a13a4284853908d214a361c7f14e8d9f0a3fdc16490869d133dcc854909d1e2e5a148214e7b87b2149c65ad04321523f8c381909c8dcb014c33e88d324b60f5c821909f21523f8c84e85d30dc932a6b4d8bcc9903014c33e88d324b60f5c8548f73213e427478b90431457174c51749db9fce43341a59090936f47747f348dd8862028244fd2291e610e9e9f095ec80d70e9c0354017802e1a52432c25503b1215e1cf969907411b9602186e48e07010c2e886e584fe28c2256c5af006a12b226bc8f707ad133e1428a2a895b0a2c88b4487806626da052d5d92465005e23e801680b312a426688571969005e00b90d51b46120c00b8ff521d219f408690cb1c6e210443184cd0952437c02c863f25890166162899f2109005e23e80170bf6014ca8384ad00b2121ca83804b002e02bc05240599b4618fc02c8fed0cfa043443284891e15016600b85fb00a6541c02c84ada58a3a32255cb732c01016600b80592a0e02bc2439507009602962fd82c500a6020407440599b4618fc16a81c3091219f40868059216242cc73d90ae81033b744dc40599e6a3ccc7488f30802f120c46e801700b2070c33e810d1fb232a47e68de30c2216cc01b8c81118e015441f88411086020443188af099e18d43c2822d08fa1e6c6548443047a583c4ed85d3095a12ac8f1889902f61b943819255113e0294439879909ae146246ec059091257a200bc059021a3a2402c82cb002d016602c81c309123c2c23e82c524e2267c33e810d10cb3f9c7f48e7b1fd5016e23484a910c901660e1805908fa49c4162899f0cfa043401a88dd170209f485f805b2181237682390491cf6412a02cc1c3091211f493882c5133e19f408688dd1e623cd4799804300b248ca46ecf1d1e3e3c8402188dd2465385630b8e14941f16cc3958a0e9c2b02a42548e1508d13a4625495d91c6d3a3616289b89d130b2c81d8ca91703015413e8c7683873fb485a82d521d105860b081c316d2103c5c04e8780ae01548304e85800e00b2741c4330b4a357c24894fa9cff32340648c7a9cf712a46404e75979a2f745eb91ef175139a6314811c876b426c7f182d5215501ae0358c91078e0ed2731cacb17ba2f8443d8bcc995355cc8654b759fca42e4797828b1cc528ce7f290b905163cba407c5d70de11f3605b82c1057e06cc33789648387100420d8b7482c70b1497a8ccb081e33d20b0c419084a103466a4053a5f6025c08682c50c0e4be4734805318723694af1847709fa13b4281850502c23c2c7c88ff71fe228cc7f74161858e3c9c843907b06ba0f6a029c60711ae583c04b93831cd24be414e8a1d25f6043433e82c50916118c73d930d23e631ac10f82350f2a187c95f82cd0cae00bc02485a70b86014c96283fb145a0dd445b944a80a718bc14e8253017e09e41528da504be05846f18ff31e163f9c16d8f911d16363c407805300a2212410087cd0385058645d824f1cea395c8648fa50fe21fac8ee87cb0f3a002c029805102c2070c2ba81630fbe10646544e7b812e181ca624e759e823cc41ae88ba9cd3181c04b810d0cfa09e4731847704f2025c97d860725f2))) (q (ReplayFast.packedGroup 6 0x9564dc83a3002e2ac414883cd16523b744f388d50746005c12a4b2993720a4c14894f7270604ac97c83cd04a60c3ca3c848b09fa37d42588c052a5d2ac64dc8253061e09041d18081002e0f5c59482351bee2ac407e8edd0126159a558c9b925d64a5c6fa8694937326e43038ab09673300459c8bf891df055c4774ab195620f6257cc43303361e542fd8e3d03ed2ac600b8081156226e456ec60707ad279e4f38ad695a315845cf4ab1879a2e824dcc9b9053a1ff2513cc19180210145fb4a09944e5364613470188221c024f9cc21188a271462349e795a62b74a3e8ab0938b105ca5049b9812e1ff24bacffd2052409c7ee8319202123566108c45180e09bc4e247fd802e02045d047cd8f2a1d423e0d063202209f47a745639fca158c822426f9ac630820cbc66f12e902060cb8279010209bc09587cd0cde19ac4dc8081032e09bca7b87c10f9b1e5421986990d2e17ec0038e3c84df09e40cb826f033619bc48a848904f20f6478b426f832e1e549c54197832e19bc137812b29ee19ac040827913721f0633586690ee209e41d09663048a3cf4372c6010b4909be24481970cde09e448a866d0cd619a434a800704de195a356c4eb0a0223d2316c31d07b10dc606980d90059065e3568017032e3b741b841978dca54644f881970bf6180435694f7025602042199383096209e400b82732cc60e7c1d0885707b2001ca24831d0b4a18b4058802d01b20dc2372c1970bf61ab4a7b812b010210cc9c184b10c0209e43728273002e0dc404081970d1e10cc32b85f12c9a005c43286ad29ee04ac9c184b101a6036401681692cd23bc4af346e58b7a3552147c28f1fc91ab6244819686e330cc6178c1b186a0dc45a04197832e020421982790d2a04ac9c194f71e7a1ab42458c391bea12c413946ad84f2065c34a812b1e7a005c432940101020e149c188d71fae4b146bc83f902f9065e34a8df5032d0e9e770828f9aa642ba094d0b91eea3f9483b809d0251065e003869911ae1a54040827901260a3c97892c5174e1f3446a885d04f24bc496286950102235c0498ba70f9a235400b8007011a10cc07e85670efe219457c92450d2a16342e194f52cfa1a540be8023032e0f649d54197957a1a5431788d700ea005c792815709e214fc1d393bf139a4a8444787d1032e13765a58ad2874f303c6178c350e022d02147c2790d2a279c78b83d924e2024c046967d11ae020400b826f074e04940918bab1b4a3b0475d80ad08ea325c74a828e874f53d44fd966310ae0e842d28c6d063a187c4f9426f84f23c5c1ec869524e2024c046967d11ae020421980170b8609bc0928123175636947608ebb1b8202b41c3847506ea3a54280828fa8563aa2137c2791e2e0f6400b88652cfa0204a7a89fb10ae0e841b28eb520e64efc79194b71681095660d8c3528fa2d020ecd165213628247d1408183b209e44698081002e2b4c60183d7184a17a400b8fe318421f0413e8dd683b3020413c801715a6300c1eb8c25051e3c5c613825304de4fdc59f882511260dec610408183b209e41eb801704aa0a3c13c85fb091204acaf38081074d0a3e3ca827926ae597478b41d9802e095426e827907ae305c55e81d924e2094c00b843f106a1ff43568ad10bd2120c372828e95a3005c7f19401090a1b966a9909c8d5b289c84d41d983b2137455e8017182e09e41eb8255087e032441a88311196484c5688da30dca1ab2568c2790fee11f478b41d989ba005c6b181d889bb09e41eb801704aa09bc78b83ad8912579a137c2351bee09bc1d686951bea08d496280fd24e257e4985848d02f90eb64a684dc84ab0f141d68ad083b3005c56b8c45180e0764129825524e22fc2625c411181930f67eb848a98170ee41e38c9096932d2420e8c4a9813100c6ba4b39883a2ce25fac56118892fce23194228dcb1b945f98bf5187a3a846054bf3883a1cbc2268b3a8dcb2fcc60482550dc9062e0d1818a9ac752f46234c3b82ce05b40164c178f1a1e1c6254c05846a05c44cc4bef82f64c525a5cadd083a2ac2513c417082a2d2a481c903144e40541438f54944f0a241468f0e9207444c800828b1e890a0628285031e4909ee1878903050209ec6b14903861e35c413e8dec825300ec094486590ca30941e28ada90cb0f1c1e58ad28dcb2fcc07b8c3a8d5b2fbc60d8c33180a219456a469d8c6e0942240d43b08fe179a138c25304e2014e187821a802f120400b86e50f2a1ab400380531a7e1a74481868d0bf6289c71e8da51dd5240e34e82c5090253dc35680170dca34fc9c184b10c8e1e5400380532532259c74e8da52cc63baa34ec4811a7e005c37287950d5a001c02982c5021a3f94797869d0d1a17ec5138e5f120626e426f8491208a3a1c85e827d0b72459c8ee469d89021b943ca80530cfa043494c8e752171120634e86e50f2a001c00b80530902396c60b868d0bf638f47754c17890a014c372869d011a1ab49628e9d1c5a19f473d44818d3a4b143568125002e3904346820b090214cc5d58e5c944f1a3c2de92710bb6305a372c0170dca3ac49c1868f0b7a1ab42fd8c171b4a289c0b18eee9de30e2427581549ddf005c35686e50b7a3ac434785fb182e3694029867d021a41dc85a8e5f1b4642c45d580592165397e7978fe508f23f5c72f827d20893bae46983d71c9d) (q (ReplayFast.packedGroup 6 0x12141d3421b843604aa2fece1104820e6210dd50704260eb40358081002e17f44fd94f52cfa573c46b839d074209041ec81b907b20ce42198a3504361dfc1d18075090a0fe442688d5051d21369df89768dff1e64426418b8dc205ec217818a8bfb541c10983ad00d6020437f92c524e22ac4337826b055e1a5404989fb29ea59f446b8cb312b625941ec8533aa361b0462188f4878314cc1e083bd18162f821e0cbcd078233ca299cae71761084e0408213075a368c035866d0bfa1a544f88c6b13e614cc7eb8ab100e217646028b6e8a670e7c102853293e70e141c393b510ae3ba41724213875a09145b7808101ba01ac4f9821312960c6c2cb8b748ee7460c5bb8d611995084e03585fd1796020412285fb0c02084c19485a50a7f0ad4172421380d602045b780d5048a036c47b89f30bfa27c41cf8bcb0c02084c9c1951901ba123c8de82e50c7e1dcc29f89c10ab20304241850e8427020406a824501b623dc2198213140127ce0408b6f048a01ac1c28bcb17ee27cc18e88ad08fa5552602c601126d2fde03583850712020406a824501b604940918df71d752f2e2fe869496df17f4176808093e70eb41ec45fd8bfa020403582450c92190c6af89f3063a0c7c456895b11fa09b42fd84730bcd27ce04085fd05c24b1403580d5048a036c47b86490c86357c1d683d9073e27cc50ec68d0d1e176c74149f3810201ac21985fd01aa091406d88f70c92190c6af83ad07b20e7c10980dd0c96250603c89a284270914092812300ca084c05045fd848a02040358941063617f41d681b90b2e426c040864b165925062fe80810c9201ac12286431abe0eb4a7a812b073e250403282e30126251c4f9891d01fa09ac195898293e74bc416185952aad268e2cb8ca8907b460c41e93e692ef345c67794cb161d25868029433223120f641e92d7107205ec4498d1d1a36268c5c2494d98fe108c5bd475d9732340420a8c9e8bfb01ac0408245086617f4346868f09222fda2fec06b070a0e1c0408649048a190c6af83ad2cc6256c47e85e708fe04aa1d6c06b01024bec06d80d5000e23dc50e8607012e4be49c188d72cfa0eb41d0826704ca256c456848189ca23d428386c0875b020432486431abe035406d83cd08663ffc1d6829d0bfa1a34347849112b50eb6092812301163aea12ad4e912c1084e0a788ac80d701ac303806b13e653820fbc75d1aa101ae10980810c9609540fb806a84ab020412a8213075a493432589f30bf652ec24489c10cd2579c4bb954f0b490eb68ec808084ab0204ae7821391a6084c1d69271129a4e0c04092b509024b1442e95190cde2ac43fb8da32be6176c37f80dd13e652ec12a8991214e27349df909a875b234c1d68b6e943f001c50f83fa875b084c92689f307592f260a780a096df020424080dd16dd2f0e19183f6890312040954bbf99e61b1c67a4ab181020ac496244818912084e34a821309022efc04082e111ae2ac25dfc0810d2a0b8446b800707ee0fec0a7808d11591206095808105da084c04082e30566001c46b89fb07f259f40408649256a0234049802d065a256c47e848084272f0c040821301ba27cc03c8bbe9787020410980dd13e61a5417092c528763c5c5dfcadd11a6426a109c12b042601ac34a8213010227cc5df82e30c9211fc46b89fb1b4618fc5b782551e2e14f492d859506621b741a08c7b191a514c6b64bbf842602044f992f328763c5c5d88be3177e2f14ad28be08427084c34a4bbb9a5249448d48cf296eb426c596d3bf11ab55d446a4213842604aa56ecb7516590ec65e18bbb07622f22109c07515ba020432189f308fe023404988d311ae2af46d18b6f1e2e50ec7488213123a57cc3bf956d2d0e05ac1bb86c3214e273455d93bd26ca345a5b7c8d319512b760408007037127ce04089f30c962b72472cb6f11ca31fc2048cce91cb239420a8c7496df2dec4728b6e96eb4f8c20e840317952cb659b8b2d165d27ce4f98adda5f20f5a4f9cadd13e52ac69c183fa93e7235c1eb808115620b8496280dd13e619f40868097053a4e0ca3c83fb277e2dd25fbc5fb12b51c1e12a8db12681062e383818a96971c543604a858daa23f24f9c3d701024dcc1eb89f325f1287e15a8a8507f127ce4f9808115620b8432183d727062d2c50f88d707f52d2e4f9808115620374aaf83d307ae0e8c5a54bf19b9a0dd25a5d38301020b8496280dd0c0e0a7446b825328f2368c2458bab0a0a140c12a83750a7a0c244e68b4b24ea134c67a4b4b939a2d2c447882119e62e7e1bf8ca4969755d48c14b29a05622ec8a042f385e65a2a57ccee929ba2f0256dc6c112b52ac64f9812a944f08b457f49f3812e0f5a4dcc0b7058523566658b77082233d239bcf3b209e09f47f84255a9621562040c081002e1cdc12a860717490956040801704aa1cdc7f184832d891ff6a608adb2a06309239bc25529c21ff212ac9b9002e095446a829105264be4095938311ae38b49ab8da51ffe0ff44f98daf18362cf45fd8ad50e6e2d024f9c9b911aa09541498e2d1ffe0a449c192f90256094c18794f709621e5434c82411c56548c1b848d59372095412083d91c5a2be41eb4255937209541ec829105264be409588d70c5e3ffc1e9825f1b4a0fdc00b8ad511aa2ffc610822b13e523566198c1b045a289c5fd94a11869) (ReplayFast.packedGroup 6 0x507cb0f9679004a31146aa8c4306ca0e843b087690e9e04a42aa94309aab066cb3c810d06723ab4094409387ae2c7441e84851ac6024c3269265058a001c19c95e1051e27ec0dc941f1915024e6b183d7163a024c17193750c42019441e864f1aaa162479292f102d624726b1cd63163a066c242883d00ea11fcb0f83d7071a10cc1d183391ada3c940ab8d9713ee24f26cbc9572a8a599c9529652825300940948d83991657826b6c5c30e86379a6b1c83d0ca935769588fd6963b2c74659c4850b2e35b2636d0c3212a43ac4008fa8988b086c6a990bf2182411c8618e1520f130e6823827f1fcd2e960128b40963b0f5c23f8489137a001c61c82e30c422c743268d5f174a1b646594b1d8912121461c883d163a11fc4de8d5523ce35849e882c507ae0e8c19c8c452bc231b4ad989a30bde3572636c5410a0231b41ba93d928593586a738e6298db4f445b78c13019217bc6934c398912121441e865506721b6461c8025174230c46b08c3284d709ac63645358a6a369a58ec3d7071a498c21983a3107a2c746b18a35122a16242c9864f0af60b8c0f988ff054a2e2c52a8b7724762d3a6b1c3d704d60b8c792862105f2358a58ec83d163a28d46bbc5892c252c7641e83d7074611fc00393d904d62be4012862126ea0be458e8c389adb35b484e4303a87a0194a1d80fd060535d613585a49ae342746a98fe29adb0ce47f18e3f1aa5358eac286d112f935862f795e09abb2e2c697841d19e1355632a95850c420b8a6a8c59b2cdd353e00a925e9a672a642f78a9a9967001c6af8f2506ea0c6c18f8e330b4a19dc2f34c8ba4a22c142f789e898db0be44be4c6b9fae311e2f28176988b41cc6c14c39937a0f5c6e3817d06360dd40238ba501321dc40824c1798622e842f78c32981730c45378c2f106e306a5d2d2631749301618d83f6974b26f4023809904aa595c925421d9be2087215cc2430571199e14586669307001c4c1497d800e25f25a8c22b17492cf6a8e8bfa94132d4459e42cd859a28225a8c41316a12f0e17c8dbc9363005c6a7480180822002226c78d089925cea17897292330f24a6a48fb800e2462435c00711f51c5e38b8bc2844f089c8f242a98d6a0aa2080c10110d517861b389b080df01bc2f04bf7812a023c74244518c8e190400385a480a7094c0294223844611425e5c78927fd2e9632f967288bb08ac22e4135885a04d250dc65d1435034620280d0900f0b5cb1c4447888e201a5bac2331b2d251e1228946925b001c4964917a9d2245a4a8c00712a12d267d0909d1fc64ce48564a01897a3f5a41ec977002e26f47618a01074625dc00b89bd107a19b4337953b16e920f65a4883d14020f5c1ec84892cfa3d244bb8017137a2e9417a83a3004a2be423f84b8974b380418d8d5c969320f450084891e9225dc00b92631d221a643ca88ab1bea28d425e8b4907462dd60128af896df2a246be8cee96930f5c1ec800705f225f4792483d94020f6419c83d707461224b3e8f4912ee005c4de8075000e3b1c336936f0d3202643ca8047115637d49ce8b49276a0bd423f9237041e081c10a885703d60094596883c9693005c9b78099008e2e1a500c485091219f45008e910b2e3a22500cf4912ee122434c87951bea005c23f8a010b2e38fc57ccc2f14de306c61484c50ac12806b3e867d26de48dc3f6821504e62802573cd2b19de101466e473983ce078c39c4977802e12244bb8045013201947a4806300ce59f450f966307ae3c5c469936f1b0a428a50fc649000e256c47e85e692ef005c50f84892cfa0b8c1eb83d911ae0e8c7a4864b137a01d44bb8e3329da0c6c1fc89a7157a492c10685590132215c0238e911e4a23fc34c86c3170a2e3455b877f26c925de00b84892cfa11fc7a480070cde322c04c804715cd20f633e866d0d322af43bf8977107a33cc6658b7719ea27944f089f30cca15ba573cae71c02179c18f895a95cf3c9417c826b108d287e2428a1e95630c7c1b64a1f802e1224162867d0b2e3a247f1909d24c624446a94a01873e234c744494d96923092085c10b0141252e7f390cb05ae3dda432c0451aee0262426c86517491dce016875d8366287a35fc171261114ce3158eaf00310eb63978882874f4fc4a2a42b5a8ca0ad435f421b9fd23fac7e68fed1c2a3f62109d0cd1fce0d847d2418b95962f345f08bd9166211645d840818eba253420b841d16b101ae8588ee72169005e1d6821b0102062c17092c500d6036c06a800711ee084c32186491abe0e847eb85fd07b2213400b82810915005e10980810436062c170884d27060fd406a83ad258a01ac06d800711ee190c3248d5f07423f5c6d18ec70bfa0f6419c83a30c96037400b810d0cfa120c59683a683170204172869500d6020410d80db01aa001c47b821313e20e842fd83ad297621349c195190a6609cc9b788d507b2252c1d183f901ba02fc2d18af90e0e1a5c4c8877f1a662cb455e87731a2e33746868d29161e2e24695818b18c914ce1d6806b0426020410d80db01aa23541ec8007156219bc082891d0a6616924f9ccf50a922dda46ac39d29d223da3b9c9cd0ee5213603584330436048c092808101b6035400388f70142037410983ad002e043433e8f490c96190c32482e11966357c96283a307b2492c75d8339005a3abc7eb81b3165a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305c0308093008a04940918063086604f4046802d0a420e3c0ab801700ea195436c836f0722165c3db438f87ae018c00383650746055c04980610246049404680170672011403a84330ace114c09e88ad005a02b429083f507160e3c3dbc0170caa066cb048d971ac11d56020928c859f00b40a5c14b179105f600b865480c7024c030808d067205f416282cf00c6001c456831d06d90b3e030809302fa035406e8123024a023400b8339008a01d41eb8433000e135c45680a103660b3c1628d8311090b3e1eb843301260184092812302fa023400388ad063a011406a84d70f6e0b1400b833905c251cc1ba85c31bae07e4167941308ea3112167c5c300c2005c72086d90c9d05f6030808d0126005c3aa82cf132a234c60b909b213a0db419c804506ee3f8c2e188bb136235c478b8e4f287602bc0be832112c926564ca8093024a005c0228ad9182f024c02280e9015e165c854802b182d2b66003801706ee0db418e802d0a420e5450bcd6d0ca90b3e030808d0eaa024c0928017059d0e3e84295e1189224f43418ad8859f0f5c2198093008a01d40748dc1015a02bc1c3838f07ea285c44289d7191643dc1679082910b42d48b08884942f19546b68374910b34b46788b1107ca34623aac0930246049402280d30eaa2654003802d12c602840a5836c8eab0f5c21980070acd01860308093008a02644428755132b10cc4698e4c910b0184049804501320f5c2198755a8e21ce602281e103ca1d5222acf1711763f8a030c0611c2d018e4698d7080c3024c75d8209008a026411b8739037e018c03283d72cc6080c6a789bd10ca0b144bb806500ce013c19c806106ce479c2878e9d09d2147469995e1051e343c4ca84a7110a1152030c06100ca019c19c924b06ea1dc427786db097e1ddc622893d142e5782432c86501253aee75d8e178126011404c806500ce013c19c8ee111a6428c8218fa12152427c84e8e17107e1e6c4528469094e42845d58f491d8d3b86049804501320184032806300ce0ce41cf87712cfa12fc763cf170186430c45d8fec9d77024c022809900c60f5c032966328e2024c022809900c2018c21980a100ce353c4de83390e7206c4274850f06ce492c3b8967d097e03941628ead9a1e24f2748c713095d38065d68ead17690efe71983ed05c50ea61df83a89bcf2ebc2b08bb499a32fe456783c5173930b666886b511bb053c0a588dd066124e61ad8938910b20fc422879b110a229486b8c2d21a50ee61df83b915a524e61a4908e922b3f9441ed433215d024e24280928627173c51740938912024c18990c31fda439c14489f72865024e189809307b2428a189c48509123b1c1898ebb107a53d423f93d92c3e5944469483d9d8e0c4c75d847f094e4f64b0f89151bcd0c4e189883d1c010c4e763810d1d763a4484e89391b46116c42487bb0c7e0c4c7b94ec79d763b1c23f84a701260f0484e8f732152427c01e85ad08b620fc424879b0f76229444080092086498c7d08e3f2c76426a763c83d1a1d0c4e83a895d0625379e84e8fe3213e410c6f38e369d833f8c7d083492119349e4cf80249a1f343c6934ebb81260f62754cfa71d52435a01cc039008200f47af4eb18cfe5612756cbb90e022caa687d217153213146874ea986c23fa264acc87191e130c6464a7d86be3fda52bca7d192a295a561d22715853a8611a92869d2312247484a0394063ea2748c4851d2139ee73d8ff29d3b430c7f690eb26723ea2748c09307820f64748810d213a3f8c7b990a11b46027c71b88490f7638fc0654e9181260f6400389bd1a9e11fc74884bb09724f641078207042a086448a965108763c5c4698e39122324447f14e9181260f6441e8cb3878232ca737ce6f1fc93a2660990a29d0f3fac849834b21c13a1625d84b927b2081c10a95c29d073ea41b090ea9cf73eb41b090f89ceb290458884c9161d26a66478a7909923232477c8ef1351397e6fb899e9c83164c5d392f09c5b17c43274db5886636d200cc63f2c3e4f643b580189c472fac6f84e158c560b0c708d6151d7d2dce3228d5f16e118665b9861896e3066c2bd4ad996e22b626bac2b11ae9368e0218da280071cc40e980029967428c65990a89c03599caa283c5182537de9ec863e9a4f2a5c68684c71a4d06be0d789b8926b30c449a8c2e9be33afcb0a8ee89bdb30cc56a8c1b10f630ba049c485012531063b8876b0d82230a50bc061000e32cc9ec8a17097e3afc7749175118527be0e689ee8127024c1768c409bcf471c4404c4181260ce441e848911c23102624cff51aa6432a620cc171bcd2b666118c4915b20f946204de79c465782342c5950d092f1e2028bc69baf066c87e4c3985c618844284be7841207aa531d4d7124119462c68650932b30e486440c394c62f9c53189950185373646184be9b8f243418240399eee00e47d24dbd9f023fcc16990b89b4700f47b04d639fca22ec8574d3397be29842648bdc99674f446c28d330bde343c2628d2697072e2c5c184c317112c765d392cb0336193a082c1051239024e0498cb293f700b418e83a093f32e2c6788d2728fa34ba094c9f91715024e1eb809302520b140038b1d067220f424284892bc20a3c4fd94f50372322c6aac31b07f21da442b412981260f5c58e810d067220f4242847f091227eca7a86550336) (ReplayFast.packedGroup 6 0x50c2799c05312f1316e04f830692eb388c4ba943318b52dce219864d16e53c7e25792569dd723e43a74ecda01644041a5912e8d7b4eec8be86bd26f939a6893943320210fc605083f11585399e47b83a09c871f742dc85af2291388e8088d53224d381e80c9433225d339e00e8e4296bb2d744d8d013286644a22f6cd5f0bd9102e4d8840b082e0ffc67349b1936231fa5e3cbed178e2f3a680c65f206d28966788a2519d12e3e0d885388823324c5aa841118e1264e4c983312a0a1ae24c9c3fb1326083ca828b8e996b1f7470347f9aa0a394a345c7f904b904a60948b4f14aa2e2c3458b8898cb1b3c39e87058e0a25e262dd08b220a44f418c913e874f0dd428783a717e1244e30f961c91bb237419948858e0a16921afc885122640bc1af8f96982b02ec1f782c292cb33a45448aff19ea01fc4b248ed99de319454b88ed1a1927d667789f51711301638d8c0495d7189c9034ae199222bac1e48c7c8787313462d83c315c1184e0f28a2083c7079c0f1861297c73e1c78f911a974702cc05044259d9a30545bb426f884a09ba5ccca97018a2e22212cb991a0210945bd4b99883610645cc4b7fa15642747f185791ee52c6647c874c92a31e544a88696960f3dd485a81171e5d0006733800095a3058c72e479181661e422bbc577239e0eca55acdcb133e1c62534cad114d22ad2568c419160d121e37b85ab090d2b0647e8696957f2c642628a4894d3106c560471f87de1c7a532cad11745297685e90bb0e5642da269c23109a5271e79b8fed21ce55848614003938e0a840014a4b91763d82001c5970005271e00187018c0e165a001c0030cfa32d20dbca65149629a43808a5c8007181c00195e70bf606dc2f48abf058a192c5f08acb179a2f8c4e38d70957f579c303909b1c9e2e820dbc0030b7a001c31085a5036e2bc400b95e714c10fae05d8e22836f1a3c34682e12cf20fac10781b7233e0bd252fceeb1c69294e0f493088007000c34a446994be2994b488a68800711a45788abf058a005c33e909b15122a5c8558f730006032231cd59b2b72294a234cabf058a19f423e909d1e5a410c85590a3213e16cc01b95c92466174c41f88430f3622bc23584690c72129ca4490a096bf517473487e4957f181caf383b517410ede55f8b5f156a0edc5bf4f2794da15845394bc597ba2f8c5988701178932be2128419195d3c8e103868103d93bf605a80a09daf3bf45ea841317712bb65768f231dae2c0a791c3c3077633fa790caff283a33aa78fd1250626447a40ad349102a48f278ec78b1a913c6667795511a513c5e10295909e2b30bc61484c514dd216e4f6885a95db324463f83c915d93b5e1de8b2282c7058c76b4f0189c635ca77ec42108362eba365c45b0d9628c26c4c0071b121da49be4efb8a0213fc1bb4ef5a23222ec8024ef1a4ba2ccc1fb4eef8d9e1b542d24eebac0622a2773c2370a42038a770c66f020935fe1b78d7f06ed3b1e0b381989d7729845ee8be11b0a2f64118882c8c6f18dc1264e41a21e50cc80041bd803a06f270bca6f174201fc56a4d6597820fac922471f8c521c7a5e4ce4f21352e3e0a583328ccb45945c78bc92179089e33282268ce749f46b286729bc312fc08392ea9baf3fb479b828721452bc657890a29ba312bc2d24dcf8b8249926cbc8d31b07357c1cf4d6191763c2a6a7c5db1f8534f603f8a969a73047438286f0837b006c0de88668737357c1cd4cd1a58633c2500ca0124f9333e0b98de087530d7488843a587520e92659c8c303f1312643392ea982f197c95d4bdb81fa53325e4c3571fc92b0e0a58334877333441dc8ac2971f459484d4ad9a52a2f7a551c8c3097124161fb83f9056e241253ec5591ba2143a4ded45f087e4a946a549b198ea101464f46518b3619424cecce319ea100c5c74995a4f61d3a205cccf081634024bbcd85179a15845ee49658f0a3522489c35d1f9522164ce901090cb17c442847b78f6e219455484c71a71219626184c915450e3e1c7901a8e7326bc73f40d199ba034469543d5898634221c7d1450696442219ec79b110105460a88c7b16aa1074649430386ba0d0c885415182a233d42118b7682a310544894099863e56c2049c7430e7a36d2046c7970be1019e25e927c80631224018406586b65232018c4850061018e3b88dce80c31624945403180c20f04049806500c60f548548e4d024604940468017008a3f8c84d80310d360c0c7d04031800e42740218e4d037e258c1b880a10266050c0a58fa1067a00c2032c0610782018c1ea909d10ca25dc85485ad0126011404c80652086019c84f8e4d137a038c39c8fa10082116c41f879b1966129c440406380c610cc1bc806101260e3c04681250246037434d83d9078242a484e8fa10b5a0104003909b115a05440a590a5211a116c1a284aa871f01841c780628f6f2ab46a684c51a79159e85a835b1fd9115653e8f90871f0b141ec83c1213a024c022809900ca3c5ca198fe280c7018c0308865011a001c04983c11fc642a40918125002e10cc02285670d363e8484d830386b632447f1909d117635c42f78bda80c70f64030c7b700c20234031838f11a6024c09181251c9a42742298303067211523dbc063012601840918125011a10cc09e87b7000e22b23dbc007012601840918433071e023400b80450ace)) (q (ReplayFast.packedGroup 6 0x13d600084f5157a0ce413c85e9058a18bc1d1859d14a224522cec3391cd216744728bcb177513d627a83cd148d2f2e5e593c8948f26a4162893c89eb13d41e949738166130227ac007000217fc4bc86d10e1a0b1400084f505c20a4c2a894730eeb11f462244f5800e00042ff89790da21c3400082e3046e001c2ff89790da20a4c16285511d7e13d41b2847d1d0a3d3227ac2e312f21b4432285bd2b6205ac0b984f51eda545c3ba89731c6626e400d80b30ac91cd66998d0f1aba3cf217fc73505fd157e2af8a4698b709840164c4f97e24b6c664473b845a1cea60bcc17191915ae7e68d53208d01f603e856a982f323c60b8c4e98af1e2c37c43499e0a0d247954a05990e323c53c8a0518f52ea621983ce93070b84026814480cf019c24548478c7e47223d4c03700823c0a061cf3d15ba1ea2000c0c300021776170812a896f0dd47948cce8187030c00082a50746122c5d4848b108e030c00086210bba19ec25b898305c20b141d18279053a3ed45168f5f0c9e561463685a71f0e315c74389db18b63c2a061c001108e0bec79e829d0cf2030c16283d91c2b0ce449e4847930600042458797108e3ef477480bb1dda354475f8e150e3a07d41c48d389f7b211c4c1848b00020b8415282c507462ea413c829d188e49f43fd820f040e56440a88914908f260c3cb848b00020b8412182c5086a0ab41578fbd08de11c425e8109276a3e5c4238ccf1ca63c945f884a31a713ef693e829d1e7a0c141ec80c3041e081c9f28add1cd12ea67eb8f3d17522f7c530923b17993eee7f390c905163cc27dac2fb188d3ec6121820f016638cc929832106ca01344cd4c6d991e29e458ecc7b106e32324c1c001058a122c58e833913060a7479e8b739a6624f24c1c6d90c9a311c2f2927d05f60be425e898326063afc2a8870c963b1934000862105c2090c16283d307b2357c14e825f04ce3ffc7778f6d09e213ac0268f4b1f623ef41598fb48e0b3cf473143bf8486230cab183232b850b3e129830f04863afc24c8533077e219a0a2c253061e090c17c8261055e0b3a000c2e300021c1406e8145053a3cf41d18ca88e0b0b140a28f3d053a34cc7ad447381ae037c0164145828a122c2f28d67188d00060a282e3000e02fc32686450002066c3828257091611cc39e87430da2024c69c447385c6051458e829d00021c14245837507ae001c04c831d12f211cc4564705828a000458e829d000e0dac1b294f716e6112caef400185c62c7479e829d028a001c05f82c51a6631b406b80df0916000412b8e9d0e7a1d0c3688704800307940b381e1000200b2636c2e3163a0a7479e8d33028a0b144a286d91d39251619c8365128a13c44ba4b1d8c9a05146368b1d188e122a636c2e3000e05147b28c6d01ae037c7638375091617940388979064a00b27b2c73d0e861b447994ec784a60c3c7634c6d828a0b8c00382c518da122c2f28c4712f24ac43688f4c98db3564a388253061e0124b088ee6988f3d947eb41459f660b8c0a280dd037e3eec7588fb90916311c51688ef135231b27ddc2e3028a037c06b80071f76122c62385e500e251e451689791f7f258c01684e511e937f61c28dfc9f7b0f4c28783d904ca099c01684e512f13eee17181451f73094c1878169033129f61a289391fc11206487828e828b3ecc171848104a60c3c7588d511f720bcc9f8814507a629f41c283f494fb083c1018a7c828b0124a78848f028a0fd27dcc2c507b209e448a448189023ece14e83d889033ecc1718fff1f2e49bc7da848109153ed631783a316611206322864d000e2a7c0389479145a17949c188ad1abe12044bc4f979f2e0f620e5cfe521723cbc85881cb03f53ece1628fb19fca42e479790af051650ca5b9cb7307ad3e6625d84b9020e57c27cbc25f07a5311e623848a9f1351e42454f87935a24f27c0d433217d3dc67fb94332199042e433838b02153db64bc88f90d813da63fd8d0e8c3342f47d190b9215e423c2d5861908b53d961e694789ebf3d84a198f769b3336647334f5b9fda3d56a1990c29ea7097c14e4f4d9a1e3a725a6c89516992cc65288b309e97155c0f948019e0a3cc479588011e813c3ea1c867f1bfe0f4a716c20f040e07aa6d0c38d1c5921ae180886b05fe1dc43b58735028e571a65acfed21ce0a2c79b4c4da8663fb25a6cff12866431a44acff121e20a2c79d481190224f1a1f8c38707120fc444a80a08f532d3462690151fa2402c7878dd30f5232d2626cda11c863132208d3f109d10bce208944b28a60bca3e0c7c11cd13d164d68e229d9b3f14a198f9695430324540ca8115111ede3db86c71541266e081899a9a03001cb12816f12c5314e63d8b770812332a628c1d31a0129464d488e50b3a13245288a88989b0934a1987e92256417cab78f4a8edb001c1628e69166245bc8b581f302de1db410f8c5318a23132680d141286640aa598cabd1661339625f81032c9d0f5668c83d51a2d315ea198ecd060750cc1814c5399e2316460b8cee98a30ffc2b08c50989b15846264c5198ae34046724c4d993a34046284b4d9eca50cc7c44b318b3a23942b092bb0cbe31346298409169904a60948b308e1b1c342258d4701322fc26a3c4f106ca1b02664d46706e933163b185e688971d842254c9b880a326a375ccc519921bac6a34f359eb6) (q (ReplayFast.packedGroup 6 0xa5c01842ef800e3544a31814d9546343a081ce430fba40842d5901c816b0004018814d094602d438682ef10ea28d404a808f2b8a186cac2876b0ff2001c081844705c621aca398f0112d9040e0008031012a09e43b58771000e0b1425d820f1336040c33f850f0436054cab2414d800202d425182ef00620a4404a82ff0cf2188c30d95850ee219fc2878153029a560462783d28cff05ac0a181690cfd0bbe25180010ff2001c0188291011e0254177844705c621ac2a994728a673e047f44447888e1dac29983eb0176556c316c94707a5111e9da862285df0004018829104f202d425190fd0b4e186cac287f90e1a0b1431682e105de571425d80ab14a6086a177c031052209e43fc82c505de4ed417f91c50266356452981bf09d6343c1af8ecd014e111a316c00100620a4413c80b50946186cac2870d058a140431695c50976086c10782070206556c94387068c5b1fe416293b5108d111e811902f204e40b48148fdd0b9e1a8c223452f933612fa251c001016a354401884a312aa25bc9e387f90e1a0b141e98433071218b4171876d0f2e0d7c08e8d0f0a5e12e2316c4a300020f4c05a8d51006225544b793c7012a023c14882790ff21c34162862f05c2251c8de83350e2e008c71983051c5a0bcc7038a050a1e1edc316496f812a023c8be84d9028e529c5fb894701ae0b8a4aac0b51aa2128c9e3800112aa23bc3fc82c513523a724aac0b51aa2128c9e3800100621fe438682c512aa0b8cace80d702d22fda4aac03105221fe41f584b90eda343c4d644a3800200c413c80b51aa221d43fc80070e1a0b1419c84a30b8656149ce8367154618842778d0f12e9128e0008031079a0a4405a8d5110ea1fe438682c512aa0dd44b78e9d12e60b8c05f8257074e1e5c68786f1023a12e4b0484a292e7188442b8d8d066d25be3fc82c5276a3d324aac00100620ce414887f90e1a0b144aa82e111ca02c462249558ff20b144aa84b91d59255617189550176051c5fb495587d60b8a49bc7c52651211e30d95851e990bfe04a8bf7055e0bfa311c8470c45239604a967f17ed215e159832117ed1d7686494331fe519fe1e9848f2b01155613c8339079a2ca433f85551176449c0e98f8c8aab40440e98f66816b02d438680010062023c04a87f9000e1dac3b18645058a15540d98d0f0cea1a046ac85571dde1d3a340c99b12da12ea2aac0010062023c04a87f9000e1dac32682c50aaa06cc68786750cef0b8c18084bb1d0a1d744cd45558062023c04a82910ff2001c3b587630c8a19dc48f8681046e1d3c48f86770ee2193427582e31eda0bf41578954816b1c3400082c50ff200c40d980b51a1d06ce0188857218502d604780950ff2001c322864d097212fc0d98eaf040e02d44cd8d5928e6367c2aa896f03dd06ce14882e30e2e1c4c1598bf70eba06cc2f383f90dde0c841e9486b800e35644b6485784f231323fcc09700611dd6a398eaf23311dce3a18c648e1b11fc000467f96c22ddc55b8b8b16a22d3a273cf911aa63e920dec1bd04e5135e623829c82530bfc43595ac800304a443a800124ae00042de812909ae19fca31885101ba0b84149879709ce0f4c21985f10712465c179847d1cb9139e09480010f2e19fc1e68d3f09cd19fe3868001025221442de94631aa2001c162867f08fa2a8c687894512791db64d4893c8e1b0ce4000812909ae16f4a3182e1058a592c14987748cf73964a198de48c5b13fc280835e86530ca46cc421b988a086ca1982128bb33ba474244e79aa2203c43244d7800204a461c4301800e3ba405d87728253139c09480010602035406d8007243a495c26b85d92ad222b41eb862d2825139e09484e706020b8427ad3832491139e0008293025219142de85ff06020b84772800712f213d423e938329ee34fcab488ad09ce1b8c33d8a6708961c3427283d306563db227ac0010bfe0c0400389790b7a0a4c09482e11dca19143a3847d270653dc69f9569115a540427585010dc61fe40aa893707a50c060958129800204a427a871326fa0b8418093d3086216f490e925729c61a142eb857b03e645bc42b917c860313d4094800700020a4c32285bd0bfe25e4833830107a513d600084f524ae175c34285bd29c6487423e8129000e0b143b688e512e629446878fed01d63d52528caa3148f12fc18b8c6292e705c41ec48e5817e15ec3e0c1e904ad1db627a88e507b11c5e9da82e31c6616744b944f58252001c3228001058a0a4c2ff89790e2e0b8406b847d000e3bbc2ab917329fe593c25c8d0f0f8213d462247178c5e00043228129000e17fc1498279058a0e8c171859d08fa3a1468786811c66006c70a83d30866155c3b646819e963bbc2ab868129fe0c12094c7170252000492b85d7243a0f64a0a83d6928b13d485a471780020a4c09480070c8a16f42ff897906022514170871707a5251600085bd0c8a001c09482930bfe25e418082c505c611f41e9833929ba45d41078ebf09763ab227ad0eb06ba3fb2180cd5f0652503a094c4f507b20ce427a80070c8a00042de82c5148e10cc6af921d29c6024c2bd88e505c20c044a28d331a1e1cdcb049309113e354c7c88fe503a204a24a2ce9d01d62512472c00124ae176419c82c511ca3ab2523c4f507ad239617185bd243a538c2ce93b51f6213022ced68f1dd1) (ReplayFast.packedGroup 6 0x26fc67c475b982a1d6c67f8cfb195a376c2b9475ba8be158481b88351646350c3ad88731172146234dc14d04360f3414e8f89256213a668784d99d3a0c0e72590b484370ddc0a6c395029a298c10d830301ce4a74484414d829a13a40a68975072a05346268303046e086c0738433004a3be431085bd05460a6c34d825f299905361ca865504360c0c280844b29fe039c0a6898709b2011c33f83de930f16f423e91f71df212e4012890f9a1e37b226cc3950606086c0a683d3074619543178f53053a3ffc4878b3124de18845b1414d89e2140415380070682529c24784d92832004cb2782a30b7a11f40a6835292273fdc85e82d31f091db63b6905484370e5410d8bea86670ccc198814f2491086e1ca821b0b8a3be418180e7122600946264913872a1714329861f054e001c23b814d06bd15ee5048c6f1d9e2fe2208c0c517f5086e10d8975072a086c626830301ce18bc208825f004a3be42de829b09d30e8c636441193522af460b421b86060e5447781d91ffe0f4c0ec88ef07120e1c21982a70caa08dc10d8621082215ec28789872d1e267a208c43305fa4e4456142fd85fa533210dc8ef054e086c28791bd02a6104210dc1d911de0e241c3843304f2039c1538655000e15442bd892906320a74012847f04350c664898efd2c9d0c0e1818b9d00920e5426d82a70caa0c649aa94a713524d545d1431986062e740248395054e195426d92c726aa529c0248dd901ca02ac82881e929fe13a448789ad2c120c642098b6e973b0e545ce8beb94c600c41ec83c103b201e45d78a5b176e20dc5da4b9d86060e5432a8b9d27a6217447789a9174727446384b9d9bb20a9c32a8333066a4d546d284db1df2025462d4303872a0c0c531803112130f641e0909b1ee6199403c8fe305a62e72181c3951212319461e8c3904f219549e9844b22de45ac003834107a60e8412f82652662243c012816f02d200b405e861f0ca617147b88303068f0d1c7f0490998ca45ac1ca8655187a0a9ca5393551df216f4484803107b2199403c89a9174524261ca8ef90b7a0a9c8d094a70caa53fc4848013008e3d4c17a49099212321c61c4909933e02ec4848bea990f1fec687894498cb0e54631c5570ca9313664889a91899316e2de8f52989b2b3c5ff887b17f128965128cee987b0e547a58654872b02341ca4a058b2a1bb4a7d4395940a0e540b88c3c91cb3b1c06b88e5053131168a19433205930f61bb8a05811a28124e8c9d1216930e62938c6c8333094c1878198940b149c5024c159a9615846814bcb84a62a36546829a87870f0c64843a9a3d25a72150c47d05410d4e1d4912306a60d5c8084b73987a3c225a8d249066d0e560468665072a2dccb25808d16a20ddc4d48ba3177700c403c4b7396a20e54326808d06ee0f040188b4f1a662dca5d1c3c11bcd2d465a88395011a0f045024b738cca379a5a8c395011a2d44046839506721414162864d16c300c45a78b7296a3592c0188940969f01e493280288753448c1d4900495bf40046a9910e94a3023c132818705e10e561ca808d0cc926266c983fa872b2af41ca8007011a29444c489a90c5e305a4c4c989273252a49cd87690ee218843028db4913b343c44e90a294a30e5444e808d140b19944d490a292eb22746364587890612141514395811a0ddc1b78a051aa21e5c2c38a51063605cc11b839512ea3b9c1718e330c4226e45d14a51811a28141bb8a5106dd2816046800715be560c4bc85ff14092b7e04683770a0a2bd4547c33914b30b146b84865a8e227b47734395872a0e44432829a94a335440a3833714b2294442b82e294b335440a3833710ea51c498482e1015a28d499f88510535253e6af894e94a70abc62d4a5198720a8a51ac337020209da502c267053526269cc825f055e0a641cf809511ed25d6a54825f15190f0e1e183c915bd25ce64590a892df122ca3c829e92ab3b8c695486b94b22a3c5248459155d211e7e0901306c244ea33ac46f0cea12e205ec1ad01791ede198877588660e242f846239af2464449780e2811b0004241808c859f12f47eb8f98847f12e425d80692a6d023600085c50eea193c310962d059e0f5c21980310c4613f423b84ed05de02347d48f3720fa436487190e5071a0e2401995c9015208fc84a4775859e0f6439083d70062188c00083391e4a3cf46998fed1f5243ac01f886d09da438a2b4d0090059146e370817b0ad2146a3b6cf9b06c23f32167c2cf0fba0002167c253061e001c00085c5059e0e141c68267011a13b47b643bf806636aa046c08d0c9d0b3e000846104a60c3c148876d04f2188c2e283d306720b3c27e84ed077e193c43a87b6877f51e400387210c8a53fc1df8d0f1e6e3ea48758fed21c600cc43643bf897212fc0348774859f0ce4230827909fa13b40f98237059e343c8738fa91ef63fb487290e30b5e073ca5f42cf8b8a0b8ca3c862106ea0efc25c8c15059d1db6000876d04be1f723b6c0010eda1f76242829c8edb098413183d30002171421a862308c21db432787b79aa21e5c66d476d86ea001c4bc8325131224720a2c375028a0b8a38bcf3b022e3dfa386c48300011c1e79b8fed219e570487343198ff6343c875909521b2438c83e83470631072e2258f6c80d701ac0e546238a0a0002251d4ff21f9000600080b5088f)))) (q (q (ReplayFast.packedGroup 6 0x296c5628baf17662ee45da8085294a574446643298c8619240018c6b091617ec3468d4f143a256c13483e285ff0f041ec803115e20ea20dac14d0c0e06d4b3e847f012a121413c82c5000e0bfc1af829107a6287c19482f312290d7e17f85270657054484d42ff829a181c0da88d72cfa11fc04a808f0c9218bc00386bb07460a441e98a1f065216548b982ff06be035c5b1832b17ed0d7e0f98e2d05c6150491b82a50e720d7c068c0d116dd0bfe14883a308fe0254242808f000e05a42aa82ff01ae17f433b821f0f221ce40d9818d16de208c4e2822f1a563474ae88abe8f2329e45448a9b138a2a7235dc6bb036a1214162852716911aee0a68607036a235c23f8095090a023c13c867d000e1404278855513fa035c2938be30cca26ba1d4ca7915122a6c5ad8a9c836b053430381b509da118427e862f05460e8c1e984330752157c31c95a91dcd18e65a38b0705e60204a0c89cc8abf2af431c8a7f0abe1aec4e28a8b13e6490a35dc86b15490ea60a68607036a141415183d307460a747a98fff04ce09941d444e183e6150473f41b59666053430386430c920b1400382a3053a0e8c1e98f971ffe10cc6af826704ca0e2c477895b075208dc0da82e10816143c27086bb07ee525c1798b5c881715646fd8b4a836b0b8c0268df1036a143c2728791005906d62ac81b5192d0ea64778007029a256c32486431abe18bc5b181f307521504275821f0d82364c2058c7a96c7037c06b8fbe968f1c5c8724b3389e20534303800705460a74b3e88d712c22ccc4ad4b4582ee2422599cfff0d8106de0db8add160d102e064840a81a303240684b3185f234da573cd851cd123b657388ec95af240c7204aa188de373253ac48b1fae000a042cbad177210145d7400b8f62002c0424569864e15a205ece2d01792776367873d0e863cca408c81105e526b68a68f59205657048a9440b993e31fc63a840b13b9221e21989ac896312c44e443af910e0eba0d4c72d0351275699781d892ab27544aa423fa2b608fa539c2411ec929c60038dc68843108460c4107820e4de23c3c5531e011aa63c386a8949b03747504a25841e2f0a17ec62505f928661e6803093af091450c49bf8486355a373c78f0dcd04661a68118936b034c5de4223885e088a4d6c7951c79266611a8998934b091465c41a98b6206a22fcc4330bf1265e4d28996935338ac34a49878b7a25d62ff85a485a70b4c7f3496f83b2123c1a0441f8bfe11fc20f49618bfe122c2f2829c921f331c1dbccaf076d24267c4829c894b129403348b986ea013459948878792329a42dc4710a5d209653a8a7114e6131c61b475b89161fdc79e46b78916311c79e45e78bce1adc6de828b1d963bfa39ac8bb21851ade2f388bb05a742bc1698f768bcf3f947f38ff71fe23f8439786a51d25161623f842483e3258c0f8441f8522179a203c41f1412101c5b44013802616122fec1ad2b2110862098407084233522aac16f02d200b2252d2450176267ca0c84a5005a11c49ec442588fa0a8a1cad0051aa6446214fc5fd041a3c5a0fac3ed10cd074e10d8e5c829b07d4282839503a6298c0a68d770062122c0ab800702e208dc2cb8e9b00f23cf41b28fd7242a12dc35b8066843710944eb41d3843611fc0fa8047011e09e40a683950caa2094a7f8735157a13c4073850506721954317800702d6333c297927f1a1e36b4594897b03a62e6451294f910f6106455b41d39682074c711421b872a1cd407381f5029a0a9c003821b125247dc23e84b91a1e16f477c89b50a0a385210dc735072a039c0fa850504f2053432a862f04361d6c28094ff15ea216c003817302d60a7c2aa8d0f13361fea2aacabd04f20ce46d68555173212f42b08a24853f25bc033829e90b7141424584f1046e039c32a80070c3e3cd40b9816b133611c4757802d0aca02ec714475b872a07d40738505029a0ce449a8cc712c20d943ad88251b5a31447a248258a0207d23adcb3f168a2d1c41b8a4c8e6b07d40b8814c8e0b2e3420c8cf28d3718845b1933089b32b4c2b08ad684370f3415141f5872a07d4531821b029a13642e2848508ee194ca6f861f0972343c1d183d71fda439c79295eb12ed13660a6839503ea086c26c8a6307ae00c434d8f251a1e1c1226cc39503ea298c018848b0e6a136234dc37507ae3c9418d93b5266113a66ec80e726aa0cda0fac21b029a0e540fa808f05220254242847f05b6188426d8e5f09d2343c34d41b393ee06ca34dc9f71c2913a69da94cd09750b6e2748d0f05b513a600382db126a00946ec868085b70c0c0d941f5872a0a9c00381f50b7a47dc23e84831df22a8c27441f5829a086c1e683950caa0a9c00381f50b8a11dc3298ef90c3e2a8c68782db01ce26d448742db86ea4d5419b8dd91e9507d60a6837504360f3413c83a3072a0a9c32a862f000e040c34d9459053a094c2458463188e01c47da82f90a9a112c93e84bd276202ec75f885b06420fb40fa821f046e00b43bf81bf03e600bc05f82a50e4212f475f919909a214743ad8c0b27a20b6c21f8a811956043c67c475b86ea0c243ad8887117215cc5818cab02f2209245cc88f10422e7a443c561087e20d4410837f196d15363a387411a710b6e19c8835106621cc405851505b6093c3f888871a2e153455048258702209444988770ae6) (q (ReplayFast.packedGroup 6 0x30ca1bfcb5716b21314527435f8d6e25da0dbc3d9036e11f41af81b706fe0e2e346868f0bf616f40308e090c42187c6c48ad086ff0d7c0db81d380c23824310861f07ae30140e9435f836e1a3c346831900c2382218cc253061e18842f8838d1a9d06de1ec81b702e20f5c030833906ea3c9418d8f3d05ff058c6b141b785fe06dc1b2823707ae0e8c030800706320d7c78d8ca886bf09bc194897f043658544e643198866122c1c58fd724fa019c25b849906310ca65b396a2836f0bfc28783d700c218bc6fa80e7036e08dc1eb843309160e2c7eb8067244214d418c41b786ea0c6c0db42ff87ae0e8c17f850106ea3c9418d85410c5e154c79e8f57179e2f1c5f6893717d10bfe1eb9515070a0c6c03080e70c5e06de79e81b685df187469c42b38dde149214fc0610ca90a261ec86d9029909b647f81f3174908fe52a880100fe2ada117c011003a216a0facaf71601078e4b08b45091506f67898f5d06963d0a0bbc0390eba3d7c29985cf145e3f9c2d7870b049905168738fed0512428a042c54915390186003808500c205140bb8645037a277414d41bd8d9e261a0dac2a30536023c029827682ef01840a280850c96170c0188b4f02ee143436c83c11fc6426c7d0835b176105de32580310b862d3c16286d907825b1a0a2c0610c960514000415188ee12ea0a2c5030109030e7f690b506b63ea2030c0c3010a018475840c3810a0ce406180610b86140c0a28585058a0bbc49e4145810a140c19c80c300c2170c1628b60820b1d8466240c3810a0184060c503000102e6244800280c3021428180c30c8619f404285c3058a001c277850709fe04149e380c10d62018413c8607028a023c04a847f0172054417081772d56035c4b18d9a82ef20444e789b082a307cc4e7852717c5051630380c3054501860428105278e1ac435785c30182018406186430c5e00c40018253061e05fc53a80b311b2359c3fb82e1053e01e45e24105810a030c162800706721b4c4ad85fb020a0a6c1338af51ae1041600380850da6256c2fd80c30062000c2f2848a818702142838105010a170c06093c70186181c46b80070a0613fc1e98151028a3c3c10696ab23f6273a0a2c279058a001c1328177139e051448a41518b8603049e3800702a23c3c10696ab07f20bcc85b4151858a001c148826516ba05440bbcb6303e505163598afb05e504160618607010a170c00386d312b623f4b3e8105083e0a72082c2910bca02ca061c0850a0e0f640428007018617ec369895a818700c4061808506ce001c36980b312b6179427f83d72d56504a068c43307ad030e04283670746030cb0a8559139e235c1fb82e1168e225423440c3810a0b1400386d312b602cc2f2846f1e7a11dc0fa40b38a06122a042c0850c960532042c14d0186122446b80850c86001c018808f012a03441b783770536051c4eb925d028a0b8c52980b70166094c1878171046e04141c880a0828b094c18788e51dce04a61c889ec81a3030c0428031029a122446b967d08fe19243178291143e04a417084892cfa235c09482a500620a4450c83a304f211fc24283390cfa0b146a3837510ae16745f88e850a82034473481031d9a36b462289df0be627bc453412980620a4404a808f000e0b8c7788129017e286423f8485000e351c1ba8bf104ae27b419288650d02078a05cc53b13fa14dc05c936f094103de2b08964818702140a6800701860ddc1ba81b501ee0214061837506ee0ce40a686430c920b1400383d71abe3c9418f8f3d143e256c23b846f1b0a24f207bc08501860dd40a68643000e0a74a268253061e05dc27e846108ee13b446b80f7046e21941718145020a0c8492e83ed10ce00b2082c2c3137202cc75c40f791ae0a741298377289a0dd418483a30672190c16281bf03e635cc05f82e123fa4df411f8105037a03dc3378622837b09e40de41059046063438340f784da04145b7818d18be08bc035883510622084909837f01ee328c2028cc084db17ac54b4105820a23b41188573112219640e491a91bbe31542028c68837b43c47f890f521da3eac2d594be82ef0214061944d053a0dd40de8237091624244b0898302ed06f6042814d000e06f4833896112b506f6a26829d17e2154c245890912c2019c0bb80bb220506d630385fb12b60c7c1eb4105952e290454d88271505030e042814d0c86192400380c30c0e17ec347847d0d1a256c0b8850102e605ac29781051b260c8c6da83d706dd041611b868d0d1e17a428281570c8619241628007036a0f5c2198db5020a1c540de81f50e6e255455d89cd277a2dec48c8b9283eb2b7457341b586de000c70789a50a51030e2828085058a05c40b980c3261202b40559471046e06d40fa83d70866369c79e89a283eb09e42fc867b0ac906d61518940818702140b88abd046e05ac27881730a02053428286430c92001c17180c308620ab41599419199e4dbc0da81f506ca0f5c6af8d99021609b41f98ada83eb10c41b781f5000506d60ab82c5053a0a8c132825307462d344aa8abb139a4ef47068b6481870b8c042814d0c860b1400381b512820f5c1bc84331dc238cc4dc80b31b4e030a0dac29d0546294c1e68908810b02140da83c107b20caa042c1b507820f64018814d000e0bfc17080df01ae0ca4282848303b2235c03c8c9126fa) (ReplayFast.packedGroup 6 0x6f618f81bd00ae0e3c0de94331d164b4c819440b8bce2ce2203cc0d08122cfa1efc7610ed24d44285874c87a316dc3d043a9880e15ea1d3c5b923bd0d2e6588ff50b523fca18fd10d204a0d2c8a743138caa35dc77542ff800e5374924938910ea169216dc655054e3be45a842d3a2663f241ad902a852f16045c2425b8f8a12920bbc7c502ee08a4545423fa19622ec7fa41e7903a10da07bc02f25f203dc1ec41b392be54fa085c00711ee042c1d041ad939e42da0bbc7c5094a2c0a07bc0f7035a00bca8c81b30c0217ec23e817702e20e8c0038cc903624b9c0f38e5f210a2be20bbc0f702e206cc2ab81ad0912181c1eb83750636058c0bb41e7a2e625aa07bc1b301ce03da0bbc3391ac63c942b140f782ee06b423e8795036619f401783a301ee273c0f38e5f2d52238457c41e78672079a07bc1ad09120e8c07b8b47044f2a240648a9681ef05dc0d6860708fa1e540d98339005e1564275867d0746079c72f96a90e322cb485d90af216203dc7ba88552165079e66193f103cd05de017800702ee13c41b282270c0224c40178696844f5094a9f86910b8e351c47e4177835a181c01781b3091217ec30085e9074627c434b91a31d76254400388fd01ce19f4113840b02ed089e0738339064623840f3cc351682262c4c78c0f044e30ba07bc97701ee2a5c6948cef161e343403f8823144506de4119652836700bc7a4802f25f200bc0d686010bf611f41eb8339058a24f433e800705da0b94ad581b30d7e0e1418f831b0b3a1694b54860b09ce361444f8d53008231847fa41b385da56ac35f8374835b00bc34a4177ab6623fc11f4103a6363fca04acff31176432202dd0cd11763fda01cc69b004900be017847f0072016c0db802f0b86025404780611df20b6a02dc14d007306dc017829702060a4413c8061000e19f446b89a90f2a1b3c8f981770e9e155c28080e7036600e402d4177836e00bc14b80071352235c367967d1a8e0ce403087950cfa0a4413c874f0aae039c16981768207018432a806102060bfc00381b7005e0a5c46b85c308fe0a4403083670da637d49ce89bf07ee2b42081c1e7036e00bc14b88d708fe0254047829100c2001c1d381031bb225b426d8ed108423972081c1e7074e06dc01782972cfa19f423f8095011e01d413c80610746001c0d9803902ae140433f802d07be06b4ac8916b043e48dc1d4818d16de36f448988230de62614b298b148073040c10983130072096a1d3c061036e00bc14b88d70cfa11fc04a808f052209e41d180071922208c1d38dd912da03940568e950e710e9e1d18c7b0f8a10fc16983d114d50b4e1698dbd11763fa47e68a2b1ec10c4e7548e351cf5016e073837f17f60b4c01288bb1cbe3fa47e68f611fd6031402d41e7836e09e4017829706720f3446b847f012a023c030800703ce0c4c278817113fa273c1f94313874e397c62741e7836e09e401782970cfa0ce420f83cd08fe025404780610a020dd44f681e702ee0b4c6de88bb1fd20c4c7b041e781ce079c51043439cb639420b9c3431f3d00be03081b7005e14cc25b8dc307a61b3c2af817308fa0a720b9c061005e14cc2e181b7000e122c2ff939d137e2a8c687817284bf097c9da45e7916e2d4a2afc433071a35b22a9cfff11dd14d6ae48e8a896f14cc36c84b68a6700bc0a6452594963dda271d3b11a1d12de017829e80cf2424033829c8943128467f44a5846228fa250cb031956386c94491ca883f396445d8de487a332445ff8bfd2ba22b3a0ddcfa312723f920b9cfed216a391c6f6402f836e00bc3ca84a0805f06dc30384b70916118c3b3876300c222ac13c862f0746001c0b993c707a60de414e81031ea656a493e80711ffe06ec017815709e211a41e889db1356368c22d88490f76107c0df816902de15544cd809b0ff6349c067441f8c72157a1e8c5e7083d00be3af877f000e23bc2878c9107e6134463d89af0f8a10fc9d3849909c620d44cf802d10e60fdc017851518e6326c30c41bb8a8214044778e7e82e706dc3038061000e0f340dd84f10a0205cc0b5829d121212940f141bb836e0f3419c8607096e122c3b38061115637d433e82790746001c14e890903c649f4038806707a2488431080bb0582129c75f81030a3a06ecb0789c70a52149428784e3005a062402680a101ce087c0df83f30a66044c6b183ad219a3f9c7d2872f014e34c409a8cbc875b22ec7fb83ad1f2114ce29788bb16423fca297cfe7158e3e921f9c3f3218d149600385530a4914a66b08f308a4b039c45c44b7836e128630391f3298911a607380490c25107e6488acf17fa50745ff43f391763fc21f1c7770a710e2e2f8888486bf2fe40648bfe851329dc0648a7a83a7235c3a741b783a606dc14443199fda3a0c4e341d3853e06de1ec81b703a6018430d85c3000e254c32b41d3836e018400381d306be0bfe2e188ab0db9074e0db81d30f2a1b4434c85fb08a1074e0188007036e0bfc2fd868f063211f41c581d28633170c1298319061e28e217fc1b706ce0ce403083e31e7a170c6fa88ab0cae26fc8cb82fe87c7122c0db8061188e179445583d18b8626fc6b341b7836e0f621afc7950d3217ec44383d0836f00c40db800706be17ec346888707ad0d7e0db879507464d5c34c866d06bd06de01881b6875330bc6148a6f1e3a))) (q (ReplayFast.packedGroup 6 0x12c4069855480c7072ca7b9383052600640ef8007009206f46d784b1046a034c0f48edd13ae0dc458f8d0502921ddc30283d300c60e820dec1cb052600640ef827900920374a788149091e0b941f582c529ee4e0c1e983a10ee20f7c0fc81bc8397077c0038019047e077c0f180070032012400b80dd0d220004170829d0a22123c28484f90426128c2f292cb04ee072c3cb8da083c7077c003801903c608fe6d785f701a653dc258855483c7077c00c804901ba144424781e3042506b62ac81ac83c74e0c14e82e50bca0f4c7a985a31be2237a0efc27903c60a4c241847d03bd078e00c823f079a001c0248261046a03a4057850503c5098602494f7025e34846e0423f8032012406a829d02d705ac29982138a0a122a0efc339021a09820dec013002e0434280848308fa0f8c14b89cf0379043e8bf8ff4803304ac0038019052609e400b810d0c0a043c08a91f7054e3be4659938329ee12c40ef848323ce17ac1819545192a104c3b68213084e3cba0efd383002e19541e6837505b636542ab8998822b005c386410f803217fc30280bf000e0a4c11f810f022a1d4ca2d8b1907a61504b3b877f0ec24e0ca7b84b10742120c1788301210a1ed4a24899f057203640ef4301802e10e459a4115821e08fc00c8293002e043424182f10602421408a8c952a8a1db4109841321763cbc5c08fe4822b03fc9da8114860309e400b8b35261a08d4166891485e33fb487490b505aa3a72087c01906720a4c13c84830abe0434087423f803217fc30280bf000e0a4c16280d501ba036c172823f071e1d4ca2d8b1911f20f4c2a096770efe23dc2418e9d03be18fc178830083bf005c0fc8c952a8a599c0ef8b82871f0e3c11fc019052609e411f410f88fa043a11fc339058a0434241855f0a5208fc2b5846700aa31dc7f3438f803253dc17280db05260f4c1c783eb0c7e16741788946871f0f4c24185ff0c0a0a4c13c94f72706036c06e8007002e11f464b956916fa264414b838f139e0bcc423438f85ca001c29f89471452169218fd0c321b243ac7d490e90c1e0e3a14bc31f192a2ca2130d1e7021f14a4ae48535136d019e329861f19650066095806701ba08d400c938329ee3b7458f96690a82005c9c1829d0746154c1e98fff192a09846828e4b06bd019e087806700320a5a1d6c017191a31ec6478ae90622322214bc29d27063ffc1e9925311de15ec1304115815e2aaa087c06700320a74120938307a63ffc1328267115a23d427289790d5a1d4a033c019053a3ffc00c8017021e23bc32a801700021a44b1690fd09fa07e4033410f8032043c08a82cd04c30de413c908f1e5e3e8c85e83bf1fc9045600382e5053a3d4c9c185a31be209940fc88ad11ea49f4276848a80cf0c7c033410f80320f4a033c017021a325423b85e68033005c1e683750032019c11a81b901ba155cb5293b30ea60a9c19b406780ce04aa035c4192a89019e1ba801900d6019c0cd8309079a0ce413c83a3002e0a749c18253052e4f846ca82a71aee54bc93d82db146a2f942d3848b08c615343a7877f07e6045425e91030a3a4664268810f04c214a40868705075a10640e88f20875b0eb4297410f957a128421f8835021e160420c8ab2821f301c0878c3e852f4e0c0cd83390746005c086864d00020b84276847705fe13f4b0f919907b65514b3389f524a22c1414b80c880cf066c1e680670ea509863478c3280cf09846bc84fd0aa22424881806680d700641ba83cd06720fbc03580171aee0a9c6ca93e104f20a7451a827717ca358a035c19b002e0b14000938309da11dc27e961f2332486c03543ef80321d4c1e684fd03c6154427e8ebf00cd06e611a84a480330dd400c81b907dd129696c81ea87df005c32a83cd06720e8c086829d02564e0ca7b8253188e12c4a9b82772c3e164c3da9085166a142c25282351906098627e890883730f341d18017053a135c095938303720b846a888750d2209dc17f8e8e83730a7412281b90672005c172879704c22cb429f83ef00a60c8c9b685a484c3005c08685c70a1500661e683a3002e0a7409593831dba094c13187970032195413086b1094a551475b8b34894b09bc252908502c21a04872863f1b611ac600b8655216a171e8b089f884c312f495886791b16171c6b2401982560a741308edd01fa091413c83a3002e02444568321064a23ec34885c7165a0b94162938306721ac423b80188d6342d485d90b31fca45843078e548d231714000468f802e30bc6188ad518360c44615468193e64f9c43d93bc852f0c4414b43dba1ce3fb479b83db219d19fe27e848a8cf70e1446e40b7870e02dc050467797ea3092324cd310c6634b2261c72b1ea112964f3894d04de209c59d93a91805103600b8c632cd1101e26184a5080e2db42008b78880f103420c8ccc875328241d484070af5190e39789eb21f518f6879872d21e918e6248871f0239188e6258c268c370a9c6bb8d0a8c33083cabf95fe8c2716d4ac58e188bfb504c23a45f980ae0e9a2f5cb351d39179e8a98f59229a0f6c8154581972e106467f455f9bde452a299c24100e200b2285d011226a3d3c1ed9130896f001c4c444a5983a2d0c2018c10816f02dc1f68d071585107e3b0876929164d42205c767271d0e3e2d8863d237246ca166c2cd08150c7e6498d811919) (q (ReplayFast.packedGroup 6 0x599c2fbd5450792255a068c0d10a023d8c0ec83ad875a3242033c01700cd03460688253061e1fe400c8253061e0a845b883d885430e341eb40d181a21d1c3a087f9054219fc3fc80171a7e3c7a150c7f90317062c10ccd3f0031062e3fc829881a303440c587f90541062e0688efb08fa03442ab87f9078241740c540d1802e17dc0cd821901a22dc423e84770a0202d430d838906e908663fc80190412086496f45f78ff215761ec944f00310fc624883f08a47187c4e544098442089456943bf877e304a201c521015e0e1c35e40978c6e1024201809715fd11ee31b84090806148a204cafd012f18dc2048403012d102623d83ff0d020f34204855d1609025e10d809708f60ffc34083a30bee26740038ccb150e27d441b8b050f2a499c4e1409788f60ffc34085f7133a025c69f86d900311a064f492510d0227d431b84030d2211ec1d1868f150e005c582831119b11a3e03f965303a20322340c5f7133a0ffc340819b08f6102464592510d220e8c31b822113ea33ac25a882d08c6587caa2468188122c1492889e91512526c675447b84361a3c23d85f7133a18dc1ff84030db21a02347c3ff0bee267436c868e8d231e243c6840916091a3e2fb899d07fe3bec3a94681a4a20ffc66586810d1e17a41bb815712323362347c5f7133a1d4c2a0925119960f241ff868f150e32ec58287a51072224c91a8cdc8d1f494466583c9002e53844b946818d02086c03087f9054601e44f44681a4a2332c1e4821b00c217a42fb899d07fe066c3258b050c5e332c31b822108fa587c66b865d0d0d18de1ff85f7133a086c31b864b12a118de5bb8b051712494455b831117090ffe629863716d60ffc5aa46378806105463844098bee267410d864b16ee332c204895118f51576650852324a21e245bb82211996102463d85f7133a27d41f085410aba15ba291c21b08f7018492885f7133a086c3258b050f122ddc665840918f6066c57f86370002148c1e68ca113ea1cecaa180972c3e11ec1298a73061e006231bc6370a47165c2914637812e494410d8aff0bee26743258b050f1219143268b771996102463d800705460a64a7b85e904a6253c4748ca08a4717dc4ce821b0c96322c57f8b771996102463d819b24a22c143c4862f13ea148c674961f08c612d467545f78bee55dc5bb45f7883a58da2f5cce5286117962f2874f0cad0f1e0c68b6f078e36122f2c61d1a490a1e3328bb082bf0a1c1aa815e849f16e401a8357050e093a259cdc51c6a3a7ca2384b30d4d171e2d7828b14bd167611f800088471674211841d175d16765958417165d1156737898108a9166600b8483005d15460b484f90aa20f0c16296c68b03343c2bd45518a4e155c20583e08a1313e4b6344c196e6304a1e1c3c300c203742608509125913061e1806101ba3d2a1e1c5032a8106ae486955a8333516c3494169881655042a980070816037c06b855726a206640d581691cce1b641e94337823e5acc0bb416983322a340b442b1950233ba0d5c199000e16fc0b485ff0d6a169420585572676037413c8551037e0b9429f8bc106d22a341b3948f026606ac0f782070ff6343c7f690e9216a3ea41ad85b5014d06662df800702d217fc205855726764d4406b80df01ba02fc2a8829305ca0a940cc86b50b4a2f0429f82b106d20cdc00e81ab04ee07bc3bd82070ff6343c3fd90a315da28ec50183c30f7a2b8219bc02d04ca0cda0ccc16908160b9414985ff0aae4cec9a880d701be03742a888d50b0251e413b8df1003a01a40cc84c106da22722c0c16908160b9400385ff05623bba2a9c2ed0817018418fc0dd080d05a60b480dd00c20c7c283840a8a6b291c903440b8aa2120c0b480dd01be0c7c20585bf01ae001c390964929c618242a9848908fa5aac29a81ef040e12fc9038d0f058a15ee86190e91f5243640208eaa881702fc3e0840a8ae71d84b5b431f82d21d4c0f4855101ba47e4b2491fd28b6120c162872108fa12e4687831e8ad70f64a0f83d682d305a42de82ec82d315442ab8f4b22d645bc0b7816909461fe4680801b0b3218222acc21117cd154e3a2873f09be37422a8c7950c96001c4af85570ea1153621987e704e2000a29ac20f03561662299c5b50c6d00560038015003a37644d0452f87a624fc1ec4529853600c2288d211003111766198c2b15aa11745fd450b8ee21de4a7f8d6d26750b6e01d946f05b513e613c8bba88bb306c0bd878d08b907feae888b0822307fc08881da87e30fc446e44e58b1a16246738dbe89af1e542df873d0c821a345338dd081ef005c07b44a59fc25afc82044a380c20bb2250c17b09421e141168573111e21cca1188cb0bea1b84759882d01ea1c24941807b0b5638d409d9588894301fc1e59322887308ac37083c91b39109e30f966a880f4bec1f9c03102550fbe018812e87bf246c097406380c604721e2c0010ca90efe00b9667078a5512119c43311a5085e119821719dd08ce1198a26871f1b6442c43018ff24bda148c29100610bc608e83890d710b6e01d824c857f0be410e4297806a476a130c5a51d221f9211fc017005d078e4ca837483bf425c795828b1fc1072e56c8ba0837b020c9278dc48293502c20388bc803300640954115857e0aec3148ef280c718a415f40198032001c0ef81cb270653dc03181151b5e) (ReplayFast.packedGroup 6 0x33c3dc87f11cb20a0c37340899ca210c404b80890ab1082637f82a50412084412b8343017e07ac17186088dff0a9472c80a305060d0c6f28d91105e02743f887b9268606fc35b4609968218246dd46e7905e37922d6c5ad1019065e12088fd0cde28140cb4359831e0d6225dc99b09751b2e7c1811721d11afe09c9098885b10b473646bd8886015c37f46bb9c22491235cc79f2c610f4602083d0850b0a14b414225844a35ea0c9c72d0b62064a35bc431012e39421e8c3d10d9118260e68e50837b015c0de40018c1200046bb46b18066445a356c5a511f217c43a846a791662b92154c3850551190e59a80171e29002e01f89d9288a002c3f8446981c656ac073432f841a081410a814b070e492419743ef814637ca121c3ef252d03463a480d08357090c0d54453814611a200fc01f0c85096e051845282ef096c0bb469180d22cc226dc4db0117005c045468f84822872345c2310dcd1a1613c875a8d03006c51a466b8b521b2a333d29f1379190e008885a83e3001c0f8463d8b361eda2f2c0071209137653484dc8bbb090c6ba40938b86024a1acc3592929163e34588808a9b005c176808b05c50fcea9f80070f2a1d2c3678968879f18144ba432580320f3a157c32506dd06be8578fe51e5e558485c408b8a9a101c05a808a827b3cf410d408b835e04f42a686210486195417082ad055e52bc1f991f501160b140008665051e0bcc66783768847108c5ea8bb9082a2cda0d7c7f91b4a04aa09ec621046a102c09e8da5035e4cc475a8501248d04f609e854d0b1e177411a885d136a53fcb3b45dd846a48e22c7c557027b163c32a80fd086a08d412182e12ab20abc01888f3027a4fa22c7c621035e36942c7454d8b86153477c45c781fa29c22a6c621009e5612288cbc92d8d11ee2cc8a62809f1914030847b0a22013c36c86cf000e261c1ec451188f6144403087f9025615341ec451180c21fe428880b5000e277414e451180c2192c00087f90a0614422b2c40700c111ee030847b0aca1fe4a86829900c22774027456580c21fe4151847b80c2102c3fc8597213611ec2b285dd2491159603087f92705153603086d90169131e07e88fa88cf171471d433784624c6419b433d806a093423387e9098e0cf2294d1fb12d511763fc806088070ce41ec42978516015c01a8297049a477cae085c704521fa43c48d6f2c090f762d78683232a201a191c253061e51c4034806d18b90c4e1ee86d90f2a005c0038647080600bc303869911ae259cb3e94ff09d6155c499959306460c4a1eec7950c8e005c0038607080600bc4b386cf0d3219ac320864b07ba19942a085271cfd100e28184fd03a71e5430381d288032d049048c2e87bb001c77785e48763120c001400f90961e6c02b84a9001e11aa1d2c0e703ca028c0f0804901ca140476d81710a0e055c1d89541074a100c1fa840f210a11721d8c9c903ca028c0f08469042a159402481710a0e14140a6802f042a3b6c4e492b30762122430392eb00050ec610a814d1db64acc01788d709f23b441d8852907220d0463d8bfb18e210046b143b1ab5229d21d2d5410a4e561c0158c3487372974321863c85cf07a43a9427ba4ca59241cd40a38a0202fc28280a31cb209ec1418de500863a047248e73290a1fbc45982e70e5e3942141c2790062206a13dc27b0d020ec4141830f086639340188de51cf235ac57983a50ba2199a1d8c36b175109ee340843322e21dbc2188767086a122424187e70a9a09ecb2483151c9a38bc7248e5107ba0ec2340c7e717960c3a326cff11efe0b5c8794637993a005c53d45a183a21d521f7c0fd07dd103e210840f190a30042008c78881f1c846e4840f083631ba1a9c04b258d09de25c82fd097509261248f0d200e400cb2f8fce84934474a198f4708ce416a109c7f9016a04aa0b5c0190545041688891350dee44da05ac16b01a2013c3fc80171a7e006410980b50c9a53fc00383d708ee14141ec8f250132347c082897884271fe40b58d3f29ee4e0c02780171aee12c412484750ff234fc00c8017021a084c1eb83d91e4a3cf419c8c1307b509263fc94f7270634fc00b82a702d6006406894ff000e013c0338b1f2c12171411a80e907ae0f640248f25283e0ce479e80951916358a0b5c0d129fe013c3fc801702d634fc9c194f7054613e46bb84b104922c7cb04823501d201241bb81d9176e2b145da8baf19220c445d94249809e03443fc8017021a2eac6098475257a0d4c10985e706ee59a4a4b416b809e13e43fc82a301a20b8406d80d50c9a19140038017270653dc924824912f205ac3408c1306a62ec20b5c00706ee05ac6c18d7e849353fc00b950128e607e410dcc131cc5013e068821b080e035406d868505c253fc96580070c8a0b143fc9383249218dc13c85ff130e0a642d0827713aa013c57a87f9021a3f8c1248f2c8c6f1fe4a7b85bd002e11f431b8b4f2c3e3a22342c44b000e1fe400b800108f234fca7b80190d0a25e42ed83d707b255a44fd468181fe2a8231bc5bd002e48746cb4313812e2bd484d421b81a20c4c3b0875f0ece005c15391f70b7a3be431b84070ff200644908d7709062e9c9c194f70a7a492425894f704f2001c14c8277073a51542878147294e0dc419c821b1ac50c4e2de801701a224842cf83128c6f005c531461b802e))))) (q (q (q (ReplayFast.packedGroup 6 0x31c0f4816706ca0bdc225899b0215031e04c8207041e031a099c099040e083c02480c78aae07ba04cc099018e01241bb40c7800e04cc04c8963018e155c0b896aa818f02840f283768133001c04c840b01ae037c3a988f70be1026602a80c706ea02641c385f10ea60154003814d0f2a26a44af874e826701540c385f10ea6102c4e440a997f62b546178c1b0776158202ac40700aa02d4aa040558a061c1c06c840d0826001c48d80d300aa436424f8aeb0f0d015620680dd0e0e0364003891b041e051c9aa80fb024615541b4907d047a3cdc86180fd042a06fc30b80a900aa054c84a8fed1f520aac85a40559f5200dc221813321c605547f685bb1c6e057c3aa883f21460ce43cc8dfd00aa41321b4c36913a20c0c6074555a18604cc06981bf0b6e15547d445b7a1d616dc3aa83611fd9051e38380fd041e036406e8007123651249e981470aae59a2383c2350ff204ba209c2350601103611a8301046a101c06c80dd002e1c1c3fc8643025e4e0c00c80071236104c64a81670819104e06e80170c86599c3fc823508260eec84d8fe5048e304c10c874926a51c1e180954489bf3c645b7818d079256dc52041c9839233ba138c38504e1133e2df84cf0b490f1600b83c480cb0b540324451924238242fd879508a21a3426f470599de33a454483ef1e3a33ca381cb3d191d1b9e01882350dcd11e64e98af121563cb47f18b7f0b6a11e48ef8057213d1bfe00386931a1e24d44cd87fb11c6330a15cc2b903d902e623e848304fe02e22eec5dd07ad1b9e09580170caa1b7600c812e8da31b5c36888fa8d6f16d496e824c889b098c22646ad870600d46f44325853a311c151408981120c92197c089065d18e604486ac8c6b0224a40416b811205aa26bc08909ad0986044826085e3022417840b7811202da1f8c08907e118c60448638871702241c542ef81120bba085c0890215188e0448f1e8c2702243b946098112264a2f8c08918b9174e0448ac2829702240a545ad8112285a2c9c0891ca5156e0448dea8ab302246d345218112299a258c0890961144e04485f08a1302242ad44f78112148226fc0890a25133e04484de895f022458f44ad811212ba248c089092110ee044843a82ff02240bf411d81120472050c0890141128e3fc926285f31324a7c426b811236a2066c4f90946000c00b89c9019a22ac6fa827504e619bc6bc80e5009213e484d85091dae393c1358376819b1e5432386412136142472780af10ba369417c95d30e260332251c4a301161442251cd33213629947278ef90b860532236c1bb1ac50a5e7c88fa71f5a3c141418296889b57bc538416182c22d0421acc090c450efe00b83be886744848aa89ad0dee454a218cff305aa43da09fc769027d0fbe57f807f17990f76310808b00c2195a1d7c3ef00610eae8e5940908990e0603092f886a31b4436b85a486870184172433b93e633ba187c795269d0c360bd879329b50bf63a18f3f1e5e141c1868f3123760bf4782804108b621243f98f2f00ca3c2a186c7451e763cbc2838f0503a21d0c79f84f71e723c2c09d85b505aa00fc1ad8ec885fb0b54785405d80c2017216cc27900623cf215ecf77039a42ba15dc6951a1d0ae60448a20853309e40184175828e01241b2817484ef4f644cf827684ff19b49ec8de084bb34f45ee423b87ba4d1470c418384fe174c02f8043047616cc2218e370e0616b4a1988bb107e18c4165879b0fea2264452846d25a209749a483ab061a060c409838084670d3c19d83511f25084687385cf219d006604482c501f6048c07f80fd01f2005c8428bdb057608442f4964904f20af411982990746006416c836707a60ae406c8abd08fa0b6e1bc86c3002e043416d95451b66255a16cc2c5210a03f407c82d905750b6e79b9069219e413401a872885b3083c4a442bda10a08447fa8233002e0b145ed964902463c2c7e68055021a09e463b84831fcd08ce04480fd041e421416280f92d12084415d820718922894149831b0a4e0ed2108c2c5210a2f6c2c980fd01f6048c07c8207041e08cc1088fed1fea3fcc3419689057a090cada8a24857b048c00b8a3684230a0c09182111e7e0b5479742838b6a16bc87b4211858a42145ed8593024603f407c8207041e0a0c15e821100aa414c1218a2505465a241e68ffe8423421414182bd21d200d407c80fd024603ec1628233021a020c10887aa857b048c16a90b505aa00d41628bdb0b2603f407c8207041e043434184cf095a5a248589045048628b41514283a1ee0b5485c423384f23b1479e42118f3600d4162908517b6166c2c5860b01fa267c086828b010647743d787b3115e212445482110466437c74c825788ee4352119c28b006a0b145ed859b0b16182c07e80fb024603e40868683099e15d431a808906720b1439086c70dba05ac762905484230ce471b90cb0d0618d42ba87210d8e1b74866406381120bf403142098daa0fca0fad3811599002e1b0800a81470ebc0fa8b16811308240518e4d01120c3c12984330fba0f5a051c0a31cf208262418088819f153425140a3861e17a41d18253053608ca044c2091cb210c421a8e511c5e3ba473080892662517415e8e7d1b22182c2d982d908620a0c6f282db0c2610746254089886a10c47748e611cb20b1404480a31b2200f404f86b7037e) (ReplayFast.packedGroup 6 0x144c4904175a3224baa0b2c2e50c620dd20a7c313115504be0dd8830824b208c37e41238072039a087c0351e0d041e2f892be81f7024c27340df81be013207cc03f13b21fc43e587e910d20d8443696310a8e46ba050ca55010b021454b4083a6c624f2031c2a50c5e0b2c168401986ce00642df806280330d9c00c86b5048a1c3c1ec83cf06ce018e3fc80b680331fe41b380a107b209e47ff83d300c6006410f8039074604ac05b81750bd2140c23e87632c3e04340a382fd2b92020c16d87b31fce3fd44249232816f3ffc7d940a180c613fc3a840638032080c1b386b5048a1d0c39e808b06660fec1c282f11252101c0928fb28033005c1b386b5048a079c00c87430e7a022c0d98609065e0e241c28775071604742ea80630142101c0918fb280c70e140458017048a083c0a785d3016e4b64aaa88ad0ca5006635a8367003230b42e983870e2602841f68063016f250c0184063825e006600c85030d6a0d9c0f3824501f603e403180b7024622b417283d307b20e24193816504f206ac9a0860b023a1c8408382fc816f1534031c20f0032018c924836700722d0420483a306121b0c087406381fe03e410a80190a061ad41b381e70072267c28483d307b20e24193827900c61d1496d80b729e2190c20082d3165102de1b383d3064e09141ec88f3025500661629085016e006447040b786ce02dc61641e78b8e03f433d41b3848a230c07f83f0821f025c087416580460c9c1614155a3fa07e20a9cf090491043e5a08ad517f6306c0ad81e706c5041e0838fe7219600d435b4107806e50cc087405380a609ca066d4331fe9015600388fc807300e402a826307b2033408383c1076a3f8c84d85071f420d6c5fd40cd80721d240aa8055006200e41318107000e05940a983c10a0603320b2c05504c60f620a9c73d0e86135c311410b83661f32049cf911f5e0b547d140558072141c13180930216041c02a81530ffa0c4c4888c4c82a7098c0b2815326aa024c01c810b020e015418985c30e863134099863d0ca5098e36c803884c3114c49741658072042c3a481558a0e07ca049c0390216170c3a48055000e05540f9916f004a18840b286b522e226fc0498d5f0a1a177c017839e82cb042c01c873d0e86041c00393d30d36059448f811c82cb18842e187710d5e11344df4155820e01540aa8165139237640c4845282cb00e40aa810b00aa041c0a98049258e170c2298165062616b20b2c215000e1dc46af864102c905560a980390216170c3a4810700aa24bc0aa94df084e05967b4830282ab0c4c08541538072042c2e1873d0e86041c0038da510ba18849e986b5137e098413182b3093a0a6a085c15319de054c08580390db201540bb86c302aa33cc2938ef719d5055602a8a8082a705540a9810b00721b6402a8165147609949b194f884cb202426483c9077a2bba0b2c10700721b640aa81530216155c02a856102ca343a12fd60f08590956b0788b48447583c1114135ac1e04d211ed60f0fbd0806b0787e083c7583c10041bbac1e1e9a0ccd60f114105ceb07889a82cb238484283b5015e0e941e9892f04be2aaa0aac0390db2042c02a817715da199c41a88cb0d8634a495293ed1a2d054e08580390db201540bb81070d861ff40a986671072224c49a932d0cee136421c8c3e82a71ff40bb86c3184229b46118c2509923bdc60f410b82160c3a0a3c1471c263f9a0a3c043007e3e92099c1bb14fa05cc7c841078072102c2a8810705da0b9406f88e31d7e1acc90081330dae0dac1b3892f1be20fac36885dc826718fc00383d907a6097c7748df114a215a2083c1330aa200e40838c43081605a400382ed2b560a740f481e503c24d4c21d4133820e102c7dc82ec820f00e436c8551020e154c06b80df0072001c1ec83d31ffe09944b1802d09de23d2083c40b02d2041c349810b8aae4cea083c72100aa0b141e181690816154c16c8581276a0b9406b80df0aa2001c2bd8d33053a041c5fb896308fe12e474285a3064218b2054c8e117f500e601c855700aa05343a9408d91de3fb484a8fa9196234d201cc08d062600e2046c7950072001c0cc81650e9900e60548505021600e402a802e807304cc01c808d0cca2fea099c0a9011a01541d2813300720f0471f413380720f62085c03907b202a41738039011a23843a98541077219941af40c791de0e140ec40a98152023401c845517f502a601c83c1018e150422594ff125e02a4018808d0072550439081bf07b23f8c8568fa121361aac72790a510ba36942768493060a487406640c78072155c1ec90a6815300e422a84e0813324d4054408d80720f642a8403982e20ddc063840b08f60264063840b00620d941d1808d021604cc3ca93570d3200e43368642821727dc08541338132031c02a808d08160d949e9893509c600e2085cfed1e6e439c1458a64818f0264018816d02ce0e8c04680550ea60bb4470945b018e1bfc26c8a651e4e01fc79b40c7811a2384176803100aa32fc49a8e171e6d02667a5808d80aa0234025804906ee00bcaa0408d8aae05c41ba80c7013201543a9810b011a136c15384e88217192c3ca8dd903c5031e04c805506ee07a40b382e706de49ec3a787950299026600380990266031c1bb80ab03d230ec225806904a9031e09980990156081c1078055000e)) (q (ReplayFast.packedGroup 6 0xa8c02f94270672005c003803906da0e4c18d8063008a51243bd86950b86195c24d807709be0c0a03bc5031e2a24f2031c05f07461c042cb829b1562099c0038063273a1a52031c7010746165c02f836d0636509c03193310d29018e02f83a306da0c743808597054602f45fb405f8b2e1c0401c8695029e4f1a028c23526a6001c1b881f302de07c200ac27900c61e2c370822d02f6005c33e807713ca2a244f080151a92473497491a726c233a423185cf0f9e16ac3f685f32426207c437805f18b2228ca06858f0d46236c3318898802b005c03180771512181c3c586e1045a014410f8075002a12d46b4887d105a118c0ab85411afa122c91b8249041e081c10a84610571005600b806300ee2a2413c878b045a01440bd80152846146c438887910de1b0c2d5880b10561f5c44581950ade48f40ab85410226045c13181d319ea2efc395872f0e4631ec16f80a7026a04dc09c8ca507d20f3412c8cca802b01d400b80771512181c116821f02f6001c231807b119e224c3ea856f247a06542a08d7d02ae0924245923708c2081c00a899a80f7173c00b8077151209e43c586e1043e19f462b85ab0be6228c3cd8e9f01e2131419b80f5094202fc0ab8f4b19e901de13c878b0dc208b40bd80170cfa07fc0648d9d1af607d42a086c3106a074c3e8887311962a7409292e928461b14358406382f6005c33e8d291416281c54b86e10452018c13c8cef1e3210a43c68d9d1af607d441a88390fa221cc46592e9281a508c37e807b00ee04ec2e785ab0be6228c3cd88690f323a7cb1880f3034e078a031c017152e08a45ee825d07964ba43e888351af633ba028c017037e088402880850142018c54b8d0d01e201f45ee825d07964ba43e986590236239c05f8c2f00c21a540188b4715e2120c062c4ff01ed01f60df805100c6343400b8a97044201f406287bf0fa23c6497440c5802e2a5c07888e7049230ba031c1bf010a014405080c5044215bc44b883b1162018a062c1bf00a20284110856f112e20ec45880ed01de01f406240ef802e1c12076c78b1a92031668681ff19d101f610f8051010a0284110807d111620c42b78cef1e3235ea03ec0f100f605ec050822110de5034a118465049203b40dd81a1034a067c0778cef1afa306c3c580c500f903be224807700f61b840bd81ff0f1a0f246ce8a070d7207d2076c60704f219f47388e7709fa28c472b40a18442005c6888a9b1a520634078856d11221964090936900fe03145f0824918650216028817b002e02140508a9b1a522f84ad187048143150410f8221002e1b840768a61152e02841e58545152a04440e880ef07ca1c12088c7110f2a1e2c370817b27b652d2077c017152e151454a87110f2a1e2c53083cb0442056c0e781d114f21b641c78cd30c5e1c1457c868905164b22076c0ed00fe0912076c0ed17ae3c745ee40ed843e088400b83cb25d21f4441a82250e0902160288541043e05ec00b80ed010a2a5c68680f101de34ac3c082211e3233bc0fa843f08520714097408581da150400b80ef043e15243c58541044205ec04289cf1a26542426280f1111622442fa865909a2047ca0c81c719c610ac0dd40ef8c0e0c4c34987e307e503b63038541277a25ec18987110412474a028c66d00a203b407793bd0c0e0c4c34940ef80a205ec00b8a9b17c233ccad18d2881db03b402884a7043e088400b867d01de092450a8a11153630cc67980c5083210dc41c88930fb61f0c90181db03ba04440d0819f02b2239c03b879924ea586a077c0ed00a219b40bd8017043e2a6c5f0819d18ce10bc077819119e64bf44758d3108322704619419180fe088441a88390fa21f0c0f181c1032106765f08017153601fc25e8109002e00c48cf92b11e763cb475f85310ab103b6028821f0a4e03b408489011006165a076c901044205ec00b8cf31536319c2cb842901de092461980c5083203b40ce81a50346348c670831b283e1c741fe8ab51a6209dc2688db708c620d4439851680a3087c110817b00a20e8c1e480630b2e24042938249183608049cd879518b23c644f9856f03aa223c13b887317e508063368051261e165a0eac21f03aa03bc21780c5044603b467a8bd1012d07560d281a319da332c18d8dca81db4ddc1004063802e2a22028c01700c6087c54b86e1094e08840bd867d03aa2a24113819525d210a494f8561038a074441a8839099a078c344887310c20144a3f942280c7087c110823d018a03b403a807f048a018c231942310f221bc41d888b11920894677856f0e12150419d86c303a5018e3038017058a039c91b96a904ee122c10780b30cfe13b40e984672a7e14ec4e78f8f00c63dba0eac21f04421f3c3e8886f106a223ca069423044a13442318cef246e0dec2b7820f19ea15048cc81d481db08848e692e908c61f4c91b865901da239a132c599017108f611e807f04c709141248c2f03fe306a124c017070109165ee81ff179908f6110817b239a4ba423187d30fa248dc3f68659106a223c0768225023633bc62c856f085e071c11e421f970a2e345bb8b89043e2e2c1888ab6843f2ddc5c68b851712005c52a81ff156d017ea0886e90ba246ac02f918f08d5002e2d5828b0015079e873828d1e6d06ce94d85bf0f2a135c560415fa1463cdc7d490c302be438a0d5c7630ee2) (q (ReplayFast.packedGroup 6 0xbcc56f402b8bb601b4015860704ea0e441bc800f011a18ec12985e91fc64234241909d005a13bc71b84ab214900b68468fe31f420dcc8568119192100ae015802d0b5a0a9c1cb880e805b01b4094802c813709e471c402d8c76003c1b9802b0b7a122423e808d0c76085412094f7054e373452b90a280571224016802b08fa09dca7b808d0c76120c4128394805b18ec1da402b8c76120c016827900565b1a016c5db001e0234036863b04ea48141c8837300562fea007c06d01424bac31d802d08fa085410292b304b6120c251808d001e29642ed806d25d618ec10a92b304ea0e5c046824119be242c0bf400f813602ec8508f2d1fc6427484f80350b76116c45d883f001e375a016c02d009218ec241808d015a16f466f40ad814218ec03685db04ea0e44120827a805b18ec03681430142120c2ed82750722128c120802d08fa09ec04d85a709e23cb47f1908d213e427485280350472050435e40a1811a18ec7f18279090638c2046c06d040a0854046814b07220622046c08d052a181c13c83390c760854102820d015a049c050848301ae11e45788dc30eca38fc1fc803914da282472040d784f2018423c40ad8c760d0431d80ad02863b02056c33900da18ec12080ad08e653c476040ad811a09e4036863b042a081476083390a1a53c412d8bc92a1e390401c8420811b176c046806d04ea0e4431d8ec0814318ec1a0408d8bb601b413a83910c76141c8b1407d95fe2c4452093071611017602187a8807f010401f88be80a70184233401b80fa13f427684770906118422f801b246e5aa4336820f00a617ac34a4053a6de005c00389fd233214a4a9f80611be9006e23b84ed09fa01f4241805d00fa120c34a84770042140c276850509fa01f424284830036117c00b808d00a6074c3ca8d85000e259c16c967d11ae13e413886c080a750c433e805303e6273a046d431000e19f49ab92b30142273c029c71721a6420402c90dc8037117c00b808d0d2a0f7403081d30f2a36149ab82f52662006c389805305b102ae0ff8d08811b5aa43f6812080fb13f4276850308ee01ec0038d0f08c2117c9ec807d017a046c75f84b909762a8c1968c4080fb023423b807b0042343c03e82e8811b11dc03d8d0f00fa008413b8cc3126901f60308523206212e203dc021090a04aa02ec69511ae14dc29d820f246e33da010c4850041008e87190eb1fda03e47d4402189fa008c24182a30906008434a84ed00e6017446b807c8043008c24182a300e602341a982c52c3200e423b83170046140c24180791a6610cc01084ed0a0a14ec3b5862700f5023604680ab09da01f6011848300f214dc23b8073026e008c28184830a0a0564010803900f902ae011919a811b008c24182a300e611dc3b584b91a1e008c241808d03ce428a046c50500e611dc3b584b91a1e140c011848309da056403e8039171e008203ec0070096039ca3880611da61d4c010407b8a6a5862039c0730a0601ec27e875280f7008c24180790a0605ac0398017021a11dc03e81cb069642ac03d8ff521ee435479f8035037901f6011848300f2140c0b580dd134501ce00b80230a06120c23b85c501e213f407980b50c9e5914b16887509da2a8c16285872c2e01f403c8c130865008e27e8073004611dc9c184ed0a7614e43b580b12c3e1dda039c02308ee120c281821900e613f43718339011a02ac01089cf196a037437386428157005c08685e7112a304a046c0b50ea501f601089cf05b208d412140738046140c2ae402389fa01cc003848300960a7401180e301ca00e4030850500fa0a0449782490f2e02340d8812e811b0b942818ebf02a23b7c0b285930bc61bc203ec50509da012c01180e500c2038c2418073053a13f4003850308ee0b94497808d040614bc03e408dad5624bc0df829d04f2001c0f7848d12c602f499282bb011901f61e9817b0059008e057834309fa02c405684ed0a72141406b80ab015e008c2418073053a09e4281847701ce06fc01c845501de26bc1ba815100fa05741a588ab1bea1a020aec45503223fdc7858fe502ba3e420c8d4bf1f523e8c7ce82c71e2901f687790e321b6434479c807d20fd03be7d590f521e23fc487685ab1591035e2418073015a03bc058829d09fa140c1e68f53070a08dc282803901ae13b44a488ef0a72103c4d790b682f70e1447a40ef89ee56a4553407381de05ec0258503090611dc28284fd08be24bc00383d7170e0f6416c80732cc60dd46e6831d1b0a00b42398ba1015e0c0a0bdc0ef0a0a13f4b5541599f9244848a88f5922a6121c8aa41379b0a5aa469941359a5e1324695412f88ee13b422f91731b9a0f8a090c11b1d7d047e43b81988237506477486190a71044e01c829e82232574b6340f5812e42da079c017016a3542078c017016a1952077c04b01ce038c03095aa81db0b9407340bda7b21762053c7f5102e14ac9e240a1841e3c8a04ec09d0b760b241834085851608ea03ece99095210f4427407786ba0d1a031c6a5069a488a02fc0450492165a022c0451836017c022964080bf30cc022c0450e02165c57a80390746017c03b806280f743ec37b90f680ef509c00b829b06ee0dbc1c886952662114c01240638746103c85e90b90dee1994648405f95ea1c0446b94ed0a4d011657a805f02e2165c38083a30536) (ReplayFast.packedGroup 6 0xbe4094c027162a150457f84172b662ba2093c027162a0014588863315aa18bc03682ea824b001403eca4116222bfc17c8b0e80db2bfc0028b11004e2c543c180bf024a18cc56a80dd148239d403e81271c3a01b2093c0bf024a009c58a8005162218cc56a80dd00fa2904587873110be01b203eca41161e009c58a800516222c2403e93690e624622092c0bf042e2bfc58780051622049458496670cba38848ab80871481049605f821715fe2c3c0138b15000a2c449588ae306fa290406e8ad508360b743548afd1066230469d93f11619048658780050602521a08fc6dd0255021e0138b15082e106c202841d15d22b5457e821f02e22932036d2b115c5009e0368ad5000a2c4457f8b0f004e290401c821f08320be2013cb130072087c587806d15aa2bfc0028b111baa20e44498419004e2f4ca7c8b0d0a82521c08f8ae916161c440368ad515fe00145888039043e375441a88730ff22c4c04386e10c0617a400d848b08c61454268853b1d2e143a08fc71100da2b5457f8005162200e410f8dd5106a21cc5898087124a066c9d2822f2c3e12645858463199e1454268801b0a1d021e36c8ae9161e2bfc3618b1316ea2c2a036c0870d860014588806d15962c4c57f82170881021e027806d0b2e2bfc3a9854101922c3a036c087000a2c3c520811f0aa20b1457f8b111246249c02782f9012e572c0368ae2810f2494043852715ea153406a80db0ef61d843b4804f2965021e086811f0aa2087c13c8aff009e1fe48558f2d010e1eb43f5812115d2105484d412184f20b1419c83b31fc5047e1d18aff000a2c3c94f88351196047c73a87f91626086436187091615047e5878aff07461582002c005023e149c2cb8121062632ea090c0050b2e2c3c57f8b1504922b5420d8bd300be4f9a002caff161e1e4c08f801714824a7c41c88932a122c243369681161e2bfc94f8793106a232c00286c316264fb45854005961e2bfc0648541253e20e4449801714821e4ca8493e7162a03c4a3e8835119621cc418842916262c2c38486e12b4e1c8c092817315d2172c0b886e10a1e03dc2688fa10a2a146400281811d461f1a08fcaff161e1e4c3038acb002e2904589965b1072224c08f95091611047e57f86071596005c5208b0f1626596c41a88cb0b2e17a449285fb0c020994090956b0192047c3618541141904865898795023f04943708b0a823b33cc57f8ce9102a316208dce7527a20f245408f1881f3230cb0f40bb91fe02ea079c6c3042e55146ce895680e701cc09540f18036002a022c039008a1952077c489076103961aa834f1f45038e7fb90fb219a3e143be857881bf012406740d78bf61b92061cdb3031902b621890b881073e2c808913517364222011cfa31f6e0d5419f8ffa8017002c05690ea8017038c041827901863ea47f689d90fd61e743f4879b0b720d8406f8f370066008c2688e6501ca433c24190e701ae002c9d194471d3e38d4350869f0dea503432e811e81cb11dc071c0c31f523fb41b0808304f21cd206bc0df1e6e439c7f683830fd61e743f887b10fd21e6c2d78035047232d401184d11cca433c10883db088a371474f8e35113212cc37986f50cc2183c30a82548107020c7d480c389e2008a041c0df1e6e020c0c790a301863fb424190c30ace22ec07580e31fda070c6a940c382ae008c06f84ef09da0c62041c0830f923fb40ab80ad1d06001401184eb01ae4392056c4ef0045020e011808309de43aa041cfed108a1fbc06f8f370066276465a84830d92430a011c0df004643ac2838503218613fc8718fed0b76020c65a80c28107008c87585070a06037c7f6815f01063ea2011c0df00463fb405685051f5227642418cb4815b3fb401190e30d461b0c06f80e51f523a0c05689c681cb037c36180e5128a271a072c50121ca1b0c4a280df1e6e3fb412790a3218600d440c89b304f203ac87480e3847e4872011c7ef11661fc440286c321c63fb401180e3015a3ea428090e52c4242d2071c5b901be3cdc01a87ef11661fc43e587e910d2438c35186c30a0a13f47d48e831c164392011c0df1e6e439c65a8d8f2186141427e802281873fb47d480c321ca035ca5f40238046439206fc7f909121214861803104f2037c01781c31eb5037e85181451fda22ec1a790b481af074485a40bb83e6087a041c489015a16fc8618fed0ace22ec13c80eb24ca166404140ada1d63fb41b080ad0b7a020e04190b4815b43ac24490c3015a3fb41b088bb04f203ac07b9264815b430c871813b1e6e0d64851409b8b3e1644329408d81360232050c6a307a1026e00b87490e82334c01c80e721363dcc10f81cd0a023e82046c74901a20532036c68b1c0501361ad8d52805b05cc753402b83b238e2007c09b001e01b431d85db014209d41c88373042a01b401584890bb609d40c292eb0136003c046863b015a3b849598483055a0b1406f804d05c232fc01640ad8056026c162800f0c76373c5a4409b890618ec046806d015a026caf640ad815a16fc1c8808d0c76026c0cb9264815b02b43af8391030a00ac007808d00da18ec1068241017611cc1b683f9013616fc01582c5011a18ec9328795005902ee244802b001e01b431d8215040a176c0268127123a035c13940ad811a18ec04d82410bb60e5c08e84cf0c5201b410a8174805b)))) (q (q (ReplayFast.packedGroup 6 0x441c8658f31113e411c2bb83b31daa2f843c087270fd2183412f80a680df354c7fa8c610c1e18447f583eb1fb1013603381290bc2013c02685e108da001c303806f06522b74211853f0da6035a037d6ab0bc2181c1eb89f10741019e003804f00ce042a026c4a50ac6227c39b804d241e04e42d08d530b663fd2033c7950072005c003804f0d86150403385070016468c0d986b502660dfc64883a311e236cc1448c7f098a31f2033c04f12a10036027800d0f2a01f434b400d809e003403385070251019e17680a8801b013c1b588e10672002c147844700ce354c7fa8f911ec216cc006406791c23f9c7d28f77057a432c79891c328a23892027c0f1005f0004017400da51e21243dd81cd2c7600343aa40479afe0cc2000c04700ce005c03d80010ff213fc0ac804f000e0b1424585c3011613bc3098eb10f2e3544ac2946305460ce4659861d2c2e19cc4e784c10289011e033801700f600043fc848b0b86013c04586551aee0a9c04d85ad084e194ca6f8743007232cc037927d008e0e6423a86d9003a4f8419a92d92491019e3fc9383009e019c3fc801700e6000410982a30b8a21d404584b70122037427c8add010502462b280668107240c5f0801b020901ce00087f9009e0a8c0398017091649f4784821a80e7005c1098d512c8a019c02780010ff20a8c0398091010602d400087f9058a013c08688d302a502d600b85c52c5a32ca048c0010ff2005c5be962d0915020e027806704261fe400082a3002e5914238804f000201cc3fc80ff0c5e49042b294f705b2036c06a88ad0732275c19387a303b23802039c0010ff2022c00b82cf2c5a35742454067802e084c32a404f809e084c0be87f900e61672027c0010ff2013c00380670c2602ca033c503009e005c21387490a1607e42d686df0b86194c03382790116006439e83f700721d0c1d180010ff20434245804724fa01bc1e685fd07524f84079808280cf019c00b82a10b59019e00385c300021fe400b82a7084e32cc09e404f802e195400b80c08003013c2de87f9002e019c10c84830001019e241804f078a1b640038017009e02d4758809100320f4c045926f052600e42de87f929ee04ac0a0859b0c8a187c03383a927c217f472e40b5809e1fe410c809187b2013e2038091016a02443a1873d095a034401c8017009e47dc00380f50b7a1fe404586cf0c7232cc36f80cf09ea0ea2035c64300d62e0a067c52701e64442048c17d009f03d42de87f90116005c08682c5009e05740aa87610bae495c2ad82790122062c06793830c9e518c06e933f03f225bc179927d192a44c489b8f4f0bf240420aec04f0b7a005c87e4155809e005c0aa87970a25056606e892c82ab013c00b885081eb055410980f482ab1b6407ac0170caa16f43fc808b002e3bec20380dd2706193ca3182ff0c3a14f44e780f482a3112c0688572829705540954145a056354c8a041438042122a0a0c2930c0a37fa09fd6490bd902264dd8ebe80a3141c28280f703ca07a49a9800700a20e94239817107a60f64528812e80a305c4283800703d2078406e805101a60ebc2588187011104be687800a825b4fb4935856e825304cc2f084548247005c0914043806e010c7854127941e160c4d9404d9e163cc4797804d1e0901de03b916680fb001c03e411d8c0e09fa08cc75f027d044e01b8284802b162400a410f8086043a070c68d0355028e3038264803f007400f408f8d1e4932031c11900c5017e171826c808f166c17740158b2a2a82009c5070026117400a847f04ee141404740138026141c0a64013808e004c0518505006209e41a1851100be0e94012405f8c0e235cb3e833904f22d046639531062610d46b140478146141401882790226017c288401380c200c423f80130072028c282815704f201d41d28045053e428c002811104ee04a2009c0470146141401882790a0e004c247806101c20d0410f81270a49028e282802e802b00c4242802f002a0bec546401588fe09dc242802f054a00c454680151dbd023e152814d002a04743af8031011e00bc5468691025a08743bf807527360adc4ea812f03ee28f46a480a2825f38fc6b8412d8c42011c17a82c113ae179208ed38b029900560ab803100ea0c4c00281291bda005454d8d291a2234c44958cf2802b001441180151e320f2408e4015802a391468b4129831a2dbc26f81b6824f104453c41258c9230ca090c3a30782234c043d53317a21bbc376899680fb516c3678a8480db223c44687d10fb206540fe81d6804f009c58a8b0f15fe01b410f93e709a901b6587800500da0484a43406d804e2c5457f807d08362b54036840515fa0ab45718087042e2c3c0028b111246249c2b8868b063e2902090c027162a2bfc03e841b15aa001473a823501fe48fa043c027162a001458880870c662b543988b0f0afe06c42a096250249021e0368aff161e009c58a80051622021c520807d083610140948ad515fa02fc156837d15c501f6002807d010f08d40908aff161e021ca7c406d961e009c492806d025e08d409385410afe06c40f6816f10fe04b2093c12f046a049c0368aff161e00145888a1b161203fc096412f824e085c57f8b0f004e2c540028b11148239d40978ddd12e2286c20d84050cbe2c2456a8afd272e2b8a097c005148201b457f8b0f1622) (q (ReplayFast.packedGroup 6 0xed2055c7f90256005405d804708fa002c3218b7d015600bc24180b101d201245a440bb846a00543fc800b25ee190a055c0151099028e3f2862516bd021e005801707a9011e00b84f917be009c5ee8bd9179a0c445f04015808e149c20380dd008e005419540478ff204ac0108047151d01be1df800a808f1fe42cb94f729c21814a86805315ea1d5c00fc47d01f10056023852700a6165c0cd81f9003e03fc0038015000253842a682e50c0a22b43158bc106a20aba023c047075a1544013821f02b63e8400085010a0e1d4a023c7f90256035406d80a319de154410f80011a5208944188829106a232c41087d1000e009c39082c50ff201bc0108cb711ee011c0438309012e33747979115221e241c1f340a383360004013800b002e028caa28cf119e6587c3c78ceb08c611f425a94e10bde2f32051c0c90a820f8204ac10703f1023e027808f21f615041cd90bb03a2220c28e8cc8811f0ce445d82790b76354c0278367005e03ec0569561011a0b5435f85a0811b00c47974071ac2e170c002865280b700bc1ba405980562f7a02ac7f90285014e30d800a808f107c1ce404582c20b3426e9531076e37e201ed1d7008e1fbc2c186a68057001434a401b800a4be2009c655000b00142e18012800b002c0418053009e00140228071213e005c0c68b6f007219f432b95fd0c3e41d485084a9004e01640558d0c8027020c002804501e201c400b804f0c02122c27c80130055001600280830cde1a343b5876300a6002c0388017009e006c24580c1031a004c13c814f00aa170c14d81b5018e025402d86f700550016041801701ce002c038867d009e023413c8607003600f400b805300162dbc0c683c900090236029800b002e013c018808d00f23612046c083011a002c029801701ce01c402785bd1c1257f430f80270c86063409b83cb12b90236005808300a6005c003804f0c8e1e5432086990906035c077808f08a21244afa83c7011a361a029c08300e2005c33696a9097e09dc0518699041e081c46b879500a6122c060801307f6030c13c81eb02c2009448a403d9ee6427401e80ba80e3013c038800388fe11dc93e800280e311fc0418071115611bc23b847d009e032c53a80c5021225f2065c04f084903160278477000611f40418a750fee4ec403c96af050d01c6003804f0c8e1e543208477018a19b423f800300e22a7c8f9826a818b11dc027927d08fe000a061d6091d850306018848a8177427c8548a91213902d674686f70205008e01182331f420d6c1a28ff8808f0b5439680468113022414e40a98cf22562053c02f0431026e3678650812316a48ca8532811716d412840898ff200bc0c5406f845605e49ad83aa80c3043c128404b9bee0222023c5b50d39002600480ca807f00fc7ca402f891211f40058047009600bc1d180270c0e16fc2938af50bee587c3b8867129d20136a7b894e805f012c023802f0c0e002c23e85bf0d8617a410b804d19e633bcaa289e30df6587c07c88cf112615bc2a094f30a8233bc4f986b3039101360258217008e00bc303800b08fa16fc36185e90cce36cc41c8d2d12ae284c69488932c3e03e407f92750cb6150434394f3277a4904092404b808e181c00586c30bd2012c9e886fb11a220ec158956b253e2a5a025c0470c0e046c00540478b2e002c23e85bf0d8617a4023801729c6587c0258956808f011c2448f2d0d8617a40138217009a01fc1f78db317c1013654d8db31511012e10b8db32a89011e24185e9008e141c027848908fa012c026811d00dd011e283804f0016122423e85bf24ca4814a7184ff2c8e175c05d83d906ce011c68794f72bbd011e9ec80150cea587c6f8892f01d9004630280470b7a1d4ca8a85bd05da516c4e095ab008e05a400884890aba4c244778c388023004402385c102d20b141a08066808f16f42b980110b8216342c582c51d4a011c17682e52b560c541348061294e0f045a440619e4a037c48b40118b7a572c120858b0b1a0f3c9758011249a082ca2d844f0b8205a400f806127060484a0f856b12de32546eb8ef480c316f4ae582410b1616341e792eb05da0c8c3a9402f8c0e00bc00080610db21952017c4830c0e00040308dc3005e00e42ff85bf04f2022c29089bf01ce044401287fc8117000403080e0805f120c01740838002018203ecd191526132468b407b8a86134a039c58b0b36187c551406f802e0e8c2f486c302ee002c0618b6e80cf025c147400d80ce005c073800d01ed019e2cc95190096120c303803907ae0f64a7680670a0e0d940b1848080cf1664025847d0906002c3219237018a24ba025c607002e0b14470908500961ed43f2866f13e201bc24985e100ce0afc5c34067a10a2384162804b000e019c06b406fa10a2384162804b0fca1ed433780170d2e45a4073404ba10a23841628607002e19a4315812300e601bc34b82cf0d2208740948093058a039c76d81bf22d2012c0b1908f215e04e41854073858a238484281230bc2005c76d804b01ed01be16288e1210a02bc00b806f022a039a037c6691c0a467c16288e1002e01bc13080e680df421416288e1015e181c00b960d07b213fc1ba4067800e181c2ca859b0b1a1ed43f2919f0232083c1fc94dd1901013603381290bc2181c33e804f074601342798147051e01bc7f38fa52122) (ReplayFast.packedGroup 6 0x9e403190991722147c272806927c217c402640338b92374a00dcfaf1fea006c01590cb1fea00f478888ba805700f47fa848326020a0c87b8faf1e7e00cc01588890fd21fc43f5800b0f361ec43ce8ed904ad00ae7fa8faf06c2140c87d40259f5e00f479f90ab031e3fd41aa804121ee125401290d508ee00f40158f3e808300f479f8faf031e00bc87d942100ae11f486a403d89123ebc24290cb008200f47fa90f7006209e47d788490fe6006c444403da1963ebc02091b321f600bc87b8e1f08b500ae3f888051b1e432a00dc35b217500361ae90ba800700f4001801b001a00aa001c003014d006e0158489015200ac2f48f2d004e011405c800b0036025c05d80a300fe4a7c3c9883511965344035403d890600aa001c02b0912000c048802a800b3fd47f2872d1fed000e0548021000642747968037005e3f8c00290ab0cfa42b4332803d2135000e01080050cfa02e400180a91e5a427485590a9213e16cc46388410f3a01e471a40a98036165a000c0510092000202cc2a300f20162022c04519de002c6be80b90155029e00282ec813709f419e4015826a0052038c5b30b41009614586ac800f00140628039010602046bb80f1004a09e40278585001602c40438095000e09dc49080a7016a044202fd1e71fce433479883570d9a510412740258106004c04180a9000a026c2e1804f00721b643a480c7137e0204012805f077213ec85380710801031e0028d768153001405440c58106004a061cf25249902e6015860701720246017848301ed017614581fb268a024201fc05d021e00fa060c039010101ce06690ca800300042344007800e01ca03ec00100f902fe0008ec28177000412e409980020262059c001074902c600089348157000454040a980020532053c0071ddd028e000818c812f00046c240958002343a047c0011a6502260008a42810f00049e840818002039a037c001148901b60008a4880d700045494067800229e202ac001155d014e0008aac808f000454c404580022a2200fc00114dd00660008aa8802f0004552401580022a72008c12f00031fe40958001046a037400a40018022011c00083cd0ff2029c10c804f2706005c00f801924a60ffca8f401f8022005c0008047079a007c3fc80a7009e0204a8f40178002004402383cd008a007c00b810d1a82352c5ca8cfd08b218da023c04701fe007c00087f90022086413c8407009e005c1e983390db61b6436980071b9a32cc029826f0262362c80b88bb2259014e00087f9014e131c19240478ff2000400880a7080e015493e87f901120042022c01f1646007c3fc800100222c6c3708b03157a086436183a31b39007e013801f1a36007c00087f9002208641d1821f19e651f41868d310db2324200fc21f0f1608b43fc8001002208643618407017e0e8c00f856f025a223c446806d119623040ad86fb0df201143ac878b0ff2000400882190d86002c02386830e663472023c001002e32641e686ea808b1fe4000801104320e8c36c8e7e803f007c3fc80010022086436180a7074615242a280b308de118c0228d1d1a2a27fc36a86cf0b4a125c65940458f16146a00fc0010ff20044053840700aa118c00b800b2cce086436183a312ae1e2c28d80868023007c2038011008a00443fc938329ee00041eb83d9157a101c05f804f0746002c00b85e9005e592402382e5062a269ca0f8d552932273c0d691fd02ae0b3caa28b832cce255c20e806d123249d46a24047802e5924000802f07b2101c241801106720f5c02787b5210a0a3c023831b012d011e00887f9270653dc00083d9080e013c4a4837500920584037819b0ea603fc04a4011800e00041eb83d900a609a40088101008e00bc6678b86808f00041eb8053070a00443fc938307ea013cae5801f011e002c00b86bb097a01aa008c00107ae014c13483d9003e101c0338011012e023a008c001070a1fe4a7b8007002e00bc09f8011008d019e00083d700a60e341ec8339003e101c02787f9002e1e5c0338161014628cc8428483051d019e00f82c5012e023c2418066811f1fe4519406780020f6419c806680a703f43fc938329ee00041ec833907ae007c20382d91aaa120c99082c500cd01360278ff52196023c8794047802e592497587e52d75011616c8fd700a90056000804f00161fe400a401f97ba2f84013801717be2f341888bd8802b53dc9c1811f095e190a000c001002a1fe400f8235007201140138013023e37e2022c0ab0002007c02380070ff201140dc80d901a61dec47b80530ee218d4b0f847112c5011611a87f902da059c1ef401f803e02ac022804d2a66011c6ad819b000e00043fc8053004e025c797818f080e3e8cb048cce809b007c05586d902a1007e00f804595ea000200fc0a90ff201147978047000e000405580bb003e2944013818f1f464db4667849b0099007e3fc8f2f008e0004013818f1f46181400f847d16f9007e0238a51000e1fe400f8757231602c4667401f800e007a05dc015002502ae29380008153014c0004045802a002c00b806b008e00540b082cd000202ac022877103f2243c054831b133e0fda055c01502c21fe43b5871b0e3a052a037c00b002e0522000c7f9008e0a8c2418001076a011c13c96c6808f0054023847d00de09dc0558001210901be03780ab0002))) (q (ReplayFast.packedGroup 6 0x12016c33900ad00aea4c80168053000c7f94025879a005a011c0031fcd00760018f908033000c7f2401180063f8a007c0031fed00367f78003800e00340018022801b001c006800300b60002006c017000e04cc001c0f10006004c0068017001e0e8c02780110d86141c017801904f20b64519921f06b60a5a00cc021002200bc00c4011801a007400b400f801e0034009800700690036015800d08fa4f640084019800600b2006c00d002e0064017801d800e115200cc007002600a400680170032000c01f8455004a152c00e82a88053001c0098279001a005ca19802906b63e92006c031000600641b2804f06ce157c19c801300c21fc4402803f0056030c23e800b0066227c79890bf001a411a015c01900620f5c1c2802a80630064027836704f20ce400980308053004c41e4019802600640038035001f00bc0074019800e00dc0148018806f000c151801f805e007a01ac003002e03947d0835b15ad00a60018021005201e42df8040806748cc00440319176002486681a9051d00ae16c8021809a398a00fc00706ed003e0038018801b026c034400180060002003c003000e003c000800b00b201e400f8ff3001a0084021401f800e007a013c0030545008e1b68023002d006e1ba8016803307641bb801780ce149c58e8034802b004c00f80628007002c0238075004e011410b804b07922fbc0014013858a015400988e1210a02bc16280bf002a00bc0158093002e0ce4099801906aa02dc1da40198126005c19c81331fca02dc49d4017802a2384010800909fe13bc02e8fe51fce3fc400d8fee802b23841628081005611544709085015e00241628015000a18cc044802700d600da00ac05f0746002402a82c5002e150400a804910a6014a00bc01700120154029401780be0e8c0048055002e00f459288370065005e02a8031003200ec01c8311002d00c601588e100be0e8c010814708aa0194004805500da00c4064812700d63f9a036c02b11c2017c1d18021028e06fc22a8009106e01ac7f38ff10a9e48ca02fc02b08aa002402a82c506ee017a015c02b11c101ae00482d5215e22ec13c807f0119019600490bd05aa3fda01ec06d0c6600f202ac00711c20b14060403980720152021c02d000e002400580690d063fcc86480ad286500b61518001809e002400580f100d600047858fe71fe6010c34181131f9a00b40328279243e01dc13c921f1fee141c09940659fe6013c0048fe7246621043ce86830cd601bc2ba86c70a0e3fda016c0010016013c00480f11fce3fcc3418043246621043ce802d0cd628c42ba85cd0b960194361800480cb1e046f1804f00120e8c37c88c902e61c9c7f2402d80d60004005804f001203c47f38f0b1fe61a0c0898fcd008648cc41f881704f21a1490f837903be58047f7927d140231ac253862b014a045c7b0852d1fe2049c2778ff6800303c40278009000200fc0328071005a017616a81ae805b013c004800b0d06407c1d182510fe21fac402879d24663cc472b8fbb00ba15d471387810b9a172c85787270e5a00b2038c065000201ac078807100e650cc13c82d90516487c1a4407380023e941ad90ae80e3013c004800b00ca1a0c0788001007e01ac16a824700d20a74857806f809e002434183a3246619ac518883f108215f42e685cb10d21e7443185750d8e1e0437c8455119e232444984ef24fa129c05284cb046215bc03d872502e636e44c68e6a80cb03c4000803f009e00248648fad246621243f98065217101ae078848a8007000c03e406980062f7a031c00318610056001801480bf000c381405780060262029c00319a101460018094809b000c047404b80064a92024c0030261011e00180868083000c932403d800601ba01dc00300a500de0018046806b000c647403380062c9a018c0031a990096027901f05b209343f487f528660a743ae8f310066411a00fc683001100460018010803704ec038400f80061404003800b005e1d4c1cd80148003003c24280010522111c23f804f0012006c16b894b27ea3de40c18f6a8037003c14c84850002111c23f804f001250cc7bb90c9217e00ec75e800a8003013c000400f809e0004006c01b001a0d747ba801b001a0d74797800b11c2045c007401b91c200242da801b0a0e3d0400f90cd01c6002c183809d013e421c870850109e211f4025401f9e82120c87c80850015006e2838f84801f0bb400f400d8a0a1404278800d001e010c00d80b3058a354a00dc0090b62116c6a9884505ae193445984c31ef9003e00485b10d863cc486390c5006a1cac351805f0d9a427446287f3011600944a5400d89e2140428280090b6200c413c88bb218e431439586a310da1b3401d88c51eee1fcc05982c50495002600780091e7e3fd401882790a0a432c45d8ff5001e141c00690fa801300dc470800f0a0e43ec01b8f831fea00d400d8075260243dc0fd87f10f721b2c00483a6806f006c03a93010042003c039802b858a02ca00dc483219600dc007845710921fcc7fa801b2156093c28390fa8037003c000801a804b014402482c527f2421200dc483219600dc22b88490fe63e0c0178ff521f61ffc85d400f803643dc7fa802b005e43ec8658faf26722384001803d1e7e00ac012801b21ee00bc87d90cb1f5e0e8c7fa8ab904fa414c0079339058a) (q (ReplayFast.packedGroup 2 0x4400080132c8500060038001005e000c0ec8001000a000e0008489000e0004017801708aa000404182e50c0a17fc0178483004a006c15a801d0046003c00180a10019005e2018001010600bc23e82e500420f5c5c3802b01d602f4028400180020e8c27c8027004100060008010800b007c00b40038006) (ReplayFast.packedGroup 1 0x8003002600b2001c0010006013c0048013000e002c00a8029090600bc0118147001e48cc4228843003222cc45781928007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37048 : (runProg 6 (evenMask 217) (s37048,get4 s37048 0) p37048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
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
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [23, 40] [30] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h24 h38 h76 h82 h88 h94 h96 h100 h102 h104 h106 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R (R Z7227 u82 82) u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R (R (R Z4600 u38 38) u102 102) u107 107),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1502,Z5339,Z1502,Z1502⟩,⟨(R u100 Z2685 100),(R (R Z6208 u82 82) u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R Z163 u36 36),Z3741,(R (R Z7407 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z978,(R Z4827 u96 96),Z978,Z978⟩,⟨(R u100 Z1854 100),(R Z5539 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2865,(R (R Z6398 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z340 79),Z4017,(R Z7578 u94 94),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R (R Z5004 u76 76) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z5749 u96 96) u112 112),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3124,Z6721,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z530 15),Z4258,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1364,(R Z5147 u96 96),Z1364,Z1364⟩,⟨(R u49 Z2517 49),Z6024,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3265 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7256 u82 82),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4638,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1518,(R (R Z5369 u96 96) u112 112),Z1518,Z1518⟩,⟨(R u113 Z2733 113),Z6260,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3774,(R (R Z7504 u24 24) u88 88),(R u1 Z206 1)⟩,⟨(R Z1021 u88 88),(R Z4881 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z1920 u102 102),(R (R Z5589 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2917 49),Z6448,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4080 u76 76) u96 96),(R Z7669 u104 104),(R Z378 u24 24)⟩,⟨Z1267,(R Z5050 u76 76),Z1267,Z1267⟩,⟨Z2301,(R (R Z5808 u38 38) u102 102),Z2301,Z2301⟩,⟨Z3177,Z6771,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4334 u38 38) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1393,(R (R Z5199 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u113 Z2537 113),Z6070,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R Z7083 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R (R Z7307 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1659,(R Z5405 u107 107),Z1659,Z1659⟩,⟨Z2781,Z6328,Z2781,Z2781⟩⟩,⟨⟨Z250,Z3847,(R (R Z7523 u24 24) u88 88),Z250⟩,⟨Z1074,(R Z4920 u76 76),Z1074,Z1074⟩,⟨Z2029,Z5631,Z2029,Z2029⟩,⟨Z2961,(R Z6532 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),Z4132,(R Z7750 u104 104),(R u1 Z426 1)⟩,⟨Z1292,(R (R Z5079 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2348,(R (R Z5857 u107 107) u112 112),Z2348,Z2348⟩,⟨Z3211,(R (R Z6805 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z676,(R (R Z4434 u38 38) u102 102),Z676,Z676⟩,⟨Z1409,(R Z5245 u124 124),Z1409,Z1409⟩,⟨(R u113 Z2570 113),Z6120,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3395,(R Z7124 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,(R Z7344 u94 94),(R u65 Z115 65)⟩,⟨Z949,(R (R Z4775 u38 38) u102 102),Z949,Z949⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R (R Z5475 u38 38) u102 102) u107 107),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u63 Z2820 63),(R (R Z6370 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z294,Z3880,(R (R Z7545 u24 24) u88 88),Z294⟩,⟨Z1112,(R (R Z4955 u76 76) u96 96),Z1112,Z1112⟩,⟨(R u106 Z2115 106),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3024 63),Z6608,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4176 u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1308,(R (R Z5118 u38 38) u102 102),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5960,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R (R (R Z4517 u38 38) u96 96) u102 102),Z702,Z702⟩,⟨Z1457,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1457,Z1457⟩,⟨(R u113 Z2634 113),(R Z6176 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3527,(R Z7237 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R (R (R Z4606 u38 38) u102 102) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1506,(R Z5350 u124 124),Z1506,Z1506⟩,⟨(R Z2695 u124 124),(R Z6222 u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R Z167 u36 36),Z3756,(R (R Z7437 u94 94) u104 104),(R Z167 u36 36)⟩,⟨Z985,(R (R (R Z4850 u38 38) u96 96) u102 102),Z985,Z985⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R (R Z5553 u38 38) u102 102) u107 107),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2883 u24 24),(R Z6408 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4034 u112 112),Z7593,(R u79 Z346 79)⟩,⟨Z1235,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1235,Z1235⟩,⟨(R u106 Z2180 106),(R (R (R Z5790 u38 38) u102 102) u107 107),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3138 63),(R Z6748 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4272 u96 96),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1371,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1371,Z1371⟩,⟨(R u113 Z2525 113),(R Z6036 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z6982 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R (R Z7272 u82 82) u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4708,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5382 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2744 113),Z6280,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R (R Z7509 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1046,(R Z4900 u112 112),Z1046,Z1046⟩,⟨Z1978,(R (R Z5602 u96 96) u107 107),Z1978,Z1978⟩,⟨(R u49 Z2929 49),Z6460,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7693 u94 94),(R Z401 u104 104)⟩,⟨Z1274,Z5057,Z1274,Z1274⟩,⟨Z2318,(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),Z2318,Z2318⟩,⟨Z3189,(R Z6782 u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z634 15),Z4374,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1397,(R (R Z5213 u38 38) u102 102),Z1397,Z1397⟩,⟨(R u49 Z2542 49),Z6086,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3641,(R (R Z7311 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z885,(R Z4750 u76 76),Z885,Z885⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5415 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2792,(R (R Z6350 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R Z269 u38 38),Z3858,(R (R Z7528 u24 24) u88 88),(R Z269 u38 38)⟩,⟨Z1082,(R (R Z4926 u76 76) u96 96),Z1082,Z1082⟩,⟨Z2050,(R Z5650 u124 124),Z2050,Z2050⟩,⟨(R Z2986 u42 42),Z6562,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,Z7767,(R u65 Z441 65)⟩,⟨Z1296,(R Z5086 u124 124),Z1296,Z1296⟩,⟨Z2364,(R (R Z5864 u112 112) u124 124),Z2364,Z2364⟩,⟨Z3220,Z6826,Z3220,Z3220⟩⟩,⟨⟨Z684,Z4466,Z684,Z684⟩,⟨Z1413,(R Z5256 u124 124),Z1413,Z1413⟩,⟨Z2594,Z6130,Z2594,Z2594⟩,⟨Z3417,(R Z7154 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R Z7363 u104 104),(R u65 Z126 65)⟩,⟨Z960,Z4783,Z960,Z960⟩,⟨(R Z1786 u36 36),(R (R Z5480 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2834 127),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3885,(R (R (R Z7550 u24 24) u88 88) u104 104),(R Z298 u102 102)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z4970 u38 38) u76 76) u102 102),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2135 u107 107),(R (R (R Z5717 u38 38) u96 96) u102 102),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3036 63),(R Z6630 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4186,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1324,(R Z5127 u96 96),Z1324,Z1324⟩,⟨Z2469,Z5970,Z2469,Z2469⟩,⟨(R u127 Z3253 127),(R Z6913 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z715,(R Z4524 u96 96),Z715,Z715⟩,⟨Z1470,(R Z5303 u112 112),Z1470,Z1470⟩,⟨Z2647,(R Z6182 u82 82),Z2647,Z2647⟩,⟨Z3488,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),(R (R (R Z4613 u38 38) u102 102) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1510,Z5355,Z1510,Z1510⟩,⟨(R u49 Z2707 49),(R Z6232 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z179,Z3761,(R (R Z7491 u24 24) u88 88),Z179⟩,⟨Z1004,(R (R Z4868 u38 38) u102 102),Z1004,Z1004⟩,⟨(R Z1893 u38 38),(R (R (R Z5557 u38 38) u102 102) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2906 u104 104),Z6420,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z357,(R Z4050 u76 76),(R (R Z7636 u94 94) u104 104),Z357⟩,⟨Z1248,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1248,Z1248⟩,⟨Z2203,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2203,Z2203⟩,⟨(R u127 Z3153 127),(R Z6754 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,(R (R Z4280 u38 38) u102 102),Z586,Z586⟩,⟨Z1381,(R Z5166 u107 107),Z1381,Z1381⟩,⟨(R u113 Z2529 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R Z7287 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R Z4720 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5387 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2757,(R (R Z6296 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u65 Z227 65)⟩,⟨Z1053,(R Z4905 u76 76),Z1053,Z1053⟩,⟨Z1990,(R (R Z5617 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u113 Z2943 113),Z6488,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4110 u76 76),(R (R Z7698 u94 94) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1283,(R (R Z5064 u38 38) u102 102),Z1283,Z1283⟩,⟨Z2330,(R (R (R Z5816 u38 38) u102 102) u124 124),Z2330,Z2330⟩,⟨Z3197,(R (R Z6796 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),Z4404,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1401,(R (R Z5226 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2546 49),Z6100,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R (R Z7094 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R (R Z7317 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z889,Z4756,Z889,Z889⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5427 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2801,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R Z273 u38 38),Z3864,(R (R Z7533 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1086,(R Z4939 u76 76),Z1086,Z1086⟩,⟨Z2083,(R Z5660 u96 96),Z2083,Z2083⟩,⟨Z2998,Z6578,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4154 u38 38) u102 102),(R Z7819 u104 104),(R u65 Z450 65)⟩,⟨Z1300,Z5103,Z1300,Z1300⟩,⟨(R u106 Z2380 106),(R Z5886 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3227 u94 94),(R Z6833 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z690,Z4482,Z690,Z690⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5265 u96 96),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u49 Z2598 49),(R Z6144 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,(R (R Z7177 u82 82) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,Z7376,(R u65 Z130 65)⟩,⟨Z965,Z4791,Z965,Z965⟩,⟨(R u100 Z1798 100),(R (R Z5523 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2846 127),(R (R Z6385 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3980,(R (R Z7561 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1141,(R (R Z4977 u76 76) u124 124),Z1141,Z1141⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6668,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u106 Z504 106),Z4208,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1337 u94 94),Z5135,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2478,Z5982,Z2478,Z2478⟩,⟨(R u127 Z3257 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4540 u96 96) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1492,(R Z5323 u112 112),Z1492,Z1492⟩,⟨(R Z2668 u36 36),(R (R Z6190 u82 82) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3495,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3557,(R (R Z7247 u82 82) u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R (R Z4618 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1514,Z5362,Z1514,Z1514⟩,⟨Z2724,Z6244,Z2724,Z2724⟩⟩,⟨⟨(R Z188 u76 76),Z3765,(R (R Z7499 u24 24) u88 88),(R Z188 u76 76)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4873 u38 38) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z1912,(R Z5574 u107 107),Z1912,Z1912⟩,⟨(R (R Z2910 u88 88) u104 104),Z6434,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z368,(R Z4060 u76 76),(R Z7645 u104 104),Z368⟩,⟨Z1260,(R Z5035 u76 76),Z1260,Z1260⟩,⟨(R Z2212 u44 44),(R (R (R Z5804 u38 38) u102 102) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3164 127),Z6767,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4300 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1388,(R Z5189 u112 112),Z1388,Z1388⟩,⟨(R u113 Z2533 113),(R Z6058 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,(R Z7049 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R Z7292 u82 82),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4733 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1628 u24 24),Z5394,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2776 u38 38),(R Z6308 u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u65 Z238 65)⟩,⟨Z1069,(R (R Z4915 u76 76) u107 107),Z1069,Z1069⟩,⟨(R Z2024 u104 104),(R (R Z5622 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6504 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4120 u76 76),(R Z7727 u94 94),(R u1 Z414 1)⟩,⟨Z1288,Z5074,Z1288,Z1288⟩,⟨Z2343,(R Z5834 u112 112),Z2343,Z2343⟩,⟨Z3201,(R (R Z6800 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),Z4418,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1405,Z5234,Z1405,Z1405⟩,⟨(R u49 Z2550 49),(R (R Z6113 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R Z7119 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,Z7324,(R u1 Z100 1)⟩,⟨Z935,Z4767,Z935,Z935⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5455 u38 38) u96 96) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2805 u102 102),(R (R Z6362 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z284,Z3874,(R (R (R Z7539 u24 24) u88 88) u104 104),Z284⟩,⟨Z1096,(R Z4949 u76 76),Z1096,Z1096⟩,⟨(R Z2104 u42 42),(R (R (R Z5674 u38 38) u102 102) u107 107),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3010 106),Z6594,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z470,(R Z4168 u107 107),Z470,Z470⟩,⟨Z1304,(R Z5111 u112 112),Z1304,Z1304⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z5899 u24 24) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3237 63),(R Z6865 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z694,Z4502,Z694,Z694⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z5279 u38 38) u102 102) u107 107),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2623 113),Z6166,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z147,Z3724,(R (R Z7401 u24 24) u88 88),Z147⟩,⟨Z970,(R (R Z4817 u38 38) u102 102),Z970,Z970⟩,⟨(R u100 Z1847 100),Z5531,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2852 127),(R (R Z6390 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4002,(R (R Z7565 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1167,(R (R Z4987 u76 76) u112 112),Z1167,Z1167⟩,⟨(R u106 Z2171 106),(R (R (R Z5739 u96 96) u107 107) u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3094 u44 44),Z6702,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4234,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,(R Z5140 u96 96),Z1341,Z1341⟩,⟨(R u49 Z2511 49),Z5996,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4548 u96 96) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1496 u94 94),(R Z5329 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2673 u36 36),(R Z6198 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3505,(R Z7215 u82 82),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,(R Z7228 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R (R Z4602 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1503,(R Z5341 u96 96),Z1503,Z1503⟩,⟨Z2686,(R Z6210 u82 82),Z2686,Z2686⟩⟩,⟨⟨(R Z164 u36 36),Z3745,(R (R Z7408 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z979,(R (R Z4829 u38 38) u102 102),Z979,Z979⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5540 u96 96) u124 124),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2871,(R (R Z6400 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z341 79),Z4018,(R Z7587 u94 94),(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R (R (R Z5008 u76 76) u96 96) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5750 u96 96) u124 124),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3125 63),(R Z6731 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4262,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1366,(R (R Z5157 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u49 Z2518 49),Z6026,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3577,(R (R Z7258 u82 82) u104 104),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4692 u107 107),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1519,(R Z5370 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2738 113),Z6264,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3793,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u1 Z207 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4882,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z1922 u102 102),Z5590,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6450 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z380,(R (R (R Z4085 u38 38) u76 76) u102 102),(R Z7672 u104 104),Z380⟩,⟨Z1268,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1268,Z1268⟩,⟨Z2302,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2302,Z2302⟩,⟨Z3183,Z6775,Z3183,Z3183⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4336 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1394,(R Z5204 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2538 113),Z6072,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R (R Z7308 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4747 u76 76) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5412 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2783,Z6334,Z2783,Z2783⟩⟩,⟨⟨Z255,Z3848,(R (R (R Z7524 u24 24) u88 88) u104 104),Z255⟩,⟨Z1075,(R Z4921 u76 76),Z1075,Z1075⟩,⟨Z2038,(R (R Z5639 u107 107) u112 112),Z2038,Z2038⟩,⟨Z2965,Z6536,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z434 65),Z4134,(R Z7751 u104 104),(R u65 Z434 65)⟩,⟨Z1293,Z5080,Z1293,Z1293⟩,⟨Z2351,(R (R (R Z5858 u107 107) u112 112) u124 124),Z2351,Z2351⟩,⟨Z3214,Z6814,Z3214,Z3214⟩⟩,⟨⟨Z677,Z4450,Z677,Z677⟩,⟨Z1410,(R Z5247 u96 96),Z1410,Z1410⟩,⟨(R u113 Z2572 113),(R Z6125 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R Z7127 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R (R Z7346 u94 94) u104 104),(R u65 Z116 65)⟩,⟨Z950,Z4776,Z950,Z950⟩,⟨Z1765,(R (R Z5476 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u63 Z2821 63),(R (R Z6372 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3881,(R (R (R Z7546 u24 24) u88 88) u104 104),(R Z295 u102 102)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u106 Z2116 106),(R (R Z5679 u38 38) u102 102),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3025 63),Z6622,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4180,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1311,(R Z5121 u107 107),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6905 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z706,(R (R (R Z4518 u38 38) u96 96) u102 102),Z706,Z706⟩,⟨Z1464,(R (R Z5284 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2635 113),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3528,(R (R Z7238 u82 82) u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R (R (R Z4607 u38 38) u102 102) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1507,Z5351,Z1507,Z1507⟩,⟨Z2700,(R Z6226 u82 82),Z2700,Z2700⟩⟩,⟨⟨Z173,Z3758,(R Z7446 u104 104),Z173⟩,⟨Z986,(R (R Z4855 u96 96) u112 112),Z986,Z986⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5554 u38 38) u102 102),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2884 u24 24),Z6410,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z349,Z4038,Z7596,Z349⟩,⟨Z1236,(R (R (R (R Z5023 u38 38) u76 76) u102 102) u107 107),Z1236,Z1236⟩,⟨(R u106 Z2181 106),(R (R Z5791 u38 38) u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3140 63),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z567,(R (R Z4277 u38 38) u102 102),Z567,Z567⟩,⟨Z1375,(R (R Z5162 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u113 Z2526 113),Z6040,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R Z7274 u82 82) u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),(R Z4710 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5384 u38 38) u102 102) u107 107),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2745 113),Z6288,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3803,(R (R Z7510 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1048,(R Z4901 u124 124),Z1048,Z1048⟩,⟨Z1983,(R (R Z5604 u96 96) u112 112),Z1983,Z1983⟩,⟨(R u49 Z2930 49),Z6464,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4104 u76 76),(R Z7694 u94 94),(R (R Z402 u88 88) u104 104)⟩,⟨Z1277,Z5059,Z1277,Z1277⟩,⟨Z2319,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2319,Z2319⟩,⟨Z3194,(R (R Z6793 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),(R Z4378 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1398,Z5222,Z1398,Z1398⟩,⟨(R u49 Z2543 49),Z6094,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R (R Z7091 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R (R Z7312 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z886,Z4751,Z886,Z886⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5417 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2794,(R (R Z6352 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨(R Z270 u38 38),Z3860,(R (R Z7529 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1083,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1083,Z1083⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z5654 u38 38) u96 96) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2989 u42 42),Z6566,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,Z7768,(R u65 Z446 65)⟩,⟨Z1297,Z5087,Z1297,Z1297⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5869 u112 112) u124 124),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3224,(R Z6829 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z686,(R Z4470 u96 96),Z686,Z686⟩,⟨Z1414,Z5257,Z1414,Z1414⟩,⟨(R u49 Z2595 49),Z6132,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R Z7157 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,Z7371,(R u65 Z127 65)⟩,⟨Z961,Z4785,Z961,Z961⟩,⟨(R Z1788 u36 36),(R Z5510 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),(R (R Z6377 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z299 u102 102),Z3886,(R (R (R Z7551 u24 24) u88 88) u104 104),(R Z299 u102 102)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4971 u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R (R (R Z5719 u38 38) u96 96) u102 102) u107 107),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3037 63),(R Z6632 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4188,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1330,(R (R Z5129 u38 38) u102 102),Z1330,Z1330⟩,⟨(R Z2475 u44 44),(R (R Z5974 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3254 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4530 u96 96) u107 107),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1471,(R Z5307 u112 112),Z1471,Z1471⟩,⟨Z2656,(R Z6184 u82 82),Z2656,Z2656⟩,⟨Z3489,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R (R Z7244 u82 82) u94 94),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1511,(R Z5359 u112 112),Z1511,Z1511⟩,⟨(R u49 Z2712 49),Z6236,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3762,(R (R Z7493 u24 24) u88 88),(R u100 Z180 100)⟩,⟨Z1005,(R (R (R Z4870 u38 38) u102 102) u107 107),Z1005,Z1005⟩,⟨(R Z1894 u38 38),(R (R Z5558 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2907 u88 88),(R Z6424 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z360,(R Z4052 u76 76),(R Z7640 u94 94),Z360⟩,⟨Z1251,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z1251,Z1251⟩,⟨Z2204,(R (R Z5795 u38 38) u102 102),Z2204,Z2204⟩,⟨(R u127 Z3154 127),(R Z6760 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4290 u107 107),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1382,(R (R Z5179 u107 107) u112 112),Z1382,Z1382⟩,⟨(R u113 Z2530 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R Z7040 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z7288 u82 82),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),(R Z4722 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2768,Z6298,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u65 Z232 65)⟩,⟨Z1057,(R Z4908 u76 76),Z1057,Z1057⟩,⟨Z2001,(R (R (R Z5619 u38 38) u102 102) u107 107),Z2001,Z2001⟩,⟨(R u113 Z2946 113),Z6490,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,(R (R Z4114 u76 76) u124 124),(R (R Z7714 u94 94) u104 104),Z406⟩,⟨Z1285,Z5065,Z1285,Z1285⟩,⟨Z2338,(R (R Z5824 u107 107) u112 112),Z2338,Z2338⟩,⟨Z3198,(R (R Z6797 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),(R Z4406 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1402,(R Z5229 u107 107),Z1402,Z1402⟩,⟨(R u49 Z2547 49),(R Z6102 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z7096 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R (R Z7318 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z917,(R Z4757 u96 96),Z917,Z917⟩,⟨Z1712,(R Z5443 u96 96),Z1712,Z1712⟩,⟨(R Z2802 u102 102),(R (R (R Z6359 u24 24) u88 88) u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z275,Z3866,(R (R Z7535 u24 24) u88 88),Z275⟩,⟨Z1093,(R (R Z4941 u76 76) u96 96),Z1093,Z1093⟩,⟨Z2095,(R (R Z5661 u96 96) u124 124),Z2095,Z2095⟩,⟨(R u106 Z3001 106),Z6580,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4156 u38 38) u102 102),(R Z7827 u104 104),(R u65 Z452 65)⟩,⟨Z1301,(R Z5104 u96 96),Z1301,Z1301⟩,⟨(R u106 Z2381 106),(R Z5887 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3228 u94 94),(R Z6835 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z691,(R Z4492 u107 107),Z691,Z691⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5266 u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2610 49),Z6148,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3436,(R Z7180 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z139,Z3719,Z7392,Z139⟩,⟨Z966,(R Z4795 u112 112),Z966,Z966⟩,⟨(R u100 Z1801 100),(R Z5526 u107 107),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z2847 127),(R (R Z6386 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3986,(R (R Z7562 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1142,(R (R Z4980 u76 76) u96 96),Z1142,Z1142⟩,⟨(R u106 Z2168 106),(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3073,Z6670,Z3073,Z3073⟩⟩,⟨⟨(R u106 Z505 106),(R Z4210 u96 96),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1338 u82 82),(R Z5136 u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2479 u44 44),(R Z5988 u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3258 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4542 u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1493,(R Z5325 u124 124),Z1493,Z1493⟩,⟨(R Z2670 u36 36),(R (R Z6192 u82 82) u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3496,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3559,(R Z7253 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),(R (R Z4620 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1515,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2727 113),Z6248,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z194,Z3767,(R (R (R Z7501 u24 24) u88 88) u94 94),Z194⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z4874 u38 38) u102 102) u124 124),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1913,(R Z5576 u107 107),Z1913,Z1913⟩,⟨(R (R Z2911 u88 88) u104 104),Z6438,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4068 u76 76),Z7648,(R Z374 u24 24)⟩,⟨Z1262,(R (R (R Z5043 u76 76) u107 107) u112 112),Z1262,Z1262⟩,⟨(R Z2214 u44 44),(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3165 127),(R Z6768 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4302,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1389,(R Z5190 u124 124),Z1389,Z1389⟩,⟨(R u113 Z2534 113),(R Z6060 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R (R Z7054 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R (R Z7293 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4737 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1629,(R Z5395 u124 124),Z1629,Z1629⟩,⟨(R Z2777 u38 38),Z6310,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u65 Z239 65)⟩,⟨Z1070,(R Z4916 u76 76),Z1070,Z1070⟩,⟨(R Z2025 u104 104),(R (R (R Z5623 u38 38) u102 102) u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6512 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4122,(R Z7729 u94 94),(R u1 Z415 1)⟩,⟨Z1289,Z5075,Z1289,Z1289⟩,⟨Z2344,(R Z5835 u124 124),Z2344,Z2344⟩,⟨Z3203,(R (R Z6802 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z660 79),Z4420,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1406,Z5235,Z1406,Z1406⟩,⟨(R u49 Z2551 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R Z7120 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,Z7333,(R u1 Z101 1)⟩,⟨Z940,Z4770,Z940,Z940⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5462 u96 96) u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2806,(R (R Z6364 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z285,Z3875,(R (R Z7540 u24 24) u88 88),Z285⟩,⟨(R Z1099 u24 24),(R (R Z4950 u76 76) u124 124),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z5675 u38 38) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3011 106),Z6596,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z471,Z4170,Z471,Z471⟩,⟨Z1305,Z5112,Z1305,Z1305⟩,⟨Z2401,Z5918,Z2401,Z2401⟩,⟨(R u63 Z3241 63),Z6878,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,(R Z4506 u124 124),Z695,Z695⟩,⟨Z1447,(R (R Z5280 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2624 113),Z6168,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R (R Z7191 u82 82) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z152,Z3733,(R (R Z7402 u24 24) u88 88),Z152⟩,⟨Z972,(R Z4822 u112 112),Z972,Z972⟩,⟨(R u100 Z1848 100),(R (R (R Z5533 u38 38) u96 96) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2855,(R (R Z6392 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z331 79),(R Z4006 u96 96),(R (R Z7566 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1168,(R (R Z4989 u76 76) u124 124),Z1168,Z1168⟩,⟨(R u106 Z2172 106),(R (R (R Z5741 u96 96) u107 107) u124 124),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3095 u44 44),Z6706,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4240 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1355,(R (R Z5144 u96 96) u112 112),Z1355,Z1355⟩,⟨(R u49 Z2514 49),Z5998,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3262 127),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4550 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1497 u94 94),(R (R Z5331 u38 38) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2679 100),(R Z6200 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3506,(R (R Z7216 u82 82) u94 94),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R (R Z7231 u82 82) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R (R Z4604 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1504,(R (R Z5343 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u100 Z2689 100),(R Z6212 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R Z165 u36 36),Z3746,(R (R Z7409 u24 24) u88 88),(R Z165 u36 36)⟩,⟨Z980,(R Z4836 u124 124),Z980,Z980⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5541 u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2880,Z6402,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z343 79),(R Z4026 u107 107),(R Z7590 u104 104),(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R (R (R Z5010 u76 76) u96 96) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5751 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z6734 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4266,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1369,(R (R (R Z5159 u38 38) u102 102) u107 107),Z1369,Z1369⟩,⟨(R u49 Z2520 49),Z6028,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3267 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,(R Z7261 u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R Z4696 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1520,(R (R Z5371 u96 96) u124 124),Z1520,Z1520⟩,⟨(R u113 Z2739 113),(R Z6268 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3794,(R (R Z7506 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1023,(R Z4893 u107 107),Z1023,Z1023⟩,⟨Z1923,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z6452 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,(R (R (R Z4086 u38 38) u76 76) u102 102),Z7682,Z390⟩,⟨Z1271,(R (R Z5053 u76 76) u112 112),Z1271,Z1271⟩,⟨Z2303,(R (R Z5810 u38 38) u102 102),Z2303,Z2303⟩,⟨Z3185,Z6776,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z622 15),(R Z4348 u107 107),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1395,(R Z5206 u124 124),Z1395,Z1395⟩,⟨(R u113 Z2540 113),Z6078,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3326,(R (R Z7085 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4748 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5413 u112 112) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2788,Z6344,Z2788,Z2788⟩⟩,⟨⟨Z261,Z3849,(R (R Z7525 u24 24) u88 88),Z261⟩,⟨Z1076,(R Z4923 u76 76),Z1076,Z1076⟩,⟨Z2039,(R Z5640 u107 107),Z2039,Z2039⟩,⟨Z2976,(R Z6542 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),Z4136,Z7765,(R u65 Z437 65)⟩,⟨Z1294,(R Z5084 u112 112),Z1294,Z1294⟩,⟨Z2352,(R (R Z5859 u107 107) u112 112),Z2352,Z2352⟩,⟨Z3215,(R Z6818 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z678,(R Z4454 u112 112),Z678,Z678⟩,⟨Z1411,(R (R Z5249 u38 38) u102 102),Z1411,Z1411⟩,⟨(R u113 Z2573 113),(R Z6126 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3399,(R Z7130 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R Z7349 u94 94),(R u65 Z117 65)⟩,⟨Z951,(R Z4780 u112 112),Z951,Z951⟩,⟨Z1782,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1782,Z1782⟩,⟨(R u63 Z2824 63),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z296 u102 102),Z3882,(R (R (R Z7548 u24 24) u88 88) u104 104),(R Z296 u102 102)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z4966 u76 76),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u106 Z2119 106),(R Z5702 u112 112),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3030 63),Z6624,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4182 u124 124),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1317,(R Z5123 u112 112),Z1317,Z1317⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5964 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z708,(R (R (R Z4519 u38 38) u96 96) u102 102),Z708,Z708⟩,⟨Z1465,(R Z5288 u112 112),Z1465,Z1465⟩,⟨(R u113 Z2636 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,(R (R Z7239 u82 82) u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1508,(R Z5352 u96 96),Z1508,Z1508⟩,⟨(R u49 Z2701 49),(R Z6228 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3759,(R (R Z7489 u24 24) u88 88),(R u100 Z174 100)⟩,⟨Z990,(R (R Z4857 u96 96) u124 124),Z990,Z990⟩,⟨Z1871,(R (R (R Z5555 u38 38) u102 102) u112 112),Z1871,Z1871⟩,⟨Z2886,Z6414,Z2886,Z2886⟩⟩,⟨⟨Z353,(R Z4042 u124 124),Z7601,Z353⟩,⟨Z1239,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1239,Z1239⟩,⟨(R u106 Z2182 106),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3151 127),(R Z6752 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z576,(R (R Z4278 u38 38) u102 102),Z576,Z576⟩,⟨Z1376,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1376,Z1376⟩,⟨(R u113 Z2527 113),Z6042,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R Z6994 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R (R Z7275 u82 82) u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R (R Z4714 u112 112) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5385 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2750,Z6292,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3810,(R (R Z7511 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1051,Z4902,Z1051,Z1051⟩,⟨Z1984,(R (R Z5606 u96 96) u124 124),Z1984,Z1984⟩,⟨(R u49 Z2932 49),Z6482,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4106 u76 76) u112 112),(R Z7695 u94 94),(R (R Z403 u88 88) u104 104)⟩,⟨Z1280,Z5061,Z1280,Z1280⟩,⟨Z2326,(R (R (R Z5814 u38 38) u102 102) u124 124),Z2326,Z2326⟩,⟨Z3195,(R (R Z6794 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4386 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1399,Z5223,Z1399,Z1399⟩,⟨(R u49 Z2544 49),Z6096,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R (R Z7092 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3644,(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z87 u82 82)⟩,⟨Z887,Z4752,Z887,Z887⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5420 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2797,(R (R Z6354 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R Z271 u38 38),Z3861,(R (R Z7530 u24 24) u88 88),(R Z271 u38 38)⟩,⟨Z1084,(R (R Z4935 u76 76) u124 124),Z1084,Z1084⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5655 u96 96),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2990 u42 42),Z6572,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z4144,(R Z7778 u104 104),(R u65 Z447 65)⟩,⟨Z1298,(R Z5091 u96 96),Z1298,Z1298⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5870 u112 112),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3225 u94 94),(R Z6831 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z688,(R (R Z4478 u38 38) u102 102),Z688,Z688⟩,⟨Z1422,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1422,Z1422⟩,⟨(R u49 Z2596 49),Z6136,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3704,Z7373,(R u65 Z128 65)⟩,⟨Z963,(R Z4788 u96 96),Z963,Z963⟩,⟨(R Z1789 u36 36),(R Z5519 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),(R (R Z6378 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z300,Z3894,(R (R Z7553 u24 24) u88 88),Z300⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R Z4975 u76 76) u112 112),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3057 127),(R Z6638 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z502,Z4190,Z502,Z502⟩,⟨(R (R Z1335 u82 82) u94 94),Z5130,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2476 u44 44),(R (R Z5976 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3255 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z719,(R Z4534 u96 96),Z719,Z719⟩,⟨Z1490,(R Z5309 u112 112),Z1490,Z1490⟩,⟨Z2662,(R Z6186 u82 82),Z2662,Z2662⟩,⟨Z3491,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R (R Z7245 u82 82) u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R (R (R Z4615 u38 38) u102 102) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1512,Z5360,Z1512,Z1512⟩,⟨(R u49 Z2717 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3763,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u100 Z183 100)⟩,⟨Z1006,(R (R Z4871 u38 38) u102 102),Z1006,Z1006⟩,⟨(R Z1896 u38 38),(R Z5562 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6426,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z364,(R Z4056 u76 76),(R Z7641 u94 94),Z364⟩,⟨Z1254,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1254,Z1254⟩,⟨(R Z2210 u44 44),(R (R (R Z5802 u38 38) u102 102) u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3162 127),(R Z6761 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4294,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1383,(R Z5187 u112 112),Z1383,Z1383⟩,⟨(R u113 Z2531 113),Z6050,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z7043 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z7290 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z786 79),(R Z4730 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5389 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2774 u38 38),Z6302,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u65 Z233 65)⟩,⟨Z1058,(R (R Z4910 u76 76) u96 96),Z1058,Z1058⟩,⟨Z2003,(R (R Z5620 u38 38) u102 102),Z2003,Z2003⟩,⟨(R u113 Z2947 113),(R Z6494 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4116 u76 76) u124 124),(R (R Z7715 u94 94) u104 104),(R u1 Z408 1)⟩,⟨Z1286,(R Z5069 u112 112),Z1286,Z1286⟩,⟨Z2339,(R Z5828 u112 112),Z2339,Z2339⟩,⟨Z3199,(R (R Z6798 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),(R Z4408 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1403,(R Z5231 u112 112),Z1403,Z1403⟩,⟨(R u49 Z2548 49),(R Z6104 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,Z7106,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R (R Z7319 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z922,(R (R Z4759 u38 38) u102 102),Z922,Z922⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5445 u38 38) u102 102),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2803 u102 102),(R (R (R Z6360 u24 24) u88 88) u94 94),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z276,Z3868,(R (R Z7537 u24 24) u88 88),Z276⟩,⟨Z1094,(R (R (R Z4943 u38 38) u76 76) u102 102),Z1094,Z1094⟩,⟨Z2096,(R Z5662 u96 96),Z2096,Z2096⟩,⟨(R u106 Z3008 106),Z6586,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z455,Z4158,(R Z7829 u104 104),Z455⟩,⟨Z1302,(R (R Z5106 u38 38) u102 102),Z1302,Z1302⟩,⟨Z2384,Z5890,Z2384,Z2384⟩,⟨(R Z3229 u94 94),(R Z6836 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z692,(R Z4498 u112 112),Z692,Z692⟩,⟨(R (R Z1444 u76 76) u124 124),(R Z5267 u96 96),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u113 Z2621 113),Z6156,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,(R Z7184 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3721,(R (R Z7399 u24 24) u88 88),Z141⟩,⟨Z967,Z4796,Z967,Z967⟩,⟨(R Z1817 u107 107),(R Z5528 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2849 127),(R (R Z6388 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3994,(R (R Z7563 u24 24) u88 88),(R u15 Z318 15)⟩,⟨(R Z1153 u24 24),(R (R (R Z4982 u38 38) u76 76) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2169 106),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3082,Z6672,Z3082,Z3082⟩⟩,⟨⟨(R Z506 u76 76),(R Z4212 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5137,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2509 49),Z5990,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4544 u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1494 u94 94),Z5326,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2671 u36 36),(R Z6194 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3498,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R Z7254 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R Z4628 u107 107),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1516,(R Z5365 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2731 113),(R Z6252 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3769,(R (R Z7502 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4875 u38 38) u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1918 u102 102),(R Z5581 u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,Z6444,Z2912,Z2912⟩⟩,⟨⟨Z375,(R Z4074 u76 76),Z7649,Z375⟩,⟨Z1264,(R (R Z5047 u76 76) u112 112),Z1264,Z1264⟩,⟨Z2295,(R (R (R Z5806 u38 38) u102 102) u107 107),Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6769,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,(R Z4306 u124 124),Z618,Z618⟩,⟨Z1390,Z5194,Z1390,Z1390⟩,⟨(R u113 Z2535 113),Z6062,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R (R Z7068 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R Z7296 u94 94),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4738 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1630 u24 24),Z5396,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2778 u38 38),Z6316,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z244,Z3832,(R (R (R Z7521 u24 24) u88 88) u94 94),Z244⟩,⟨Z1071,(R (R Z4917 u76 76) u112 112),Z1071,Z1071⟩,⟨(R Z2027 u104 104),(R (R Z5624 u38 38) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6522 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4124,(R Z7741 u104 104),(R u1 Z421 1)⟩,⟨Z1290,Z5076,Z1290,Z1290⟩,⟨Z2345,Z5836,Z2345,Z2345⟩,⟨Z3208,(R (R Z6803 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z669,Z4422,Z669,Z669⟩,⟨Z1407,(R Z5236 u96 96),Z1407,Z1407⟩,⟨(R u113 Z2568 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3392,(R (R Z7121 u94 94) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,Z7340,(R u1 Z103 1)⟩,⟨Z941,Z4772,Z941,Z941⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5463 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u63 Z2814 63),(R (R Z6366 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z287,Z3878,(R (R Z7542 u24 24) u88 88),Z287⟩,⟨(R Z1100 u24 24),(R Z4951 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2107 u42 42),(R (R (R Z5676 u38 38) u102 102) u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3013 u124 124),Z6600,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z481 u42 42),Z4172,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1306,Z5114,Z1306,Z1306⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5922,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6880,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,(R Z4508 u124 124),Z696,Z696⟩,⟨Z1452,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2632 113),(R Z6172 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R (R Z7195 u82 82) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z155,Z3737,(R (R (R Z7404 u24 24) u88 88) u104 104),Z155⟩,⟨Z973,Z4823,Z973,Z973⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5534 u96 96),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2859,(R (R Z6394 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4014 u38 38) u102 102),(R Z7567 u94 94),(R u79 Z334 79)⟩,⟨Z1171,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1171,Z1171⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5747 u96 96) u112 112),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R Z3096 u44 44),Z6712,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z524 15),Z4242,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1356,(R Z5145 u96 96),Z1356,Z1356⟩,⟨(R u49 Z2515 49),Z6000,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4592 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1499,(R Z5334 u107 107),Z1499,Z1499⟩,⟨Z2680,(R Z6202 u82 82),Z2680,Z2680⟩,⟨Z3510,(R (R Z7220 u82 82) u104 104),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,(R Z7235 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R (R (R Z4605 u38 38) u102 102) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1505,(R Z5348 u112 112),Z1505,Z1505⟩,⟨(R u100 Z2692 100),(R Z6220 u82 82),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R Z166 u36 36),Z3747,(R (R Z7410 u24 24) u88 88),(R Z166 u36 36)⟩,⟨Z984,(R (R Z4840 u38 38) u102 102),Z984,Z984⟩,⟨(R u100 Z1860 100),(R (R Z5551 u38 38) u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2881 u24 24),(R Z6406 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4028 u107 107),Z7591,(R u79 Z344 79)⟩,⟨Z1181,(R (R Z5011 u76 76) u96 96),Z1181,Z1181⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5752 u96 96) u124 124),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3128 63),Z6738,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4270 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1370,(R (R Z5160 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u49 Z2524 49),Z6030,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),Z6978,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,(R (R Z7265 u82 82) u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4704 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1553,(R Z5372 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2743 113),Z6272,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3799,(R (R Z7508 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z1025,(R (R Z4899 u112 112) u124 124),Z1025,Z1025⟩,⟨Z1977,(R Z5600 u96 96),Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z6454,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4087 u38 38) u76 76) u102 102),(R (R Z7690 u94 94) u104 104),(R Z400 u88 88)⟩,⟨Z1273,(R Z5055 u76 76),Z1273,Z1273⟩,⟨Z2314,(R (R (R Z5811 u38 38) u102 102) u112 112),Z2314,Z2314⟩,⟨Z3186,(R (R Z6779 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z633 15),(R Z4364 u124 124),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1396,Z5207,Z1396,Z1396⟩,⟨Z2541,Z6080,Z2541,Z2541⟩,⟨Z3327,(R (R Z7086 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R (R Z7310 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z875,(R (R Z4749 u76 76) u124 124),Z875,Z875⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5414 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2790,Z6348,Z2790,Z2790⟩⟩,⟨⟨Z268,Z3854,(R (R Z7527 u24 24) u88 88),Z268⟩,⟨Z1081,(R Z4924 u76 76),Z1081,Z1081⟩,⟨Z2040,(R (R Z5648 u112 112) u124 124),Z2040,Z2040⟩,⟨Z2978,Z6558,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),Z4138,Z7766,(R u65 Z440 65)⟩,⟨Z1295,Z5085,Z1295,Z1295⟩,⟨Z2358,(R (R Z5860 u107 107) u124 124),Z2358,Z2358⟩,⟨Z3217,Z6819,Z3217,Z3217⟩⟩,⟨⟨Z680,Z4458,Z680,Z680⟩,⟨Z1412,(R Z5254 u112 112),Z1412,Z1412⟩,⟨(R Z2593 u82 82),(R Z6128 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3412,Z7133,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3696,(R Z7350 u94 94),(R u65 Z118 65)⟩,⟨Z952,Z4781,Z952,Z952⟩,⟨Z1783,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1783,Z1783⟩,⟨(R u63 Z2826 63),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z297 u102 102),Z3883,(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z297 u102 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4968 u76 76) u96 96),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2128,(R Z5704 u112 112),Z2128,Z2128⟩,⟨(R u63 Z3031 63),Z6628,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z491,(R Z4184 u124 124),Z491,Z491⟩,⟨Z1318,(R Z5125 u124 124),Z1318,Z1318⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5968,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z6910 u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z712,(R (R (R Z4520 u38 38) u96 96) u102 102),Z712,Z712⟩,⟨Z1468,Z5289,Z1468,Z1468⟩,⟨Z2645,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2645,Z2645⟩,⟨Z3467,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3533,(R (R Z7240 u82 82) u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R (R Z4610 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1509,(R (R Z5354 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2706 49),(R Z6230 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3760,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u100 Z177 100)⟩,⟨(R Z992 u24 24),(R Z4858 u96 96),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1885,(R (R Z5556 u38 38) u102 102),Z1885,Z1885⟩,⟨Z2896,Z6416,Z2896,Z2896⟩⟩,⟨⟨Z354,(R Z4044 u124 124),(R Z7633 u94 94),Z354⟩,⟨Z1242,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z1242,Z1242⟩,⟨(R u106 Z2187 106),(R (R Z5793 u38 38) u102 102),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3152 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z579,(R (R Z4279 u38 38) u102 102),Z579,Z579⟩,⟨Z1377,(R (R Z5164 u38 38) u102 102),Z1377,Z1377⟩,⟨(R u113 Z2528 113),Z6044,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),Z7032,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R (R Z7277 u82 82) u104 104),Z35⟩,⟨(R u15 Z766 15),(R (R Z4716 u112 112) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5386 u38 38) u102 102) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2753,(R (R Z6294 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u65 Z226 65)⟩,⟨Z1052,(R Z4903 u124 124),Z1052,Z1052⟩,⟨Z1989,(R Z5607 u96 96),Z1989,Z1989⟩,⟨(R u113 Z2940 113),Z6486,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4108 u76 76) u112 112),(R Z7696 u94 94),(R (R Z404 u88 88) u104 104)⟩,⟨Z1282,(R Z5062 u96 96),Z1282,Z1282⟩,⟨Z2329,(R (R Z5815 u38 38) u102 102),Z2329,Z2329⟩,⟨Z3196,(R (R (R Z6795 u24 24) u88 88) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4388 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1400,(R Z5224 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2545 49),Z6098,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3353,(R (R Z7093 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R (R Z7316 u24 24) u88 88),Z88⟩,⟨Z888,Z4754,Z888,Z888⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5422 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2800 u102 102),(R (R Z6356 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3863,(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z272 u38 38)⟩,⟨Z1085,(R Z4938 u76 76),Z1085,Z1085⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5659 u96 96) u112 112),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u106 Z2997 106),(R Z6576 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4146 u96 96),Z7793,(R u65 Z449 65)⟩,⟨Z1299,(R (R Z5093 u38 38) u102 102),Z1299,Z1299⟩,⟨(R (R Z2374 u38 38) u42 42),Z5882,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R Z3226 u94 94),(R (R Z6832 u94 94) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z689,(R (R Z4480 u38 38) u102 102),Z689,Z689⟩,⟨(R (R Z1441 u76 76) u96 96),(R (R Z5264 u96 96) u112 112),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u49 Z2597 49),Z6140,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z7176 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,Z7375,(R u65 Z129 65)⟩,⟨Z964,(R (R Z4790 u38 38) u102 102),Z964,Z964⟩,⟨(R u100 Z1797 100),(R Z5521 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u127 Z2841 127),(R (R Z6380 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3974 u76 76),(R (R Z7554 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1129,(R Z4976 u76 76),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3062 127),(R Z6652 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4206,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5134 u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2477 u44 44),Z5978,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3256 127),Z6942,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4538 u96 96) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1491,(R (R Z5318 u38 38) u102 102),Z1491,Z1491⟩,⟨Z2665,(R Z6188 u82 82),Z2665,Z2665⟩,⟨Z3493,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,(R (R Z7246 u82 82) u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z753 79),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1513,(R Z5361 u124 124),Z1513,Z1513⟩,⟨(R u49 Z2719 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3764,(R (R Z7498 u24 24) u88 88),(R u100 Z186 100)⟩,⟨Z1016,(R (R (R Z4872 u38 38) u102 102) u112 112),Z1016,Z1016⟩,⟨Z1911,Z5563,Z1911,Z1911⟩,⟨(R (R Z2909 u88 88) u104 104),Z6428,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z366,(R Z4058 u76 76),(R Z7642 u94 94),Z366⟩,⟨Z1259,(R (R Z5034 u76 76) u124 124),Z1259,Z1259⟩,⟨(R Z2211 u44 44),(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3163 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4298 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1387,(R (R Z5188 u112 112) u124 124),Z1387,Z1387⟩,⟨(R u113 Z2532 113),Z6054,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7046 u82 82) u104 104),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R Z7291 u82 82),(R u1 Z39 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4732 u124 124),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1627 u24 24),(R Z5393 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2775,(R Z6306 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u65 Z237 65)⟩,⟨Z1063,(R (R (R Z4912 u38 38) u76 76) u102 102),Z1063,Z1063⟩,⟨Z2015,(R (R (R Z5621 u38 38) u102 102) u112 112),Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R Z6500 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4118 u76 76),(R (R Z7717 u94 94) u104 104),(R u1 Z411 1)⟩,⟨Z1287,Z5072,Z1287,Z1287⟩,⟨Z2342,(R (R Z5833 u112 112) u124 124),Z2342,Z2342⟩,⟨Z3200,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),Z4410,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1404,Z5232,Z1404,Z1404⟩,⟨(R u49 Z2549 49),Z6108,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z7107 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R Z7321 u94 94),(R u1 Z92 1)⟩,⟨Z934,(R Z4766 u124 124),Z934,Z934⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5450 u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R Z2804 u102 102),(R (R Z6361 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z281,Z3873,(R (R Z7538 u24 24) u88 88),Z281⟩,⟨Z1095,(R (R Z4948 u76 76) u112 112),Z1095,Z1095⟩,⟨Z2099,(R (R Z5672 u38 38) u102 102),Z2099,Z2099⟩,⟨Z3009,Z6588,Z3009,Z3009⟩⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,⟨Z1303,Z5107,Z1303,Z1303⟩,⟨(R u106 Z2393 106),(R (R Z5898 u24 24) u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3233 63),(R Z6838 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z693,(R Z4500 u112 112),Z693,Z693⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R Z5277 u38 38) u102 102),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2622 113),Z6164,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3439,(R Z7185 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z146,Z3722,(R (R (R Z7400 u24 24) u88 88) u94 94),Z146⟩,⟨Z969,(R Z4815 u96 96),Z969,Z969⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5529,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2850 127),(R (R Z6389 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3998,(R (R Z7564 u24 24) u88 88),(R u15 Z320 15)⟩,⟨(R Z1154 u24 24),(R Z4983 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2170 106),(R (R Z5730 u96 96) u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3086,Z6700,Z3086,Z3086⟩⟩,⟨⟨Z512,(R (R Z4218 u38 38) u102 102),Z512,Z512⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z5139 u38 38) u96 96) u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2510 49),Z5994,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4546 u96 96) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1495 u94 94),Z5328,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2672 u36 36),(R Z6196 u82 82),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3501,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R Z7255 u82 82),(R u65 Z26 65)⟩,⟨Z758,(R Z4634 u112 112),Z758,Z758⟩,⟨Z1517,(R (R Z5367 u96 96) u107 107),Z1517,Z1517⟩,⟨(R u113 Z2732 113),Z6256,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3773,(R (R Z7503 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R Z1020 u82 82),Z4878,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z1919 u102 102),(R Z5583 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2914 49),Z6446,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4078 u76 76) u96 96),Z7656,(R Z377 u24 24)⟩,⟨Z1265,(R (R Z5049 u76 76) u124 124),Z1265,Z1265⟩,⟨Z2300,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2300,Z2300⟩,⟨Z3175,Z6770,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z619 15),Z4310,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1392,(R Z5197 u96 96),Z1392,Z1392⟩,⟨(R u113 Z2536 113),Z6068,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,(R (R Z7082 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z7299,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4740 u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1631 u24 24),(R (R Z5404 u107 107) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2779 u38 38),Z6320,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z247,Z3842,(R (R Z7522 u24 24) u88 88),Z247⟩,⟨Z1072,(R (R Z4919 u76 76) u124 124),Z1072,Z1072⟩,⟨(R Z2028 u104 104),(R Z5630 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6530 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4126,(R Z7748 u104 104),(R u1 Z424 1)⟩,⟨Z1291,(R Z5077 u96 96),Z1291,Z1291⟩,⟨Z2347,(R (R Z5853 u107 107) u112 112),Z2347,Z2347⟩,⟨Z3209,(R (R Z6804 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z671,(R Z4426 u96 96),Z671,Z671⟩,⟨Z1408,(R (R Z5238 u38 38) u102 102),Z1408,Z1408⟩,⟨(R u113 Z2569 113),Z6118,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3394,(R Z7122 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R Z7343 u94 94),(R u1 Z104 1)⟩,⟨Z948,(R Z4773 u96 96),Z948,Z948⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R Z5473 u38 38) u102 102),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u63 Z2815 63),(R (R Z6368 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z290,Z3879,(R (R Z7544 u24 24) u88 88),Z290⟩,⟨(R Z1102 u24 24),(R Z4952 u76 76),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2108 u42 42),(R (R Z5677 u38 38) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3018,(R Z6604 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z482 u42 42),(R Z4174 u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1307,(R Z5116 u96 96),Z1307,Z1307⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5926 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,Z4510,Z697,Z697⟩,⟨Z1456,(R (R Z5282 u38 38) u102 102),Z1456,Z1456⟩,⟨(R u113 Z2633 113),(R Z6174 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z7198 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3739,(R (R Z7405 u24 24) u88 88),Z158⟩,⟨Z974,Z4825,Z974,Z974⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5538 u96 96) u112 112),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2860,(R (R Z6396 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4016 u38 38) u102 102),Z7577,(R u79 Z335 79)⟩,⟨(R Z1176 u88 88),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3097 u44 44),(R (R Z6717 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4248 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1363,(R (R Z5146 u96 96) u124 124),Z1363,Z1363⟩,⟨(R u49 Z2516 49),Z6022,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3264,(R (R Z6955 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4598 u38 38) u102 102) u107 107),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1501,(R Z5336 u112 112),Z1501,Z1501⟩,⟨(R u100 Z2683 100),(R Z6204 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3517,(R Z7226 u82 82),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37048 ok37048)
