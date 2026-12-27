import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 129753781469226) (lf 57349)) (node (lf 8486322021408760414342) (lf 8043618178033072422952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7315431437) (lf 122609640030244) (lf 7315431437) (lf 7315431437)) (node (lf 1957999) (lf 801717702841630732) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 774711499381112872) (lf 16375513176) (lf 11476770955)) (node (lf 131403384971431) (lf 136350985551916) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 891817741525762098) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 8117477196528920117260) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 7084306408210998558736) (lf 882808886963765308) (lf 14161207443)) (node (lf 66524816023607) (lf 131953878499386) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820701) (lf 1062964968028889170) (lf 6241820701) (lf 6241820701)) (node (lf 8658034801) (lf 9002893894868871446548) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 131948911951900) (lf 9003002015344788996178) (lf 270351)) (node (lf 1581121) (lf 115461539381256) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 846770192460890120) (lf 1892455) (lf 1892455)) (node (lf 3326251) (lf 1098981670956531748) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3244397) (lf 134152364916786) (lf 1204363)) (node (lf 15570641062) (lf 9150539916047970631720) (lf 15570641062) (lf 15570641062)) (node (lf 1843407) (lf 1004413778718703654) (lf 1843407) (lf 1843407)) (node (lf 1657395039200723052) (lf 93467883945996) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1946263557) (lf 1008900885470511148) (lf 8560136024794692288562) (lf 1946263557)) (node (lf 133602945163411) (lf 9150593962542034059310) (lf 133602945163411) (lf 133602945163411)) (node (lf 1761367) (lf 1004411581708681284) (lf 1761367) (lf 1761367)) (node (lf 66527500640313) (lf 828743699055018004) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 116558232961156) (lf 95667175669776) (lf 8707854098070271393852) (lf 116558232961156)) (node (lf 16711622825) (lf 8265105228598277226574) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695256) (lf 76968229961736) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3219847) (lf 828753594659684388) (lf 3219847) (lf 3219847))) (node (node (lf 1564815) (lf 13825064988) (lf 1564815) (lf 1564815)) (node (lf 680003) (lf 1004393985764278284) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 846774590507466760) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440955) (lf 1044946171204288548) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 120958896275516) (lf 4630814725)) (node (lf 129204361715851) (lf 864785690750517292) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953392339) (lf 1062954526829281322) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255332435) (lf 6936777489418304241676) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 12215148598) (lf 8560199075189475590194) (lf 9731956875)) (node (lf 64324987412501) (lf 12885426228) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900407449987498068) (lf 945864779774967878) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1153058410180968632) (lf 101165002326036) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101165808402580) (lf 8265105194513416765456) (lf 990899676335767620) (lf 101165808402580)) (node (lf 138001260044443) (lf 131955757547606) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 9932275720) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 12348489764) (lf 3178773) (lf 3178773))) (node (node (lf 352291) (lf 16643981340) (lf 352291) (lf 352291)) (node (lf 98531217821735768159698950) (lf 765693306889125908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803241) (lf 1098981670956531720) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211591) (lf 97867675353126) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 1008895936393117712) (lf 127556637229126) (lf 13356032135)) (node (lf 59926403915789) (lf 9150449846254446313516) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972369429) (lf 14966931530) (lf 48933972369429) (lf 48933972369429)) (node (lf 13724918087124272316468) (lf 9002857861673805905932) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1224996691971768328) (lf 1080987066810892384) (lf 8707709980683172020280) (lf 1224996691971768328)) (node (lf 101717107957911) (lf 16643981364) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 111057050468426) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 7748434233061047418900) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 1008898681950502940) (lf 8707854103567829532742) (lf 14698111115)) (node (lf 33538661785629) (lf 105014769303560) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852597349) (lf 5905874952) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 945853783786012708) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952419553314) (lf 8264925063722461151272) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291233317385788735498) (lf 105014769303588) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 1044950569250865160) (lf 16846250155) (lf 16846250155)) (node (lf 3195219) (lf 7748515307749944885286) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 548869) (lf 3539297) (lf 8707709972986590625834) (lf 548869)) (node (lf 22542605918217) (lf 7896071247040891846696) (lf 22542605918217) (lf 22542605918217)) (node (lf 61028197556295) (lf 127550328922148) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 891789696731217932) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 981877088682983464) (lf 129757942218856) (lf 11476885643)) (node (lf 1071961176664260774) (lf 11677368366) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470319301) (lf 1044940128856637490) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 8117513225325939146764) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 8855193839290336739344) (lf 9002893916859104002108) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 8265096213702441074752) (lf 66524279119913) (lf 66524279119913)) (node (lf 15034196186) (lf 122610311200856) (lf 15034196186) (lf 15034196186)) (node (lf 8657969217) (lf 945837291514511380) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 1080966172666970140) (lf 1062970465587003480) (lf 1319067)) (node (lf 11806492703664705601568) (lf 6376062984) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 11945787400) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 107758045659172) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3482023) (lf 111063023042616) (lf 1597587)) (node (lf 32438747504683) (lf 117659019165736) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974497) (lf 1004423674323501094) (lf 1974497) (lf 1974497)) (node (lf 16175194349) (lf 101164465455116) (lf 16175194349) (lf 16175194349))) (node (node (lf 774698310208405636) (lf 11543273516) (lf 8117450195821876772914) (lf 774698310208405636)) (node (lf 1089971177395601554) (lf 864791188308672564) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 135804116164807) (lf 107758515585092) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 81369766330388) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838921751) (lf 9664102416) (lf 7453376426261984362564) (lf 5838921751)) (node (lf 67624059232283) (lf 131955220676686) (lf 67624059232283) (lf 67624059232283)) (node (lf 12987084341976450662432) (lf 828739301008310280) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326211) (lf 990883183660941348) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 1080980466318344220) (lf 4362346525) (lf 4362346525)) (node (lf 1728707) (lf 882782499154460684) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860028456) (lf 945853783786012680) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375425) (lf 1044950569250865188) (lf 3375425) (lf 3375425)))) (node (node (node (lf 107762072780933) (lf 3359103) (lf 108864805060676) (lf 107762072780933)) (node (lf 8633859947400709554314) (lf 1080958476085526572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410819158163) (lf 12819300408) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 8117369110137863028748) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 12886237248) (lf 8560235103986494619698) (lf 11745222795)) (node (lf 64325255864357) (lf 1008922871206674484) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 122608834773062) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 111060607123476) (lf 16846315739) (lf 16846315739))) (node (node (lf 12349341846) (lf 119856431841296) (lf 8560280149878373056580) (lf 12349341846)) (node (lf 9224227824150619963546) (lf 131956025983066) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 81369766199304) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 13556596772) (lf 3326229) (lf 3326229))) (node (node (lf 1466531) (lf 7084324435803647606824) (lf 1466531) (lf 1466531)) (node (lf 14430036103) (lf 882786897200971796) (lf 14430036103) (lf 14430036103)) (node (lf 1925227) (lf 107758045659144) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 108862791794726) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061023700435124228) (lf 13087408144) (lf 120959835799626) (lf 9740061023700435124228)) (node (lf 130304812884139) (lf 7896161321232462676012) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327135158341) (lf 778328) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087123332661300) (lf 882782498684698636) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1204243) (lf 16107724912) (lf 882806687940509752) (lf 1204243)) (node (lf 100617327796375) (lf 8855401025763917086774) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 1044946171204460618) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 9002812830075578630164) (lf 2105535) (lf 2105535))) (node (node (lf 33537050976269) (lf 864785690750451740) (lf 9003074066341757288518) (lf 33537050976269)) (node (lf 12886450362) (lf 1826824) (lf 12886450362) (lf 12886450362)) (node (lf 7315693637) (lf 134148203511816) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 1098976173398310948) (lf 3309861) (lf 3309861))) (node (node (lf 96218610196615) (lf 864783491727261736) (lf 96218610196615) (lf 96218610196615)) (node (lf 981897982089117834) (lf 1826852) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584194667) (lf 129749620555784) (lf 7584194667) (lf 7584194667)) (node (lf 3342675) (lf 8560280133385698639910) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3260771) (lf 107764085456946) (lf 1106053)) (node (lf 57727112241161) (lf 7822347321140702724136) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 1004396186532397094) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943823) (lf 990868890009763852) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 1116985074618228776) (lf 7231952437086679138354) (lf 1155085)) (node (lf 32439284441139) (lf 8265006131814288850990) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510330671253) (lf 882806688410271800) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 1062926485121859596) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 774698304234946576) (lf 8560199080687033729084) (lf 46732801187861)) (node (lf 12953526455) (lf 117660629778496) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 134153237332056) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 990873288056700948) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 954868679756480540) (lf 1099008059235991640) (lf 1826977)) (node (lf 869299194305118368) (lf 122610311200776) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040911047) (lf 13288128520) (lf 16040911047) (lf 16040911047)) (node (lf 3309875) (lf 1098986069003108388) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409359877) (lf 3277173) (lf 127555697705016) (lf 1409359877)) (node (lf 90068884532266470469812234) (lf 9150593959243499175976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 12819185706) (lf 1728595) (lf 1728595)) (node (lf 17248952557) (lf 111060070252556) (lf 17248952557) (lf 17248952557))) (node (node (lf 94567463469188) (lf 11678277678) (lf 891810588660383794) (lf 94567463469188)) (node (lf 31339638579237) (lf 1080966172666970164) (lf 31339638579237) (lf 31339638579237)) (node (lf 999917328870719638) (lf 1044942878508122180) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283577) (lf 7231871355800711905300) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1761431) (lf 105562780467216) (lf 7748542345840383574084) (lf 1761431)) (node (lf 103916399648923) (lf 123159530176596) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 909804095508938760) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 801734195516096548) (lf 3293449) (lf 3293449))) (node (node (lf 6510092321) (lf 1008923970718318620) (lf 6510092321) (lf 6510092321)) (node (lf 14295801989) (lf 76972190007308) (lf 14295801989) (lf 14295801989)) (node (lf 136904835915945) (lf 1062947375842476040) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522881) (lf 129749620555812) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 756694357259911184) (lf 120959433146436) (lf 2617319431)) (node (lf 33538124898341) (lf 9150404810258172526636) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043744303020015894674) (lf 13154902084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 8560117989505461846028) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 13825761358) (lf 1098976173398622258) (lf 13892968591)) (node (lf 64325524299797) (lf 1008923970718318644) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 1044943978019749958) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 127553281785876) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378251) (lf 136349106503696) (lf 9003056050843736145988) (lf 1946378251)) (node (lf 35738222026797) (lf 136354475212896) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 91262015537160) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 15570108452) (lf 3473693) (lf 3473693))) (node (node (lf 88253503491431971867082756) (lf 8264916056523206393896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15637995717) (lf 1004413777510744084) (lf 15637995717) (lf 15637995717)) (node (lf 7181262891) (lf 909835981346619400) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 127554489745446) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1138699) (lf 113260637044764) (lf 14093582418) (lf 1138699)) (node (lf 129754989961386) (lf 8265105209906579554348) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672078421) (lf 15570108511) (lf 64327672078421) (lf 64327672078421)) (node (lf 136355885498596) (lf 7453376395475658784780) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5570256915) (lf 864770297587531792) (lf 8707773031077955321912) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 131953610063926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321755) (lf 1099000918181838922) (lf 6510321755) (lf 6510321755)) (node (lf 2056383) (lf 8117414150532183326740) (lf 2056383) (lf 2056383))) (node (node (lf 85835946946058649289785356) (lf 1080959575597105180) (lf 1062960569982320714) (lf 85835946946058649289785356)) (node (lf 532543) (lf 122608163454984) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 882796790993436680) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 1044936275599491108) (lf 3309863) (lf 3309863))) (node (node (lf 127004935774343) (lf 981877083783725096) (lf 127004935774343) (lf 127004935774343)) (node (lf 6241738821) (lf 107764957872164) (lf 6241738821) (lf 6241738821)) (node (lf 132507057873069) (lf 1062977062656868360) (lf 132507057873069) (lf 132507057873069)) (node (lf 3277145) (lf 101166478721066) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 11946098738) (lf 1597573)) (node (lf 57728185999369) (lf 7896161319033439420456) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040714439) (lf 1004406082137194534) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 6272640659568023879692) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140957189) (lf 13087604776) (lf 7231970451485188653106) (lf 1140957189)) (node (lf 92487031301390908245950482) (lf 116559910174766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990909030104334484) (lf 1044936275599810616) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 70926621122649) (lf 9003001976861882023948) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 83418980840616371454885892) (lf 8264916043329066860560) (lf 990895278289256508) (lf 83418980840616371454885892)) (node (lf 16711622839) (lf 131954281152576) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 1062977062656868447) (lf 1827035) (lf 1827035)) (node (lf 1157561459784024256) (lf 9003001981259928535060) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1826971) (lf 12885426204) (lf 9003074085033454960744) (lf 1826971)) (node (lf 1153027620231119008) (lf 129755190755336) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 14764703752) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 1062958370958917668) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 108864268189756) (lf 2483134469)) (node (lf 102815948431499) (lf 136350717116456) (lf 102815948431499) (lf 102815948431499)) (node (lf 102157552558725185994768402) (lf 882798991828877354) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986913395) (lf 127552744914956) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973575) (lf 426019) (lf 9002902918560800620594) (lf 1140973575)) (node (lf 33538661834773) (lf 963875879145439284) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348821) (lf 1099000917779185732) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445854497302812360888) (lf 93468420816916) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 7896161305839299887120) (lf 945863679793578052) (lf 14429642887)) (node (lf 138001394393243) (lf 9150566962934502342742) (lf 138001394393243) (lf 138001394393243)) (node (lf 843811) (lf 1044912086343319560) (lf 843811) (lf 843811)) (node (lf 3457297) (lf 1044928579017981988) (lf 3457297) (lf 3457297))) (node (node (lf 12953329809) (lf 14630469660) (lf 12953329809) (lf 12953329809)) (node (lf 12027736550504854511682) (lf 1062972117002059788) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016101) (lf 103359999082504) (lf 16712016101) (lf 16712016101)) (node (lf 3260741) (lf 1098999263142838308) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 927831143100301328) (lf 111063962566726) (lf 11208351879)) (node (lf 59927477723179) (lf 102266124582956) (lf 59927477723179) (lf 59927477723179)) (node (lf 1744981) (lf 13288333382) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 7305757406889440149516) (lf 2007157) (lf 2007157))) (node (node (lf 18143082815497) (lf 14228676692) (lf 9003056040948131495986) (lf 18143082815497)) (node (lf 31339772796967) (lf 1080983764853276724) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 1098987173548294214) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 6936777493816350752788) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 864783491727163420) (lf 9002920943954426413126) (lf 6107389979)) (node (lf 33539064438813) (lf 81370235961352) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990819) (lf 101158828146696) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 846774590507466788) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414894044026257412) (lf 783718697629237288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663051) (lf 1004423673115541524) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 990902974870536200) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 8560118003799113007142) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885902347) (lf 1335324) (lf 134154512400466) (lf 2885902347)) (node (lf 1433647) (lf 8855446056262632734764) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 15839518828) (lf 64327403610133) (lf 64327403610133)) (node (lf 136355885383892) (lf 8707754992490189996044) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 10403094675) (lf 1116971880478375952) (lf 8707908139066776682552) (lf 10403094675)) (node (lf 35737953558581) (lf 105565599039546) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869853) (lf 990907373118521426) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 7748515297854340235284) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 116553870114844) (lf 9003074068540780544074) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 108858027065352) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 1062940778772611080) (lf 16443613413) (lf 16443613413)) (node (lf 3162411) (lf 103359999082532) (lf 3162411) (lf 3162411))) (node (node (lf 127005875298439) (lf 7084369471799921393704) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241738765) (lf 122608834625572) (lf 6241738765) (lf 6241738765)) (node (lf 1080994218402152620) (lf 81373255860236) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3539291) (lf 111062083518506) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3473761) (lf 801734198066298922) (lf 90117)) (node (lf 8486322024707295297670) (lf 102265856147496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628045) (lf 12818513956) (lf 7315628045) (lf 7315628045)) (node (lf 7584211023) (lf 828739301008506892) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624254603) (lf 92369915904040) (lf 127558113624156) (lf 13624254603)) (node (lf 131403384971407) (lf 954858784151732270) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510330785989) (lf 1004411580500721714) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130803) (lf 8707773006888699510796) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 7822176171160722800656) (lf 8117450201319434911804) (lf 12013756563)) (node (lf 66524279136297) (lf 136351925076026) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890978005) (lf 1098993770618060882) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034785) (lf 9002902902068126203924) (lf 8658034785) (lf 8658034785))) (node (node (lf 221199) (lf 426012) (lf 8707908153360427843666) (lf 221199)) (node (lf 11806208975238779568160) (lf 115455096930312) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 882798990016725000) (lf 7047274567) (lf 7047274567)) (node (lf 3522861) (lf 891820483057057828) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3285391) (lf 103366441533496) (lf 1335435)) (node (lf 127555698237606) (lf 116559507521576) (lf 127555698237606) (lf 127555698237606)) (node (lf 1974479) (lf 1004418176765280294) (lf 1974479) (lf 1974479)) (node (lf 1657395039200723048) (lf 6936741460621285212172) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3020136461) (lf 1008900880973979692) (lf 9002857882564526833714) (lf 3020136461)) (node (lf 133603213598867) (lf 123156980039726) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587207) (lf 909834883244310596) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 846758097832935444) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1237015) (lf 954842291477315600) (lf 9003002003250161090620) (lf 1237015)) (node (lf 1116998273120780456) (lf 9150548944137946316878) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 12986944728738600517664) (lf 747674506507681800) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260675) (lf 846767993437601828) (lf 3260675) (lf 3260675))) (node (node (lf 1826959) (lf 963886874261880860) (lf 1826959) (lf 1826959)) (node (lf 1614019) (lf 12818939916) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 882803388063301640) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522875) (lf 1062960569982205988) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 127555966140476) (lf 10000375941)) (node (lf 129205167022219) (lf 954857684640104492) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605092925651) (lf 1098983323848310826) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 7305712370893166362636) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 13087719478) (lf 9002920932959310135346) (lf 9731956871)) (node (lf 33538930286629) (lf 954876376337989684) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549291054346977364) (lf 1004418178912763974) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056315) (lf 103364025614356) (lf 2056315) (lf 2056315))) (node (node (lf 10738647188) (lf 9150548910053085855760) (lf 1044942872669519940) (lf 10738647188)) (node (lf 7010609527555859234970) (lf 136353804124246) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 801722100888010760) (lf 1990885) (lf 1990885)) (node (lf 3195157) (lf 12616957988) (lf 3195157) (lf 3195157))) (node (node (lf 417827) (lf 6420241649148895789096) (lf 417827) (lf 417827)) (node (lf 14430101703) (lf 9932890132) (lf 14430101703) (lf 14430101703)) (node (lf 16175145129) (lf 891820483057057800) (lf 16175145129) (lf 16175145129)) (node (lf 3227975) (lf 101166210285606) (lf 3227975) (lf 3227975)))) (node (node (node (lf 891803995751956615) (lf 1080953530431176720) (lf 129755660517446) (lf 891803995751956615)) (node (lf 59927477723149) (lf 105564659515436) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995625029) (lf 14094426194) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272185396) (lf 7305793435686459179020) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 9731956877) (lf 15033720928) (lf 9002857885863061717048) (lf 9731956877)) (node (lf 135802102669491) (lf 7822284278442500816950) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855771) (lf 122609103208522) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 801722103438393364) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 1116985074618007580) (lf 9003002008747719229510) (lf 14698373275)) (node (lf 11658630518499585720364) (lf 122606955347976) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 7047258181) (lf 120952453365768) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 97862440861732) (lf 3195173) (lf 3195173))) (node (node (lf 88859811084653856798556166) (lf 9150368779262130241576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 516132) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 1098993765584617480) (lf 15772246187) (lf 15772246187)) (node (lf 3227987) (lf 9002893904764476096550) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 90119) (lf 3162467) (lf 8560181056392919564330) (lf 90119)) (node (lf 57727112241189) (lf 8265006128515753967656) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322920488879339946054) (lf 129749620613156) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194343) (lf 909804095509135372) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 1008898686447255592) (lf 134155988795496) (lf 13624369291)) (node (lf 1071961176664260750) (lf 8855256906177794457646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 117112149942421) (lf 1062954527366152242) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 8707809035685718540300) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 9150341744470226436112) (lf 8117459208518689669180) (lf 1220629)) (node (lf 66524816023593) (lf 9150539929242110165056) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832845012) (lf 127556167467096) (lf 14832845012) (lf 14832845012)) (node (lf 8657838145) (lf 8117513229723985657876) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 1116994970222805020) (lf 1098999263142838360) (lf 1319063)) (node (lf 11806492703664705568800) (lf 14965997576) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 12348489736) (lf 16577798375) (lf 16577798375)) (node (lf 3522863) (lf 990899676335603748) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 115461069619256) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 9150566937645734903848) (lf 58827026571307) (lf 58827026571307)) (node (lf 1843345) (lf 1044926379995160614) (lf 1843345) (lf 1843345)) (node (lf 16175194345) (lf 103363488743436) (lf 16175194345) (lf 16175194345))) (node (node (lf 79174300680324) (lf 927848737299611694) (lf 9002893911361545863218) (lf 79174300680324)) (node (lf 1089973376418857106) (lf 12214255668) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 118211661586583) (lf 122608700555332) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554745) (lf 1044916484390027284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237139) (lf 100065222246416) (lf 8117459212916736180292) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 8265105231896812109908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821469) (lf 846753699786227720) (lf 17248821469) (lf 17248821469)) (node (lf 3350935) (lf 1044926379994693668) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 1117009263874179100) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 1004410478438940684) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 97862440861704) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440961) (lf 1098993765584617508) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3383707) (lf 111063828348996) (lf 1105927)) (node (lf 8633913990596238000266) (lf 11543150636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410953375891) (lf 12819333180) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 9002812825677532119052) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 13087801408) (lf 9002956961756329164850) (lf 13892706443)) (node (lf 64325255864341) (lf 1080980466318344244) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 990900776048754758) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 115458653700116) (lf 16846315707) (lf 16846315707))) (node (node (lf 12349341844) (lf 9150593946049359642640) (lf 8707854102468317904964) (lf 12349341844)) (node (lf 9224227823600260169882) (lf 136354072559706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1044916484389896200) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 14093533220) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 7600833269868454576168) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777927) (lf 891794096455729172) (lf 15503777927) (lf 15503777927)) (node (lf 8255283307) (lf 990899676335603720) (lf 8255283307) (lf 8255283307)) (node (lf 3162443) (lf 115459861659686) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188972292462395396) (lf 92369915805724) (lf 127556905664586) (lf 1188972292462395396)) (node (lf 130303739125901) (lf 8265096202707324796972) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 1826904) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 8117450174931155845132) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1543675923) (lf 16644333688) (lf 8117450199120411656248) (lf 1543675923)) (node (lf 135801968418983) (lf 9150548930943806783542) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 1062960575552520266) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 8560117993903508357140) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 1008900880973791260) (lf 8707809069770579001418) (lf 51129237020685)) (node (lf 105565801365676) (lf 105015306240008) (lf 105565801365676) (lf 105565801365676)) (node (lf 7315693605) (lf 11140382728) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 846777889042399268) (lf 3326245) (lf 3326245))) (node (node (lf 127005338443943) (lf 927833887449972776) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 105015306240036) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584194661) (lf 1044956066809085960) (lf 7584194661) (lf 7584194661)) (node (lf 3424599) (lf 9003001991155533185062) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3309923) (lf 108863597101106) (lf 1138821)) (node (lf 31338833158153) (lf 8265069178910537269288) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893198023) (lf 12819152934) (lf 13893198023) (lf 13893198023)) (node (lf 16040943791) (lf 1044912086343516172) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944059559947) (lf 11274616867) (lf 8560118010396182773810) (lf 15944059559947)) (node (lf 30240126951443) (lf 105564793733166) (lf 30240126951443) (lf 30240126951443)) (node (lf 134705007206549) (lf 909828286174543928) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577650871) (lf 1098955282677694476) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 7084324422609508073488) (lf 8707773033276978577468) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 119859653066816) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 1044956066809110620) (lf 778327) (lf 778327)) (node (lf 17248952545) (lf 1044916484390453268) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 963875879145439260) (lf 8707908158857985982556) (lf 1269911)) (node (lf 1153027620231151800) (lf 127550328659976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 13556596744) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 909835981346619428) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3309941) (lf 129754720993336) (lf 2483101701)) (node (lf 102816082665643) (lf 123156577386536) (lf 102816082665643) (lf 102816082665643)) (node (lf 63228026216531) (lf 11409285162) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952553) (lf 115458116829196) (lf 17248952553) (lf 17248952553))) (node (node (lf 94567664820356) (lf 11677491246) (lf 8117459203021131530290) (lf 94567664820356)) (node (lf 31339638579221) (lf 12482723892) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951382) (lf 1044942872669577284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 7748380189865518874644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159251) (lf 7896134284241535614992) (lf 909834882774548548) (lf 12282159251)) (node (lf 138001394393267) (lf 131955623329876) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 945832893064773640) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 846770192460890148) (lf 3326217) (lf 3326217))) (node (node (lf 1319057) (lf 1080981565829988380) (lf 1319057) (lf 1319057)) (node (lf 15369543813) (lf 122604942458892) (lf 15369543813) (lf 15369543813)) (node (lf 15638257833) (lf 1098976173398310920) (lf 15638257833) (lf 15638257833)) (node (lf 3547567) (lf 134148203937828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 774708755769425936) (lf 127556503011396) (lf 4764803079)) (node (lf 24741897609229) (lf 100067101294636) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929188018558074372242) (lf 13154115652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 8707691942095406694412) (lf 16846315699) (lf 16846315699))) (node (node (lf 7600842263877932630150) (lf 13826023502) (lf 8560280139982768406578) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 1080981565829988404) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 1044943972181205062) (lf 121510733439179) (lf 121510733439179)) (node (lf 1130536563082215610) (lf 129752305074196) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 3959660571) (lf 774711497837576220) (lf 9003074065242245660740) (lf 3959660571)) (node (lf 35738222026781) (lf 136355548954736) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 93461307228168) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 15838576676) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044227608610) (lf 8855211866882985787432) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1908935) (lf 945837291984273428) (lf 1908935) (lf 1908935)) (node (lf 16040960235) (lf 1062958370958917640) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 129753513033766) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1812045835) (lf 123151745048604) (lf 120960372670546) (lf 1812045835)) (node (lf 129753983303820) (lf 9150548925446248644652) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133264076821) (lf 15571083368) (lf 51133264076821) (lf 51133264076821)) (node (lf 136355885498580) (lf 891789697939456012) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 5570453523) (lf 954842291477118992) (lf 945857082723811384) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 136351656640566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 115455096979538) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 8560136008302017871892) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 11677319196) (lf 1098989367538155594) (lf 85837127537679366701088780)) (node (lf 516155) (lf 107758515421192) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 909818389160312840) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 1098979471933243428) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360903) (lf 1008898681950601256) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315480645) (lf 107758515421220) (lf 7315480645) (lf 7315480645)) (node (lf 132507057823917) (lf 1099005860212703240) (lf 132507057823917) (lf 132507057823917)) (node (lf 3342681) (lf 103365502009386) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138823) (lf 3260777) (lf 120958225186866) (lf 1138823)) (node (lf 10920940896786378440740) (lf 8043735271623384268840) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 13893165199) (lf 1004410480183771174) (lf 13893165199) (lf 13893165199)) (node (lf 8855513644349823500462) (lf 91268860657676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 819749701120606252) (lf 7453331380370105925682) (lf 24740957921293)) (node (lf 92487031319405306755432466) (lf 8855401021365870575662) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1098999269653364884) (lf 990896933999181884) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528306077785) (lf 8707908114877520871436) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182981059645553156100) (lf 9150359758868735950864) (lf 1044938474623008828) (lf 10182981059645553156100)) (node (lf 12953526441) (lf 136352327729216) (lf 12953526441) (lf 12953526441)) (node (lf 1827031) (lf 1099005865245966440) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 9003056024455457079316) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 954876376337989660) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 129749620613128) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 15570108424) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211577) (lf 1098987168514752548) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 111063291478076) (lf 4630618117)) (node (lf 129205167038635) (lf 95669054717996) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 891806191083634730) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255348851) (lf 129751768203276) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154255887) (lf 1335348) (lf 7748542335944778924082) (lf 3154255887)) (node (lf 64325524299827) (lf 981890277923356724) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426882133) (lf 909835982755938374) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315284664) (lf 6567806583544469602324) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429905047) (lf 8265096187314162008080) (lf 8117513256112264724548) (lf 14429905047)) (node (lf 102816351084699) (lf 119861129461846) (lf 102816351084699) (lf 102816351084699)) (node (lf 942115) (lf 1062926485121237000) (lf 942115) (lf 942115)) (node (lf 3490065) (lf 1062942977795899428) (lf 3490065) (lf 3490065))) (node (node (lf 15101075617) (lf 1080987063388209180) (lf 15101075617) (lf 15101075617)) (node (lf 12027664488512300269574) (lf 1099000914021089292) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899561) (lf 990895278289027080) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293509) (lf 1062977062656868388) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 954852740864573456) (lf 115462009143366) (lf 13355835527)) (node (lf 59926403964941) (lf 7896071249239915102252) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133264076883) (lf 14966898758) (lf 51133264076883) (lf 51133264076883)) (node (lf 64329148440629) (lf 846753701665669132) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1224988445433233416) (lf 14362894422) (lf 7231970454783723536440) (lf 1224988445433233416)) (node (lf 93696104730989123407855638) (lf 1080987063388209204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 1099000917913403462) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 7231925398996240449556) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 927833887449874460) (lf 990900775847395398) (lf 12550627475)) (node (lf 35738221977645) (lf 12818087944) (lf 35738221977645) (lf 35738221977645)) (node (lf 8929278100447367282850) (lf 103358119837704) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 882803388063301668) (lf 3473695) (lf 3473695))) (node (node (lf 1368103) (lf 7084333443002902364200) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 1044916484390510612) (lf 6107553867) (lf 6107553867)) (node (lf 16040943819) (lf 1044946171204288520) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 7231970444888118886438) (lf 3490127) (lf 3490127)))) (node (node (node (lf 5033517067) (lf 1597468) (lf 14764703832) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 9150593961442522431532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045637) (lf 16376127604) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 9002902897670079692812) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 9663905808) (lf 9003074058645175894072) (lf 12013707411)) (node (lf 31339772813353) (lf 116560715481146) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 1004423677276291154) (lf 6510321749) (lf 6510321749)) (node (lf 1958079) (lf 882786896731209748) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 117653515960348) (lf 990907372917162066) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 122608834625544) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 1098969576328445960) (lf 15906676933) (lf 15906676933)) (node (lf 3195179) (lf 990895278289027108) (lf 3195179) (lf 3195179))) (node (node (lf 6715398561535624495238) (lf 9150404808059149271080) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7315480589) (lf 122609103093796) (lf 7315480589) (lf 7315480589)) (node (lf 131957302050988) (lf 747674506507878412) (lf 131957302050988) (lf 131957302050988)) (node (lf 3318163) (lf 11409227818) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 8117369126630537445418) (lf 155653)) (node (lf 1384489) (lf 7600923341861002149928) (lf 1384489) (lf 1384489)) (node (lf 1495254456089477132) (lf 6376063012) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7584210991) (lf 846753699786424332) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 837761900606865448) (lf 129757136912476) (lf 11476787339)) (node (lf 131403384938639) (lf 963865983540690990) (lf 131403384938639) (lf 131403384938639)) (node (lf 134705007206611) (lf 945860937054306354) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130791) (lf 9002920912068589207564) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 7895963147455695224848) (lf 8560172059089269456956) (lf 14161240211)) (node (lf 35737953542185) (lf 113262583201856) (lf 35737953542185) (lf 35737953542185)) (node (lf 123160135155924) (lf 1099000918718709842) (lf 123160135155924) (lf 123160135155924)) (node (lf 8658034753) (lf 8117477200926966628372) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 864793387331960860) (lf 9003056058540317540434) (lf 188431)) (node (lf 11806492703664705601592) (lf 122609640030216) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 1044928579017981960) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 909834881834975268) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1597579) (lf 3375473) (lf 107764488110136) (lf 1597579)) (node (lf 15570763945) (lf 8265105207707556298792) (lf 15570763945) (lf 15570763945)) (node (lf 1695889) (lf 122606687289382) (lf 1695889) (lf 1695889)) (node (lf 1657395039200706664) (lf 8707628891700623392780) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 95117487743115) (lf 11543085091) (lf 7305793456577180106802) (lf 95117487743115)) (node (lf 837769598262853778) (lf 131953073193006) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106488855) (lf 1004413780731969604) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950812216) (lf 882786895388770324) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691175955) (lf 963849490866274320) (lf 8707908141265799938108) (lf 3691175955)) (node (lf 1531963) (lf 8265123242996786741326) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537184) (lf 9395339272) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3285391) (lf 882796790993436708) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 981901273039798300) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630403) (lf 9396019212) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 891810587452260360) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277117) (lf 1098989367538040868) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13221601413) (lf 3342715) (lf 129754989428796) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 963864884029063212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118211795902611) (lf 1099000916034355242) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 7748434228663000907788) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 12483584058) (lf 945853784188928050) (lf 11745239183)) (node (lf 64325524332597) (lf 13825065012) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549304248956297302) (lf 108864469663814) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8255135803) (lf 107762072190996) (lf 8255135803) (lf 8255135803))) (node (node (lf 101165808402580) (lf 117657408552976) (lf 1062957271447437380) (lf 101165808402580)) (node (lf 9224227824150620029098) (lf 8855446081551400173658) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 882786895388639240) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 13153894436) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 774711498374479912) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 801722101760671764) (lf 13893165191) (lf 13893165191)) (node (lf 16712016041) (lf 909834881834975240) (lf 16712016041) (lf 16712016041)) (node (lf 3260743) (lf 103365233573926) (lf 3260743) (lf 3260743)))) (node (node (node (lf 22541129293829) (lf 9663963152) (lf 134153707094086) (lf 22541129293829)) (node (lf 11068532865973856010252) (lf 8265069181109560524844) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327672045651) (lf 14966997074) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434528969722038816768052) (lf 7453367388276404027404) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10805715085) (lf 15033983072) (lf 7453367412465659838520) (lf 10805715085)) (node (lf 101717107859607) (lf 9150449851752004452406) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 990902975072010314) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 8117369114535909539860) (lf 2105583) (lf 2105583))) (node (node (lf 981886983751221386) (lf 11274616860) (lf 8707908146763358076998) (lf 981886983751221386)) (node (lf 106115557187757) (lf 1564680) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047258149) (lf 127550328438792) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 990889780730806308) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120682653817520134) (lf 95668786282536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410416439435) (lf 1564708) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224444023324234301610) (lf 120952453791752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277139) (lf 9002956955159259398182) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155655) (lf 3195235) (lf 101167015591986) (lf 155655)) (node (lf 31338833174537) (lf 9150449844055423057960) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322848423038629232654) (lf 134153237332004) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194319) (lf 945832893064970252) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 1080956280485314600) (lf 134156257230956) (lf 13624500363)) (node (lf 1071961176664227982) (lf 100067235512366) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319253) (lf 1062947375842844722) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 9002956940865608237068) (lf 16577880247) (lf 16577880247))) (node (node (lf 29139004465171) (lf 92368640737296) (lf 909830484728037436) (lf 29139004465171)) (node (lf 11511308765289750364200) (lf 116561118134336) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15034196180) (lf 127550328922200) (lf 15034196180) (lf 15034196180)) (node (lf 17249018097) (lf 8560235087493820203028) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 12482723868) (lf 1062977062656868440) (lf 1319055)) (node (lf 106115557171361) (lf 120959097602056) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257863) (lf 12616957960) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 1044942872669356068) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3539313) (lf 12348751928) (lf 1089541)) (node (lf 90068884532267570048622626) (lf 119858042454056) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1974417) (lf 1062972118746890278) (lf 1974417) (lf 1974417)) (node (lf 141303419347177) (lf 107761535320076) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 774698310208405636) (lf 1116999921649516590) (lf 7453376416366379712562) (lf 774698310208405636)) (node (lf 8929061901273685835922) (lf 864793387331960884) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116066455) (lf 990899676537126980) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775456441) (lf 1098959680723779604) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237127) (lf 102264245534736) (lf 8707755023276515573828) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 117661971955796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304993) (lf 882782497342062600) (lf 15101304993) (lf 15101304993)) (node (lf 3178761) (lf 1062940778772611108) (lf 3178761) (lf 3178761))) (node (node (lf 4362346513) (lf 14227767324) (lf 4362346513) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 1004411577950584844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145191) (lf 990889780730806280) (lf 16175145191) (lf 16175145191)) (node (lf 3473729) (lf 120952453791780) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 115461874925636) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 7084369473998944649260) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 12617244732) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 7231952416195958210572) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 1008919577168183374) (lf 990889780731117618) (lf 11745222791)) (node (lf 33538661720085) (lf 14227767348) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626072694811) (lf 1004423676470984774) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846250203) (lf 9932832788) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 123154966773776) (lf 9003002007648207601732) (lf 1269787)) (node (lf 1548349) (lf 9150666047623862812768) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 1062930883167813640) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 720932) (lf 3391773) (lf 3391773))) (node (node (lf 29139809902597) (lf 7822194198753371848744) (lf 29139809902597) (lf 29139809902597)) (node (lf 8486466157489704943750) (lf 1004411578487455764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 1062957271447273480) (lf 7315742795) (lf 7315742795)) (node (lf 3244363) (lf 11140792358) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188972292932182022) (lf 94568939094044) (lf 129755928952906) (lf 1188972292932182022)) (node (lf 130304812884109) (lf 9150539918246993887276) (lf 130304812884109) (lf 130304812884109)) (node (lf 64327135158293) (lf 14967079004) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205973) (lf 8560172032700990390284) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 16644595832) (lf 8707746009480191049784) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 123157516910646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1062960569982378058) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 7231970434992514236436) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 1116987273641295900) (lf 9002956974950468698186) (lf 51131384569877)) (node (lf 12685099180) (lf 105015708942344) (lf 12685099180) (lf 12685099180)) (node (lf 7852564549) (lf 828753594659684360) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 882806686598234148) (lf 3162407) (lf 3162407))) (node (node (lf 100616656707719) (lf 954855485616848936) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 105015708942372) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584194605) (lf 1062970465587003400) (lf 7584194605) (lf 7584194605)) (node (lf 3178841) (lf 8707908129171172032550) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204357) (lf 3342691) (lf 111062620389426) (lf 1204357)) (node (lf 57728185999397) (lf 9150512894450206359592) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040714443) (lf 14966636582) (lf 16040714443) (lf 16040714443)) (node (lf 16040911055) (lf 1062926485121433612) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957195) (lf 11275624488) (lf 8707691962986127622194) (lf 1140957195)) (node (lf 63225610018867) (lf 8265069182209072152622) (lf 63225610018867) (lf 63225610018867)) (node (lf 134704470204565) (lf 101161445818424) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150697582724241866934) (lf 8560280119092047478796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981059645553156114) (lf 7600833256674315042832) (lf 9002920938456868274236) (lf 10182981059645553156114)) (node (lf 12416639145) (lf 8855446067257749012544) (lf 12416639145) (lf 12416639145)) (node (lf 778319) (lf 1062970465587028060) (lf 778319) (lf 778319)) (node (lf 17248952513) (lf 1098959680724205588) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 1008911876090232860) (lf 9003056064037875679324) (lf 1269903)) (node (lf 9445602264933595545760) (lf 127556167467016) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 14093533192) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 990900775847247908) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3342709) (lf 134152767569976) (lf 4630585349)) (node (lf 96218878664843) (lf 9150666016837537234984) (lf 96218878664843) (lf 96218878664843)) (node (lf 63227757748243) (lf 14966669354) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153054011731837160) (lf 9395961868) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 105564055535668) (lf 8560181060790966075442) (lf 1171471)) (node (lf 64325255864371) (lf 927847081589604404) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553853078) (lf 1062957271447494724) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 8560036929110215540756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642899) (lf 8265069165716397735952) (lf 8117477227315245695044) (lf 14429642899)) (node (lf 103916399583387) (lf 136353669906516) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 76971719622664) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 882798990016725028) (lf 3375377) (lf 3375377))) (node (node (lf 1581217) (lf 14362001436) (lf 1581217) (lf 1581217)) (node (lf 1026937276495052932) (lf 990868890211549196) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803301) (lf 1044936275599491080) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 1044956066809085988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617368583) (lf 819744752043212816) (lf 129755526299716) (lf 2617368583)) (node (lf 59926403964965) (lf 8264979109117012951084) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206032956583854226) (lf 14966882372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 9002839847275296391180) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187857) (lf 981901280086278228) (lf 8707854092572713254962) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 14362001460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139091) (lf 1062958370959122502) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 134150351650836) (lf 1056891) (lf 1056891))) (node (node (lf 6107144219) (lf 783718697226534940) (lf 909835982286176326) (lf 6107144219)) (node (lf 33539064504365) (lf 76972189384712) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925283) (lf 294920) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 16375513124) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 9150359772062875484200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1908933) (lf 81370236518420) (lf 1908933) (lf 1908933)) (node (lf 16846266603) (lf 945866977925742600) (lf 16846266603) (lf 16846266603)) (node (lf 3408207) (lf 134151559610406) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2885787659) (lf 123156241842204) (lf 127557442535506) (lf 2885787659)) (node (lf 1062952877763674252) (lf 117659287601196) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610181) (lf 15839256684) (lf 64327403610181) (lf 64327403610181)) (node (lf 1117027414004498644) (lf 8117459182130410602508) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 82814444134824463330082835) (lf 1008885487810871312) (lf 9002956965054864048184) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 8265006138411358617658) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 122609640079442) (lf 6241869909) (lf 6241869909)) (node (lf 2023647) (lf 9002857866071852417044) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 102258474123292) (lf 8707854105766852788298) (lf 85837127663781805736280084)) (node (lf 516151) (lf 122608700391432) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 990883183660941320) (lf 16443580645) (lf 16443580645)) (node (lf 3506473) (lf 882808885621522468) (lf 3506473) (lf 3506473))) (node (node (lf 127005875364007) (lf 1080956277062271016) (lf 127005875364007) (lf 127005875364007)) (node (lf 5033730061) (lf 108864469516324) (lf 5033730061) (lf 5033730061)) (node (lf 131957302051044) (lf 1099008059235991560) (lf 131957302051044) (lf 131957302051044)) (node (lf 3391835) (lf 107763548586026) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 127555295051826) (lf 1204359)) (node (lf 128105521160359) (lf 8265096200508301541416) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717255) (lf 1004411579695415334) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 6789149493632830849036) (lf 1974385) (lf 1974385))) (node (node (lf 1946296333) (lf 927836092177694764) (lf 846774592386596914) (lf 1946296333)) (node (lf 102816619585683) (lf 119858445107246) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098995421161226388) (lf 1098983325056270396) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528306077753) (lf 9932406804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14295408787) (lf 94567664025616) (lf 1098981670956761148) (lf 14295408787)) (node (lf 136902151184553) (lf 116562057658446) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827023) (lf 1099008064269221996) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 765703198936973348) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 963883575726948380) (lf 1564823) (lf 1564823)) (node (lf 581699) (lf 134153237331976) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 15838576648) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 111056580591652) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 115461338054716) (lf 2483200005)) (node (lf 129204227498123) (lf 819749693805723692) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438020455122562727954) (lf 909832139498405930) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 134149814779916) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 548916) (lf 909824987169898546) (lf 5301739535)) (node (lf 29140480991253) (lf 1008911876090232884) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769431) (lf 1004413780866187334) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 8560054943508725055508) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416376981) (lf 9150539902853831098384) (lf 8707809066472044118084) (lf 12416376981)) (node (lf 138001260109995) (lf 123159664394326) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 1098955282677071880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 1098971775351734308) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 15033171996) (lf 303139) (lf 303139)) (node (lf 12027736546106338197510) (lf 81370236092436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241449) (lf 1044938474622779400) (lf 15638241449) (lf 15638241449)) (node (lf 3342661) (lf 1099005860212703268) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 963859940119330832) (lf 13288276038) (lf 11208417415)) (node (lf 33538124849165) (lf 8265006130714777223212) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972369477) (lf 13557555274) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528305913909) (lf 8560136003903971360780) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1224996691971784716) (lf 14631067738) (lf 846777890921480248) (lf 1224996691971784716)) (node (lf 93696104730989123407757334) (lf 15033172020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139035) (lf 945866978798223434) (lf 138003542139035) (lf 138003542139035)) (node (lf 974959) (lf 7305712375291212873748) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 954855485616750620) (lf 1062958370959065158) (lf 14698111123)) (node (lf 35738221977629) (lf 6375637000) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 107756703219720) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 891810587452260388) (lf 3490079) (lf 3490079))) (node (node (lf 30239724216359) (lf 7600842277067709333544) (lf 30239724216359) (lf 30239724216359)) (node (lf 7181295691) (lf 1062930883168428052) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 1062960569982205960) (lf 16040943787) (lf 16040943787)) (node (lf 3539279) (lf 8560136018197622521894) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597722763) (lf 774711497837576227) (lf 15570108504) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 123156845821996) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995510293) (lf 16375513183) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 7748542315054057996300) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 6346436645261274316816) (lf 7453367414664683094076) (lf 14161191059)) (node (lf 66524279136309) (lf 9150548933142830039098) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767837) (lf 1044950575089516626) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445859000902036996286) (lf 8117450179329202356244) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 119852807651356) (lf 1044950569250914386) (lf 270363)) (node (lf 1564855) (lf 111057050353672) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 11408850952) (lf 16443547845) (lf 16443547845)) (node (lf 3244331) (lf 1044938474622779428) (lf 3244331) (lf 3244331))) (node (node (lf 8486322024707362447522) (lf 100066832859176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7315628101) (lf 115461539381284) (lf 7315628101) (lf 7315628101)) (node (lf 130307833233580) (lf 765688905285795852) (lf 130307833233580) (lf 130307833233580)) (node (lf 3375457) (lf 120957688315946) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 8560136020396645777450) (lf 286725)) (node (lf 31338833174565) (lf 7822284270745919422504) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 127556167467044) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 882782497342259212) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 963862690173468712) (lf 134155183489116) (lf 13624270987)) (node (lf 855780147877691534) (lf 1008901980485484590) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785941) (lf 105015306551346) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 945832893468000268) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 8264898028930557345808) (lf 8707746011679214305340) (lf 14161436819)) (node (lf 66524816023605) (lf 7896161332227578953792) (lf 66524816023605) (lf 66524816023605)) (node (lf 123160135155924) (lf 120952655151192) (lf 123160135155924) (lf 123160135155924)) (node (lf 8657969249) (lf 8707773011286746021908) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 1008908577555300380) (lf 1044956066809086040) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 12818513928) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 1062942977795899400) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 945863679390810148) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1335443) (lf 3457393) (lf 108863999754296) (lf 1335443)) (node (lf 1400875) (lf 9150548923247225389096) (lf 1400875) (lf 1400875)) (node (lf 16175079631) (lf 990883183862710310) (lf 16175079631) (lf 16175079631)) (node (lf 132507192107241) (lf 97865930522636) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95117487743109) (lf 11544059948) (lf 882803389405626418) (lf 95117487743109)) (node (lf 1089973376620322978) (lf 136351119769646) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 103367511432038389123694614) (lf 945863680263340100) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445145505848) (lf 891794094777729044) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838659603) (lf 1008885487811067920) (lf 9003056046445689634876) (lf 5838659603)) (node (lf 33539064487979) (lf 9150593980134220103758) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 801717702841434120) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 909818389160312868) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 1008922871206674460) (lf 2214830097) (lf 2214830097)) (node (lf 1663171) (lf 14966423564) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044840) (lf 909824986230177800) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3350935) (lf 115454627168292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3416479) (lf 134153036005436) (lf 13221666949)) (node (lf 8633913991695816810658) (lf 1008900880973856812) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361361107) (lf 12819251250) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 801717705391882252) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 13087752250) (lf 8117513246216660074546) (lf 13892722831)) (node (lf 31339638464533) (lf 963886874261880884) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549304248956297300) (lf 108858027212870) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 13946292525157864652858) (lf 108861583835156) (lf 13946292525157864652858) (lf 13946292525157864652858))) (node (node (lf 12349259924) (lf 8265123208911926280208) (lf 1098986069003272260) (lf 12349259924)) (node (lf 9224227824150620029082) (lf 123159932829786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 945837291111350280) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 13288128548) (lf 3293461) (lf 3293461))) (node (node (lf 1400995) (lf 6715389554328785485864) (lf 1400995) (lf 1400995)) (node (lf 15503909063) (lf 801722103908155412) (lf 15503909063) (lf 15503909063)) (node (lf 9150666052579048063144) (lf 945863679390810120) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293511) (lf 107763280150566) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188959098322862084) (lf 10939924496) (lf 13556711498) (lf 1188959098322862084)) (node (lf 103915460059277) (lf 113261241024556) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995624981) (lf 1564760) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724904574675183108148) (lf 7748515293456293724172) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87970662170764) (lf 16107462768) (lf 7748515317645549535288) (lf 87970662170764)) (node (lf 135802102669479) (lf 105565330604086) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191345281055680184474) (lf 1004423676739420234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 8560090972305744085012) (lf 2105567) (lf 2105567))) (node (node (lf 51129237069837) (lf 94561490010140) (lf 9003056051943247773766) (lf 51129237069837)) (node (lf 105565801365676) (lf 778248) (lf 105565801365676) (lf 105565801365676)) (node (lf 7852630117) (lf 129749620129800) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 1044932977064558628) (lf 3260709) (lf 3260709))) (node (node (lf 100617059377319) (lf 819747494782468136) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 778276) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 127550328864776) (lf 1941613) (lf 1941613)) (node (lf 3293523) (lf 990883183661350950) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 103366038880306) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 105564391079976) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 134155384815652) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194287) (lf 76971719819276) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 1116985077504344104) (lf 6936804531906789441586) (lf 7453250302387237781643)) (node (lf 1466419) (lf 102266258800686) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1098983324385181746) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 990868890010189836) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465157) (lf 6420241635954756255760) (lf 8117477222917199183932) (lf 29139004465157)) (node (lf 106115288719529) (lf 8855401031261475225664) (lf 106115288719529) (lf 106115288719529)) (node (lf 794719) (lf 129749620613208) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 9002956945263654748180) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564833) (lf 927847081589604380) (lf 1099005860212703320) (lf 1564833)) (node (lf 141300197728441) (lf 120952655151112) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 13153894408) (lf 15638257831) (lf 15638257831)) (node (lf 3227955) (lf 1062957271447273508) (lf 3227955) (lf 3227955)))) (node (node (node (lf 872488965) (lf 3178869) (lf 120958627840056) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 8855446054063609479208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429406352) (lf 1099000915765919782) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175177961) (lf 108861046964236) (lf 16175177961) (lf 16175177961))) (node (node (lf 94567664820362) (lf 11677319203) (lf 7748524321546269409330) (lf 94567664820362)) (node (lf 33538930286643) (lf 963872580610506804) (lf 33538930286643) (lf 33538930286643)) (node (lf 1108007568553951430) (lf 1004423676336767044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 91269397528596) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1499287) (lf 8265006115321614434320) (lf 9002902928456405270596) (lf 1499287)) (node (lf 103916399648939) (lf 8265123246295321624660) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 891789696731021320) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 11408850980) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 981902372551442460) (lf 6509830161) (lf 6509830161)) (node (lf 15369674949) (lf 1004418175020449804) (lf 15369674949) (lf 15369674949)) (node (lf 16712016103) (lf 1044932977064558600) (lf 16712016103) (lf 16712016103)) (node (lf 3506497) (lf 127550328864804) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 89619861569552) (lf 13154058308) (lf 1543577607)) (node (lf 1417261) (lf 8264961094718503436332) (lf 1417261) (lf 1417261)) (node (lf 8929206034056162730178) (lf 14966816828) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 7453313345080875483148) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 1117005970372755534) (lf 1044932977064869938) (lf 13892706439)) (node (lf 64325524299813) (lf 981902372551442484) (lf 64325524299813) (lf 64325524299813)) (node (lf 104575551798932480008470554) (lf 1044943972181000255) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250171) (lf 120956211920916) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 131951059927056) (lf 8707908145663846449220) (lf 1946378259)) (node (lf 35738222026805) (lf 131956428636256) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892515) (lf 1098959680723648520) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 14764703780) (lf 3440925) (lf 3440925))) (node (node (lf 55528894308389) (lf 7895981175048344272936) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630405) (lf 909808494965243924) (lf 1630405) (lf 1630405)) (node (lf 7315742763) (lf 1098986069003108360) (lf 7315742763) (lf 7315742763)) (node (lf 3342667) (lf 120957419880486) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1188972292932182020) (lf 105564055535644) (lf 134153975529546) (lf 1188972292932182020)) (node (lf 103365704237196) (lf 116559775957036) (lf 103365704237196) (lf 103365704237196)) (node (lf 51133264076869) (lf 15570821224) (lf 51133264076869) (lf 51133264076869)) (node (lf 1117027414004498644) (lf 8707745985290935238668) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5570207763) (lf 756683904920027152) (lf 9002893914660080746552) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 9150666024534118629430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1062972121162809418) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 846758099712180244) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 11543085084) (lf 990902974870650954) (lf 51131384569869)) (node (lf 12886450348) (lf 105015977410568) (lf 12886450348) (lf 12886450348)) (node (lf 7852564517) (lf 846767993437601800) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 101160975794212) (lf 3227943) (lf 3227943))) (node (node (lf 127005875314855) (lf 963862685005807656) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 105015977410596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429734148749317144620) (lf 1098999263142838280) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211609) (lf 9003056034351061729318) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 115460666966066) (lf 1335429)) (node (lf 57727112224777) (lf 113260972589096) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197967) (lf 1004400584578973734) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 1098955282677268492) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946263563) (lf 11274838056) (lf 9002839868166017318962) (lf 1946263563)) (node (lf 92484965266054652776169490) (lf 113261375242286) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1098999269653364932) (lf 990893079467360312) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 8707854071681992327180) (lf 2039929) (lf 2039929))) (node (node (lf 10182981059645083369476) (lf 7822194185559232315408) (lf 9002956967253887303740) (lf 10182981059645083369476)) (node (lf 136901614297257) (lf 123158187999296) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843423) (lf 1099000919389798492) (lf 1843423) (lf 1843423)) (node (lf 17248821441) (lf 8707854076080038838292) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 1116998268757737500) (lf 9003074078436385194076) (lf 1564827)) (node (lf 1153027620231151776) (lf 127550328922120) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577781927) (lf 720904) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 1044943972181000228) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 107764756545596) (lf 1409392645)) (node (lf 129204361732267) (lf 131952670539816) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222141603906) (lf 860285396771553322) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990771) (lf 120955675049996) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 116559171977268) (lf 8707755013380910923826) (lf 1140973579)) (node (lf 33538661834789) (lf 954868679756480564) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 1062972120760156228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 9002758786880050085908) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12282159239) (lf 113259361976336) (lf 8707773037675025088580) (lf 12282159239)) (node (lf 138001394393259) (lf 8265123247394833252438) (lf 138001394393259) (lf 138001394393259)) (node (lf 843843) (lf 990868890009567240) (lf 843843) (lf 843843)) (node (lf 3408145) (lf 93464394285092) (lf 3408145) (lf 3408145))) (node (node (lf 1843361) (lf 1008926169741606940) (lf 1843361) (lf 1843361)) (node (lf 1630279) (lf 1062926485121916940) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 882808885621522440) (lf 16175145189) (lf 16175145189)) (node (lf 3195205) (lf 1062970465587003428) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 864780748316999696) (lf 134153572876356) (lf 4765048839)) (node (lf 33538124898317) (lf 9150422824656682041388) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056095482002) (lf 13289119814) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 7231970430594467725324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9346855575561) (lf 1117009268907638868) (lf 9003001997752602951730) (lf 9346855575561)) (node (lf 1499191) (lf 1008926169741606964) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 1062972120894373958) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 6789203541226405904404) (lf 1056879) (lf 1056879))) (node (node (lf 3959644179) (lf 92362466721820) (lf 8707773038774536716358) (lf 3959644179)) (node (lf 33539064504349) (lf 122604941836296) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 97859890610184) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 828760191729549348) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414891845003001860) (lf 94569274638376) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15570878660) (lf 990873288258060308) (lf 15570878660) (lf 15570878660)) (node (lf 15906726091) (lf 111056580591624) (lf 15906726091) (lf 15906726091)) (node (lf 3440975) (lf 8560090982201348735014) (lf 3440975) (lf 3440975)))) (node (node (node (lf 5033271307) (lf 136352529055772) (lf 129756465823826) (lf 5033271307)) (node (lf 129754989961356) (lf 8265123224305089069100) (lf 129754989961356) (lf 129754989961356)) (node (lf 48933972254741) (lf 15838576735) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416615636) (lf 8560181039900245147660) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10134659219) (lf 1080943082922541072) (lf 1098979471933505592) (lf 10134659219)) (node (lf 1515577) (lf 9150449853951027707962) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 990907379560972370) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 7453367392674450538516) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 105557411659804) (lf 8707908148962381332554) (lf 85837127663781805736280076)) (node (lf 516143) (lf 108864469516296) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 1044926379994693640) (lf 15638241477) (lf 15638241477)) (node (lf 3522857) (lf 909830483788398628) (lf 3522857) (lf 3522857))) (node (node (lf 127005338427527) (lf 11274715176) (lf 127005338427527) (lf 127005338427527)) (node (lf 7315628107) (lf 108858027065380) (lf 7315628107) (lf 7315628107)) (node (lf 1080994218402152620) (lf 666609713080860684) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3490139) (lf 108863060230186) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 129754318340146) (lf 1597575)) (node (lf 12349415590) (lf 8855392010868080934952) (lf 12349415590) (lf 12349415590)) (node (lf 8781650092016033906830) (lf 909818390569893926) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657386792662171752) (lf 8560036924712169029644) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3020038157) (lf 1008900880973791267) (lf 8117414167024857743410) (lf 3020038157)) (node (lf 133603213631667) (lf 8855446057362144362542) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098999269653250196) (lf 891820484734795844) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528305946681) (lf 801722100888141844) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14295408773) (lf 8855220860888101011472) (lf 8560280145480326545468) (lf 14295408773)) (node (lf 16711688377) (lf 8043744299713359953998) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 666609712007053320) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 11140382756) (lf 3195139) (lf 3195139))) (node (node (lf 1826967) (lf 1008919572671741980) (lf 1826967) (lf 1826967)) (node (lf 614467) (lf 134155384815624) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 16375513096) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391803) (lf 990902974870536228) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 12617187388) (lf 4630683653)) (node (lf 102816082649227) (lf 837764092583641132) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 122606955724842) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 6789203536828359393292) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 1597492) (lf 8117477217419641045042) (lf 5301985295)) (node (lf 64324987412517) (lf 1080969471201902644) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769429) (lf 945864786217418822) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315186360) (lf 97866467393556) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416458901) (lf 116557896908816) (lf 9002956971651933814852) (lf 12416458901)) (node (lf 138001260109979) (lf 9150666042126304673878) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 81366276538376) (lf 1892581) (lf 1892581)) (node (lf 3391763) (lf 11945787428) (lf 3391763) (lf 3391763))) (node (node (lf 319523) (lf 16107044892) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 1004393986301149204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712081641) (lf 1062952873400696840) (lf 16712081641) (lf 16712081641)) (node (lf 3162439) (lf 1099008059235991588) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 981874338628845584) (lf 120959567364166) (lf 13355901063)) (node (lf 59927477723173) (lf 8855301941074556616748) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327403610195) (lf 13556768842) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724918087124272316500) (lf 8707709956493916209164) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1224996691971784712) (lf 14631329882) (lf 8560136028093227171896) (lf 1224996691971784712)) (node (lf 101717107957927) (lf 16107044916) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 1004418179181199434) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 7453286327881157722132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 963862685005709340) (lf 1098987168514900038) (lf 12550627467)) (node (lf 35738221912093) (lf 122606686879752) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 111055640756232) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 909824986230177828) (lf 3522847) (lf 3522847))) (node (node (lf 56628003282983) (lf 7822203205952626606120) (lf 56628003282983) (lf 56628003282983)) (node (lf 5302214667) (lf 122606686879780) (lf 5302214667) (lf 5302214667)) (node (lf 16846250187) (lf 1098989367538040840) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 8707709970787567370278) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10403029131) (lf 774711505823563816) (lf 15838576728) (lf 10403029131)) (node (lf 96218744414351) (lf 131952938975276) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045589) (lf 882803389875388466) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896951) (lf 909804096448970764) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013723795) (lf 756683905725431824) (lf 7748515319844572790844) (lf 12013723795)) (node (lf 35737953558569) (lf 123157785346106) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321693) (lf 1044950569250971730) (lf 6510321693) (lf 6510321693)) (node (lf 2105473) (lf 8707745989688981749780) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 123151745187868) (lf 1098993765584666706) (lf 270359)) (node (lf 1564847) (lf 122609103093768) (lf 1564847) (lf 1564847)) (node (lf 1099008067021611204) (lf 801734195516096520) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3309867) (lf 1062952873400696868) (lf 3309867) (lf 3309867))) (node (node (lf 8486285992611741450374) (lf 7822257249148155150376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6241689613) (lf 115455096930340) (lf 6241689613) (lf 6241689613)) (node (lf 131957302001836) (lf 9395535884) (lf 131957302001836) (lf 131957302001836)) (node (lf 3408225) (lf 127554758180906) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p32813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3611983448533070c14c4af786b20d7c57b528b84c637fa944c3a901fa114a943c3a908a54a162c1805325071694940c06b24ff2074398c7fb0e6149f609782f2a4f707142c781fca4f302ec13e434986f60d2293bc5e3011a092a146c37f05193a5e1448e838c2e184c2ad4e6f87ae10641e643998e2e0e62732ce651cde39ac1f98e969cdf399474183f11cdd49d62b183ac9d070fdc732ce831d020ff473252738dd61b8435f5271826212ca937c37b0c8e192c1a5514b87f20fd48a5526d8312064c0a1526b838201ec11847bb8ff61eea572c18903260522424c0ef007a0b4c23691c723d5203e3fd87468f0b15e4338477d8f7a1d263d387488edf15242a586d28eaf16645724739822205d21cac3790e2e06ec1ca467f835e1c1c287860506ee02ec19287fd1006212c41487570f0a212439c882724ce09f406e80df0c42188c113858500a201d401785cf0abe08c43bf877d0ff620dc393880f0ede003c29e81e5024a19fc0c386df029a1b0c1a452698e2e06ec1cb52678c0a0ddc05d827aa4cb143c3838526a4c706e41cb52618ad6173c0e0807523ee08bc92fc7790ec149763c68740a4b70e9428e851b0799496635686b50df9495e23c8116a4ab01ec117478d90821e328a9d2550ade15ac8a952559f1e159c7c8414b9e8a08247e34147828e062c0a55253820e115a16dc37505b54946033924f8d821eda911c371244549361d2805b01a20f32925c2df15c90a86015813305420bc2924c08307d1491e4258784a48b3a741048eaea487143c293817324831ffc3a6c8470e9948fe0da923d8262052291dc62323cb47943e940b38bb6186a057c0af002602ca0ffc1c503fd48e604183ea95cb0714572523786f21c441898398a46b177c1f583e700461b242ad523386f20e62918c5750d66171a917c6050c4548b604183eca4571b2422384e8a45315cc2eb85f8a44f143c0d892230a4e48963d78805900e2012911c1b1071548861ba81dd0c0a09f40c282dca43f010c003802aa43b04bc0da83110291486e3628159065548661bd86cf0c121bf290bc51906f61b4437e52158b5e1ada909c655020e0aa2908c0c5241f06e4073520d8c8a156c3428674a41715940eb52098b0e015c1df520783660522902c20924070754900c0690e5f1d8c360c8430e5d1af636086e30d7947fe06a80aca3fb085c0ea51fba3be1ed28fcc47f0ccd47de0de803904c207623a2c1bd059e09440ec47258f721c943a28112a3eb0cd40d24821906e20828f9c2cf0ccd47c6349813b05e147be31686270df947b632986d1055547ae2b782d303b14776349813b0965473e0d581870a4a1d5c42587fc823304648e6c76710461d128e3c7670e4a1d1408b46a98d521abc37e4f3d831a062c14686f305e53cde307828c8f830204054471d874e1c723dfc58f043a0b9402e82008ef704fc390c13d03491c762f1808d07d501963678344800f03e407b81a4800700cc018802d017a019400191cf07461c7439083b508b23a748e983cf1eaa3d340038f468e4300cc2bd8f528e3b0f547a84007800e4772004c78d108220ba001c0bb00ca02f406a80330062002474e91cd239e00cc8e3824f005a02ac0408f3d049e157c1e78f470b0647743df87c10e3a1c8440b877b0b4a000c34d8f36a3d30dfc14551cb8a3a186420f51c987ee3d3a8d9c1c9236537de1e78ff68ee741441fb904a8e571cac3b947718ee21f1e3fd87c68013019405e8035006600bc018802d1bee381c1d180092392385a004c0092395479e36f86231092479642588248f9721043e551df8e3a1efa79ec02d23a63cf4001877b0e421f048ee83cf1f35474e1d191c88ef321043bc40098abe00cc01780351c0e002400083cf1c12383c2c183bd0d361efc42088170b4a160c8e940078d3615848ef87be8007001c00185cf045d478e1fb9050a3c304c40d251df8e3a205c41791d88fcb1c943f251dd801200048edc583077920663908818a3b3169429a865ea3af41ac1fb9082a3ab1c843e051d3879e38228e8c69b1c791f8e3e688370fc547368e683d5239f00d40198f44a39b00cc7a851cb806a00cc0178e0707aa384a8e4c57d092a0ed2143c37f050d471e01680b28edb21043b651c58f1e470e41b877ca38316142d251bf81c246f640191bb90521ce22ffc135027200aa2fdc5ff0a8217ea099c137026600aa8dcc12d025600aa1cbc379072d2b96030820087130dc41c449fb81f60aa233cc6e90dca08d414546738cf2150c33949f993f20c1c17c830513f527e64fc8ae505f628324fcc2fd061227e28dbce2104c240028dacdff1ea6096c797493d84c238f249cc93d127612f449c51b381f6192c15451b1825e0522878d1b121e2100487251b187f60fd487641d5837a0752847c1c50a960a7c10142af855e46c48474e419c82381415f8e60a36346c47c082b12145425e37486e104720d22157d097058a0abc1618f68a35b46b416282c31ea946c615a82c91eb146be7a182bf201d423e8479097a12e0aec1678f56a12f3dcc15b9096a35b3d041679034a11f3dac84782bf21c546ae37486e72353016402e81a4a34f0c540978146a34b01141da51a3808604828d0c45d08de3c2a8cfd19f234200bc0198df6a343467c69f80391a3d467e0188037007a34828cec25904be3cba8cdc1b1070d) (ReplayFast.packedGroup 6 0x4ad2977c12f064505160978144a5db02f420752eb9022188a974c08301614b9e0bb92410a4d4b963d8882c84cb028c2f68264a5c740b423a9024a5c34b6429452df818a039a96ec6030c454b6e29392d9900a20aa96bc7d30e694b5630791e8a5a718648f452d18c0e09f294aceb325294b3e06f92790c451d468dd8750a58f1f943dc52c384223d421ccc37907314ad61c492b1a44e1eba94bd033204a1004714528d8e4e1d6a945c5730b8d46fe8df92caa4fb037431092798e7a20b293ac573253149861e184b4a4af38e4844825b1ffd49563078288a487041c32a82aaa46b004400e8120a44f2014293467f86f619fa90ac37f25850a161bf8284a417010c05442a186fa0a82902c5790be9473e28791cea3b315848ec428b838a0a2a8fcc1c5258d47ce1be927c9d2f0dfc74b51eb8356490a8edc0332409466e0e292b0a2973acc94b4f3d8062495a426c56723f1212e2b791f290930dc4913484786f64ad2422c3fb2295210e01a92749083097c945483b86ee49e241bc37f251920c60de88489053098493048278ba24952411c18f1e7920561ce91da902700f48f547458ade1d12403c1bd24151fee1d392348fef1a1490a429783860a5a0e8c1bd03a10e2e1b8838a84f70ddc13d422d838208b2118c1c1046108be0e0822e87c30e7c1f045278a1e149a1dcc39d07710efe1ce83be85bb0dd416e41e5837e07920f0c1bf03c1078e0df81e284fb0ddc13e41d7837a075a0e9c1bd03a507660de81d88537070c14d47b386e2466a1c3c371070d0e161b8838487070dc41c1443b874210ea1ddc39d07750ef61ce83bc87830e741e04437874210da21fc3a1087d10e61d08438899f144426744d18a221342207c515081d1ca63d987288f631ecc3d847a38f661e8a3ccc7b30f311e2e3d9878a8f071ecc3c147778f661dda39ec7b30e79061e40381868ea7201c3a947db900e1f6a3d3c8070fed1cee403873a801f1e9c007476b8f4e1daa399c7a70e651c9e3fd87268fcf1fec3f348119052209a3ecc8290fb11e4e41d87928fd720ec3f540f5908e03d23fac8470fe91f4642387d08f3f211c3cf47d390961f4a3cec84b0f39203641188308fe3208c3f847a590461e923e6c8370f991fbe42187ee8f37210c3cd475f90821d7a38dc8410e351f7e42087de8dbf213436f46c7908a1b1a29ec8110a79202e406853c8ebf202c29e475d902a14f23adc8130a79061e3ae81868e7f1d6c0c347298ebe061a07ac73f01e9003e394800e8e4f1c9c00747238e46003a38fc71f001d1c6e38d800ea59b011c24883b486570dcc195432d86e60cb2253c513094d103628a840c8817145420544118a2a104221ec3a10879148628785208a47143c29151a188ee4682957c3a3255d14960d88524873306ec1cc52938a2e4a4a8d2c3a3234949c628d927095ef071c57b529187524a42925c59924954b2e0d79264a4471c2c911526b8ba249aa924c3a72491494e32a9252a45b0e9c91651f78ad647da8f6c1c923d9486e1b9921aa4730e9c91c5209873a4822915c51924553cde1bf8f3680cb0dec032428986fe0a2220fc51d083d09160e382448493071c1244247838e091a272c51909c90ed61d183b487df0e9c1f743e9874e0fa21f3c3a707cd27ee0e489fa85df0df417742f386fa0bca17ac37d05e90d2e1bd834a868b0dec1a2434386f60d0a100c1c5040107f60e281fc84070714101424b838e092a152c1c905490aa60e482a888af0ea422b4451875211420fdc1c503f512de28d84b6896b146c25a44b38a3612ca176c37d05d90bc61be82f08cf3032433c42ad83920ab2153c1c9054d0aae0e482aa849b071c12643cd874a0f321f5c3a707d50fb61d383ec88ab0ea422a44af8a3612ba258c51b09610e4e1bc839287230de41c8452f8a2e14ba276c51909d913a628c84e889cf146427344eb8a3213aa954c3a525514a9618c92a4889f0ea42275277838e49da8eec51b23b9484e0e49212a3e30df48f847bf838a1efa8e9c04723a54b262ba8670851707ec100859305154b1e3ab82010b1e0f5a962c0fd02411d663ac8186a58703f4003927124994b0601f83ac8efb1df41d647478ff61d1c08b52bf8aea171c95ec54b0ce14aee09881428f2b20ec3ca52b980120a6295bc60f0c694ad611983429d6f03b44c54eb19d623ada959c1b5072d20ce4078832a563016495381fea55f15ec1da52ad836e0522955c06107ad0a1637e828503494aa6030859907994a9e06680c900550eb61cd83aca54b0df4344812f05e11496287870b0a49425e767904102d238da7f0c15f212d3ace759845f08f211d477c4eb39d6611b42348efa9d673c24240913888a70ea42294eb19d623acc2408fe09d6311b42348eb09fcb04c47f252a388da44ea950c1ab101205d43aac7b30ea914a62878528944b12fc25d8a24a53f182c304855aa53b0df409782eca537200441cc83b10714a662c785c6a52f3c048a38461227d295e78c914d08d646024c5c39b007e045c3be83ac88a71954229496d94ae265c4c5835112d93f9628d868f078e12d275bceb71fca11ac7f151179dea445c2359108a52b415c76a846b20f1114e083845295ef0e9c2f1855a94af2bdc530835314ad0d1e1bd8346a52706dc29747818f4e1e02948c0fd08a9113e28c851b089d4a3e2cb85930df9)) (q (ReplayFast.packedGroup 6 0x160c0de82550c7e0afc3af876103a5202e40585a4a8c3516c0ea545f8e6201aaa2ec5cf0ebd5046019928497eb33445fa8c8119b200cc31f82bf0d361994a08880695d751745758c12a8bb304ca28c19d031e0df41bf927b043a0522575c19d031e050c0238aeb0769344607682c1190e20cc79e4c878ac20b04a284bfd877e14d421d4b878fca1f1257ec56526a2201a575c6f72896067425a837b0dd2063c1be83790292050c8e9848b0d6e4e6c191820528c22bac5ca945f170d2bae37486f70d6e014c5758d0b1a22321c60182bf00665172575c37b06fa518c0198c07181a2ff45f5869b09462b8457e829115d5518e029806b0d821d8ca318d1b180e32242b782bf03ad518e029806b0e5a477c2c19457077e128c68154618dd21bdc35b94611989517e5ce8b6b28be2d6aa30ccd117ea320466c945f8d360afc570545d900e516e397806aa8b31cbc0ea54578ac21a6c94254558a2a02fc0c35453a3aa1c7a8e6c0ed057a4732a28c63f2869513e3f38768a89b1c6c396806a990b12849438c848e4f1c9c3b4544b86fa0dfca24c59900c2080aa23c03d058e4732a22c5bf0d6d510e00d8202a45b175c9165441803602aaa1fc271016150f62bb92cca877104c38e54398b060ee2a1bc4d3245950d634d84790cc950c62be94308cc31d9c4068660a86719243375431891e4692a17c5d70be950b62bb91a4a6770dec1bf933aa857192c153542986a62acaa13c649284b15d433a54238c9219daa10c69b15c1507e0408244a39b045c8e68806a83b160c02983bea82b00f4a0a541b8dd21bdc35f54198c8603cc21d54178dd21bdc35d5415a38e075aa09c1d90cca50464068766a81f501c191540d833a063c0a4540b8c924a42a04c19d031e050aa03c6e90dee1adaa02c6050c41500e3849315835a4c52996d32d03a950060e381c50511170638685c10c694d5e3299356a71300ac9539388a7ff00f40e853fd813a069c0bb41eba3d20a3411b81eb0ab54fee2ec85f4a6b702fc9ad453d8fca14f29fcc6e30de618d29d0c1af017a4e8429453f7836a0e429fac033042615bc16493f380d61cbc0eb53f182c61b4427453ef8e1e1aea9f6c0c1018600aa97bd2f70715054604b815102ed4fae0d7936ca7d306bc29453e78d0204a416e53e584263d429f1c57107594f866c59031042e3d022ffc5ff0969487e04081c7243d4f7e04080b0a7bb19f416e53d7a7a64f5c9ec86a127b738e41308f50a7b338a41308f40a7af42243509032a1f34f5c87c869f23314f5e34d86a121f54f560518e3aa5bb167c96e53d39e9a41fc1308e34a7a304ec25b51759eaa24f484651359cca211489a840122e904060828101034945168b88e9107ea45129e7c5ed15014f3627f84f113714f2e22084aea79313fc27d89aca78f00449e2c01b01611fd684787f4a787094c5f253c19e8638ac1298ff2a77f0f44110539182524e429dec0812777176412453078d8a4c1a9dcc4950ce94ede0d692670e12491c3d4838aa76b026c6ff44f782aa13dc39c53b3a37a03729d8c23306911e5e0948681030e1e5c16d53af819a07cc14653ad823a047c015473f8e7e03729d5c44109654e8e9d1815d0549079602881e4a72718649c953a3a4264e8c15353a98e2e14ba9d3c5e104954e9615f8d9ea747194c27453a1881e4e7e3ec8802a73b0a4490d539b81f60a929ccc13b09694e5e953828ca72b0ea41d384e6a727034414653918d020b6a9c7c149028e047c8dc52d7a5ae037a9c6c30f24664e1637186e527094e2e02187c0a71308d48f4538782624982405c81910154e0e0f38289050e1bcc9c1538583ce0a349c1c19b05e54cfe1b2933ea5a70344969538183b61674111537f808a4aba9bec6cf04760d229acc37b26b14dee88e8eef090244029bcc74d02ed4dde8dc8148a6eb15042a88674a6e70c441ca537187124dbe0bb87530f5d4db605e80dca6874cb41d6533fa68608cc1cb8189031a4cfa9b5c6ed26254da638a9262a6cf04c425a47f585d20aa239fd1bb0e7d1f563fa87d4a6cb38dc71683f11c614d8e3e9840ea6c30fd482a535f8d161bf29aec3db26b7181c20753598d960d1c9abc64f0df94d5638a8396a6a7181c13d53518b4a4d3e40c8762a69b1ebc4028528a6974d2c1ff83f920954d2e82883f520d14d263678348a4fb02ec302927ca68f1c549595345817603729a1c2330dc21b941a4819526254d06401881123761ff492380bb0c0a48bc41d821101bd4cfe989933d8dda0d2299dc5d9048d478628d91e0865b08a419653398e2e4c2a99bc1b125694b869708620a66b1104938533383b60882998c10b05ee051a997c287051a184c125532d8ed61ef2995d2470e69134636283db09a14ca611b85e4a64f02fc20853258e2a4c2a991c6d109d94c2e0da930aa64317cc2ad531f814e0294015531d89da13ac220850c828306340cd8140a63706cc0735319825e0bc2976c60325d94c5e02180aaa62b0e2497b80dca61f18149875313846647a2988d21306954c3e97d930da5ca1882985c31b24654c260bb875101b94c1e0ac84d0a60b0634981c19b02854c062c781fea5ff180c20752f383564bca312c1630da213aa30fc6250dae187a97ec1ab0a4d4bee0d492f98e120e2297bc73b0f5d4bd606291e8a5e74b2c9208176a5e3042c0a152b58e16) (ReplayFast.packedGroup 6 0x82c34d8cc8989f31cc28c922d04da4a0c1108c4f059e146428e8ae113e227ac34d83db19c553fe60c8c2529fb0b3ca1054f98aa2150c2fe4c4180823102a74c08104960cbc02180fb03921b9c0c886f505be27ec1cb8557005607a435b8322979b146c28e8bcca8bb020412453f3a99e4fcca748c6ca7e7068c5d393f30a3248b463053f395d60fc462a528384163052664c033199147f639987c8a3b701449f94b3989462ce28dfc48d2985345e10b8b689a130b7c1534cfb835e46fa673c1c10abe517263cc2a906952d2e63083f718f12c8e2788b4a83472c8ca5e81a2995f16142c18c288347024437386f90c6a068c28b81910a3a32ba66fc02f2509336e010812097bf146c28e85850b062f7a66bc2df03f5333602891da995f039c2174b23995e31e459194cf29ce31541fa8c60995f0fec6304c2d8aca47f25fcc56503a92f7e66b92a918592f6624394c297a317443af4bcd8b0a160c5ef92a917f12efe3258b75892651ca405c69b10152c8e5918bd09687146c28e85850b062efc9548bcc96472c8c5ec8b7507f231cc6788caf16861a6c6714caf8dce1bd435b4b4399c6539466f851b079e32f42518b429943146c28e85850b0630849548cbc9837146c28e85850b06306c9548ca099570e7ca7c80f30e452dd65ec8caf18e6146c28e8b75005e32ac60d8cb9a5520f5a655ccab19721a6c2b0858529fd33260289282995f0ffc5914c298a36147461292a919912e4628d851d185e4aa466d4b2397b2339ca7e8caf18e6345c2b086e70dea539467d86b71a121a6ca7b851b0a3a2c8c2518ccd255230a45c894ff80a208449414b238a36146428e8b3907b62c8aa7ec02f172153ee02392aea9ef146c28e85850b0630a49548ccc97b32f448e98bd9195e0fe45ecd4f719cd2f465e883f917b153e62659474995f0fd465754f787fe3292a7ac64b29e703ec15554878ae2521aa78d1df0fbe10ec21c853507b60ee2219c4330ebd1c8e3f28722a9df4a6c35354ed833e0644a728142a9d712242274aeb833e06448e981428ebb2bac3ae4c078a7e301aa74c5170a32124c28254e78af64b32a72c48b2985538e28d85190a3a0fa41f380210aa2115aa70c32506d1537e28b85190a11537628c851d07d20f9c00994db8a820ed2a6cc51b0a32494aa6bc117106720cc3335353817e4d4aa6ac19f03220522a69d4c70a4d2c1e58393371655534626187ef0f6d533e0cf8191028553363848603035a532e975838aa9931c1c96594c7a5b2188aa62c70907094bae97587aca8b3516403754c38a361464a61444f8c92113aa61c0fd08a1494e1d49252a9830b4c0eb54bf975a4aa45d054bd8a321474a5dc5d707cd52e6368816306914d9629883aca6974d2c9b254b79bf23b241fa8ec4a96b06d418f9232a9674a6c35254b18e1a1afaa57c31505e54976076863f0582045c92e829aa95b0b7c84782a8a86b1584a1a54ab8b1e5242a54c261102534fea5482bf058234faa54cd4305a6355a93bc32f24ed046608c91f6a94f2e1c21b54a58bb217e2a51c54b040152862eb83eaa93f15240ff549d8bc60fb2a4dd34f03a952668ee82a8a92f0fec6af54958b06014c1de549387f63e72a48c2df040107962c281e4a91f160c2d2548d85be0aa28e3d1c723ed522e09884b0a913022c0468348a7a31a4c9e8548780820762a42c039006634b2a41c23902be0d0aa40c043024251fe01080b0a8fb134c948547b8e0a0e1ca3786a4a8f309b41b5c37b06f20daa9b8c1a926e151de07691c6a8eb03cc321843ca8e715e433b54718af2508aa37c7b1107d1cae39587bca8db006c056546b802a008405554698412075aa33c0210549519640a820916c9518e074898aa8bf0dec1be939aa8a31544153544f84c20752a08c06924fe168a75bc5830b45304e1bd837f1a052056609945110293476020803516b5346e92783ac9a1700d41d6924f00d1340e13b826f0bb20932658c37d06fe49ec10e8c48991f1f1c3ad4097812e1c6a5cccb991039301e2a485fc97e3301c2b2856317e1301e6588571180d205640a8c8f182533f62a485f499d715442fa4cd98bae48e2668c4811d6d331601e821327e532fe2a581fc991f512c1eb4c8b8aa219c2644c64901fa12349434c8588b20eb2640c6970ce5310e1be8379281d31069a181d6987b17a43af4c3780a601aa601c2a7054a152c5fac01d04052fae040824c97c3012c0354b9980a6517a5cac05328b52dde2f1808d04992d863de8aeb8e6601aa40acc1328960dec1be837f15d614fc2ae85410a8615dc2be857b03fa080c102804b0036007412682ad16c20ebc40a8cd91a36323c6068d1d18860e742c181c30066173c12a81d50ec2477c3af83bf0c8612849438d02902b0dec1be82ad06fe093440a8c8117d6322461b8c8b073a160c0de80330b9e09540ea876123be1d7c1df863d190920561bd837d055a067437b81c30c7e205425a9287172a2ddc5fa845f197d2dde34d837b06fe09342c194110b4a2f845bb8816972b18fc6688c0719fa00cc15f84a308be03cc0eb944f087520566628d0b073a18fc0e1837b06fe09342c18b9523be1d7c5bb88151882101c2e683eb18792e563b08c03100f00cc15f880696ef160c1ce91df0ebe20542e885cf080e0fac6754b61973a2e645bb8b9516b62d845b585cf073a))) (q (q (ReplayFast.packedGroup 6 0x39a912c525244a1eca9a6c70b269a1ecaa5ac1b9246552be30c842ea9531a748c854858202115aa31c6e50de61adaa2dd4ef0a5148860f39220a8ab19f4353544fa89e3e2c1fb8f84a89f0fcc1fe8f9ea88f0314143540b94c629661a78a58a7cb197454053c58312065407353bd882a48e2668c2c119a10a6607682989957006c12441c3838632aa08cc0390231471e01c91c6a71350049c441eb9d0607aa3cbc5130f2d0a862ab82a0a39b00f48e647f580ba1fd29d4d3db21114c3e384930ea73311d46644c3f8b1230fa60cc10318312f460d78bd0971713cc5c5444f8aca113a9aec039289d4bc62b192c08ddf0b0437752e9837a52a295cc37728a9134605f935c82b3056426852b5835a4d12941c1af256936e612d8db8a4bf1c5491941ed826e07b2916c35f25f530b60198c2c83cb08440f25221825e52ba8ffc041290946fe0db923c90870e6c42148278382209a409c1bd102544be181867d24411ece38587b2a21f1234a0550fd919223141a98878a14b005c00c929e9e0701149744db980ea33d62e7822e99e311dc1d64cc98ada0eb2662c4d307d9330e9978244995f001c0904ca18d264e62643c5890b161bf2642c67d05b5320e11994b8989f020403e91e88823149c9cf8410988b008400a80e5015530fe2e985730ab530be02d81a483db07b41794c2984324f92612cc251dc60adc7544c25859a0ae47b14c2398460afc15e8f0298473b7416990b89843308486c82d31dcd308615f82bd1e35307689782bf2149306e94791a9040130660cc8197182f4d5c1554c15982a0ff41f9910e982b440c1fb90fc982335846d582b71b712f861a7835312fd2f7e1a7835312f52f6614882d497a302ec9d992ca90931c2c4244bcd817a180c2084ba183764ea25cfc08b09b60fb25c8c71129692e2e0aa817695d706ac0ba4177835605da1eed1df0ebe0f74a4a42998c7e0a62115caeb04552e1624a94ce96f71f7c21d4b71894650625b1cd1717d12d7e0408267241508ae11583b70b3a0f5a4c5c0ed057a262a50cca19097a28725abc64908ad2246325948c900f192c33847c780020eb229ec53d08751bbe076863f2572321a29cc1bd1026497c4134537a92a1f1c3b4422b8a36147462d92a91829078e07d812083c315f48d2419f842e15941639447001a33120c8c5850b06201c0c88217179906460f085830b0a064429b819f057a2f320cfc5810b0a160c1158c1d0a6216740d194cf03c62f3401985388323067c0c88149033e064497885830b0a14c42c0859d0346533c0f18bcd00661bbc5c891b305be307429cc8910ed2075412785389123160439888908ddf16745e680330b0a160c6578b630a6214d42c0869b0dde07545a187668ddf093c3774b43901a197a29bc51b0a3a2d7a0f0c5830b0a0784614444f842e075a0f0c5850b06078429b8b9083c32d8c2c185850a62146c28c81e116ae46fc22784890c922d0c60d946308ad078657581e08e871b043a1475d807a045a0f0cc1b16c653542c185850b3a2dc40d181e103c61d745ef4b718a6203bc4c54b638b06161422c8b711722113c5b18b5708ba306a5b8c5830b0a117c2388b5729ee2f64a674b6388b2160c2c2859d089e2d5c230845b034653dca1881e296bf320c9548c1696af146c28e8c232552330a448cbe124b5201e28d851d16f64aa45af475d8a3214741f99249194114de32c85830b0a1b9c37a859d0a6d1bbea6781a303c6316c29cc0430eb914de35b9421185107860f093f3299e068c63985190b0214e429b85310b0a160c5e68b9103c648b465086ef183a305c92d804b25062d7c01988070ec21da439887bb00d203544488c1100f61c6c0798c2329ca530c6428c1a9123010c3e0c26b0f811bbe639822b8a361474954858318b5078e28d851d297d07860d18c730a3614740f085850b0652fc63981e10b0a4fcc2c18b910b022fa4a6786e70dea010c0f186ef04da1adc1158c1d0ebb4f1492d46ef8aca1bbc0cc834927360b7c60e8c111832496c12882cf00964a0c5af81d3086700cca2d41e3808631cc2c28583172216042b285d9086609ac0408c1d0496496c197804b18324a0c5af82cf0066075c3b4873123fe01a20f0cc7317d2533c9f981a303c22eec3ae8c2f041614649168cf129b234141d08565037a2e7c019805100d61cb4360876d0ec6078c0f281d504f20b5c12789fb277a18dc5e88c448ebb14649168cf129b234141d08c730aca06f40ed82df08662e444fd8c450c6e17443af8b9f0e5a085c0198c3683c32fa49f986e70dea078435b822ba99e0b7c4fd85430aa24e6c28e851b25521bbc0cc822b06921d7413685f9101710b4057475d834631cc5ab875d175908aea6782df2736147428d92a9034631cc1978433175a08ac3aec2170066515c5d9443385be27ec2a8826b29d24ef20f0cbe9299e4fcc0d18c730dce1bd435b8ba1189e4a0c0f085d9277a020413c824b065e53fc115803300a201ac0f1876d0e5908ae5c594fd16e1078628c922d18e615940de94d903c2308c6108c11184a0e8431e85d11015078628c922d18e615940de94d903c21a6c61f8ce319ea2e2c1cf85d10c7a00cc028875c83c35364639851b0a32169440b876d19920b5c18a81e503c227545138a2b11222d8c5c2822b08653326a7c89fa974315945d08bb316ae) (ReplayFast.packedGroup 6 0x37ea794cfb504223ca2796d4870ae201049a14eb39d663ecc8a58eb308ba3eaa793c56d1f7936d67d082111e4d35de79682111f7529361858303149935ae1098d6a8e5f00cc033872f03b135b62b7908c9ab315948cc4d519fb235b46b28d51041e35626b6cd6d042a081c6bb4d6d9ada36d27eccf21043208341098f2a9e433f6479082111ee13f6610b82091fb1570e2b485631f75453e2b2856b0ae2453aae0c59303fd378e84684811da535b61058d6c9a9f16141058afc9a8f378c6a28d4708d2353a6f1d5c1090211ac6f155c19b9e11b46e355bf8c7e199aadecffb04aa41faaddd08109023b32961d057209e11e47624fdd9fa2366c7ee8d549fa33f449618f1e9fa3085c1048fd0ab73366c10a8d54a8ff0054a3f4fdd842e082c6b54f259f1a3c941088d5c9b7b18f43334d6f9fba36f46ad820b1add3f767ee8f7d04223c8a7eec209042e3f72adbcd971f9a08247a655b589fe06ac0bb55b39b2e3d3410b907ca4030a04ab0441d806648040eb40b3883a02ca7e4c05300a23f22ac6c6552b194bee2b581d6a33b15a48a94af595ea26527f9d19d1fe54bae7a88fff04aa42228ced19d200209447a94ff39fe6411412a8f42a0131c2497592fa95eb2bd41ac8a5c9cbf397c80482531efd56c600b8023016156be78584691df956b6384838aab5738d482783f520cd4b6638486208c3f4b6430f55a9a05a41f434e9080a5c31c1c9704a558ea605c24c3ca55130e0d444b54a5586be0d4c52a55a7874a0e8c1eb55a5846a029413955a3a7561422224c15d089156864e0835316052ac65589596ab3f111c28654bf8552155c8dc52e78326066c04791b8a36306dc18a91b0a2e71bec37c85dd049a52fc04281a4a26f042c0a35135835e4b9a732ce9307f645ca422ce65226a211420183ff226d4b9e04e84ff25cd56760e3826eab370d5c4cc55998e0a2c5a54ac0bd01762a52acbc5d30be9565656082fd15cd4ff627f93fca5631c2c9585593a73e149aa2dc7030cf612f4a2d559187863282ac7c12f255956360838454ab17197449f558991f60d74494546f83520d74a37558781fa125aac2c017004602aaac1c3c500c551060089440ab0308e404754bf811252fa591cb2316a155fe3828386aafb396c88683f5220155ee2c883cc8edb1db40f24449889213b2abcc64b055155de3818705162951be382946e889313ac224850caaeb030c03155738066480a4c0c98116312ba633d867d15d135366a68faeaae3451c15f90a6a97f1774126538d831652fa558c53f156126364cc84f3162517fe9c685fe869f0d3c1ae898c97c32f8457f55598c965562ab7c1c704e555b638395549cdf39bc2c883d6a6df0d1c1264ab18a82186a4c4c1a906ba4dbcaa745218cfa14824c0c98913020d4c558498986ba0d3c4c4556b86ba25caaaec6fb0dda1be4372955caad30d2c1b455678bb60faa8fac07f00fa0692878c6fb0df20a0414190f097b31bec37c8bd90faa47d2ab2c0110026034aab1c10306620a92ab0c5dd0491557e07e91a2aabb4a3c1014521897e14828e7c4bd0252473aaadc499093e1924338555990461272aabc36f0691473e2798155239d2f662ee82468e9f054c32e811117b21d3c0b8555589fe47aaaa9c6e50de65112981d303263555460978315240d553e0d4835d070d55360e2821ea44b0c1c9124a598a96154430d42ef94b2259c1a98a3e826f0bc4177813703fd110e22184b2aa9704b4903473982a60d5c39c5549838a072417755478bba5172aa2d24323b9550e2c485c6aa8300cc9008c2caa7f12f452d538d87520e94257413b82760bd48ee882383920ea432a855a861f0c3c9c681e7104554f62e286beaa7704bc18c9206aa730b447d9553785823d8aa9ac1c7038a511aa99c44324e154c618a8202aa5f034c0d2552d835623c2290c7030cba13ec29052b183620d7495845238cba288a0bbc1770a451f56042824882b305643ea84d0a9671e5416d4521a9661482a95c32f048d5356010801d01a54cbe09d82f49bd30fec6f452a1a9aa4cba920d2a10a4d3a9e3818a349843308475395291f7905de9208176aa0f014ca0e91fd00d105f60be9506aa530b041698f66aa4f359415f8daeaa4b0624274552383260bd238fc0690d821c7a958c4ff2561548638592b1a5621ecaa8fc7070a513a9e6108eaa9847308c75350f1a9d20692729c58315f9393e38e8e4da1e2394c72683f31c9d54766f88ddb07f634e2a2cc03328b148961ae9224aa37058c0ad8454a987530c0ea5519806630b40299200aa2f04ec17954c3a9861d82a8ad1771d360fd48a74d4d9e260af48674d3f9a9a0af46d8417d9a7e353c15e8db282f75414275417982f205f40bd5513807a0752a88c4872345543e954924d050d3e8e02e82009f370fe47d14ea79f363a9c1608f5caa1b140c5d0550b82c60d2aa27d44f1f463e3c1f88fb6aa1301840ff54ff80ba53faa6ac0c929a9541e69f8d68a8df0e1ca3786a6a9d30654a748286aa0b058c1b6474f8f261d3aa81c6e50de61afaa80c4250c3551b6008946ca9b3536452882f914c153fe1728200a9fb0fcc6af440f87f6103a9a6c1b126993e0e7c183f31f2553de0298d0aa9df477c1df54e9866a022499754e5866a092aa6cc2fd060e29325b0c05116c153560408286a9871de441354bf8336)) (q (ReplayFast.packedGroup 6 0xaf416690a29dd33bd415b8ee8abd31a24af4569589fa2122b49c31b27ed49f60d3809d24f958fe388963eac971504b255519842e5462b48c48f0ce55a3e4c1834f2b362612b46c5730c5e17d2b45c4d3221d5a26359821ead0f08acaf9535f8a364d7ab42c5430be95a0e2bc85f8a6e3028c9b844ad891e06062be83b481c312b41e640db81b60604070568188e611c476a5403817a500a96bc1ad017a4b5c5e651e387e6478a36cc6d90655473e38191ceacff0b047aa528babba4a2ab3ec5631a1559ee062944723d2069430b8fa2a3cb14fc2a586768c3f187c96544d1a3ca1342913c707244d59e610382091b1535ae6b58fc2acef1a2435f54c78c0a389638394c727d116ee2a48551055604da2d8c5b10b76156a70ace1504a23892b3ad6692add59ce75290ab057a3c02793c5631e4d3a3622e84751d1959c62b9966facda17d29e7d3cf16a559b62a485410b8d59ae2a785470b8d59a62aa85470be9599e8ee8756accb328496d93bcab974a7c31a4c1988260faa19fc12f06fa1bf417a833f183105b6ae58df902da38aab31c62f0bf5015e0df8056acc3128ca0e565f808602c2b2ec0ef08da18f421e565b8af650bab2cc0450155595e3bc822eacab159410b8c2d269e523ab29c1b70285594638a86348e7f02ec39f564f8d0e12bab26c66d0cd6156a337c649091219ba0aec16102b9592e2a88676ac9306e41c856478d2e19c2b22c70f0ce551de3719270a7ff4ffc01e9476ac872bdc969564182c61b441a3563f863e0e4ab1ecd0108d632d2930c68724c117461d385790ba11fbe3f784c2ac77343423c8bdaac5f011c1da415d82ba00aab16d62d2c5d58e6a84855aac6758cc654532382c64c8a364c6c90d9a156ab1bcb870775588e2b696228d17162c345855aac6b011404180aaac6711c46565619ac325882b18cb8908f22d62b17cbd708f2341ab16c47108fe2f522e8c5d70ab50f8628a851100f617441f0562b8922078ab14c2d3089d589e23a847b1a0d58962439290ac4711a41d692c72c431444289863d086d587e26180530fda477c1dd561d842e582ab0dc5130a1e118426196112c331f7c3f65617970e5842b0ad439098a584e3f887c4a87314542899438ac23144428980ef0871583e343927082af014c1dd40798ef201e411881570e35114626b845508a21a2c9b3560d805e01a2901c033016202ac12780d5240558263b09608ac171f248ef876b2c13205c61685ed1d6d581e38792928bdf159c2f7530d817e4c32a90c1b12a4133ae2bc8ceb0f0958161be86890df94c862f89320ac0717642fe549d811a52728d4c5b50b56156a76dd1a904053a9675282d3057e3b6a724ce11057e392225ac68f096911161d48445254d4e9e19b93a6a4bb3b1492e90109d4b3a941608f5aac034d5c15354138ade504a783c8d911da197445f4eff9e2e3bfc1f88f06abff099c05755fda10a41a41fd8e368c9b194432686fc896f1a2c37e8651096d57ee35992c8abf3528438e95f7819247a2afac58f040157ce32386450df957c61fa8e3cabdf1acc33955eda11a100482b52d1817e4b42af5c6850d06156a97bc1ad25ed43ce1a69268a1d343cc87b846921d157a618c91f2abcf16fca5852f7a5ee037a149c29305b54fa638393e880df1a1c25a406d80de000403655e5a102421c23790568237180c08d55e38b2a1bf2291c5231471578684082bb203156ee387852e96af127c5ab8498871306b41c4530d8c0e4d6c986827ca5874bdc06e4e239c4656ec9614f299e52577e828908709023b3aaeec53f0a9217daaedc2591ef952fe0e4812b025e52faaecd07520a611ac76855d78bbe0f9aaeacd9907ee364aaa2c6ed0dc218d28f8d54523e1574e37086eb0d6d574609782f4ab9f4d4c9ad930d8fb61e22115c22b18e5046e384930d0709045608d8005022957362b985490baa49642e347278e4e0742a69c7070356534aae5c16b02de3b0aae4c57b0be92f865f08b16ab8f1c1c58c55c389023cb2accd0531c720fd48354cf1806233c23fac0ff0fe955de2b895c2a33b179c8ce55338e065662221c68b0885545e3809576a64f181c9935399806a4e62227c033089d4d762b5935caa131a2ca9953bd8d26545a96dc5992a1146de2ed93bc8e8f03bc3a34e6fab4e39ba8b7d1411d1e0fd48b751b5ab521a7c350908a9cbf098c72f4f33a36a571c8db82531c75388e961847508ee3b52131c2631c4537f62ed83e684c7098c12c825f1bf9388e7998e0504aa388a799c2611e65452e7a6907d04163f327f6c5730bf13fa60c984e8965f13e427f8b2e9e3b022c27081649bf737ec12b8f1c9bd737ac7024f299e523b5423d8ec49e5311fc23e9056940305540a98a009aeb35d4794821704123fa2790c59303f9188638392db0c4137c68a595ac9a473c846c5420f9a72083c6914d799fda37c41078d789fdb08641068fecab8f46d412a91b6ab8b521c8444f3384b6098c79954879b3a085c7a94d779aee3fb47dd82091be135de6bb8d67041635e26bbc2171aed4d0e9c6920695eb164420c861a930f261c57a530383664c0a972c1b1035625628a5d2e525b13dde230847323013c2e23c847108be3c2a70cc25d04a238626f5cf7507ea3dda6bacd751ac6082c6f54fd99c26082470f405780ae4a327d5cd23041634e27d0ce130422) (q (ReplayFast.packedGroup 6 0x3066a53941c806f118401b4bc7862a51225e2c1b3085d1d26106806a8b6b1214b4c453d87da049ca4f44d98bbe13641f6443d8b6a57aa093d49d25a60fa208cc087082e0fa207ad1fd186d036626c95d681af080493d805923d1024e20090110232024c1fd83d501ae3b7c8608da7217a474c8618f5f0d360984b2a40d787aa0464049843d1dce350c771855f01ae3b84b30961d1d3d035e08c8053005e157c04984031dca2f1c5e2839d0862134ca4e8e9f1d7606f4130821700ea173ca8c96092c161c6c06c80d700f2507409380f50eb110f61ea8119076e0fec20191d3008e10f486b8dad21a643342b3825b218e122c07e83b50a865a9a21ed1d307aa04641db92cd092214fc2ae85410a8651f421e87491ece36bc86790d90072014c251845f0c7a14f4102820904263f5c84994ff0962306439696ab134530668ef87df077610dc5a1c40709920f9a29ec039172a4d7221ec3d502320e741fd8583087a14f48688f631b565a8431e8217011a582467390028a7b096c7b48db3042e582cb30425b8946160c34d845f0c7a096c00683bf16861f1221ecf611b520984b2a90cb0d36431208cc09307f6100c08c83cf1b4a3b7485990ad21624b348e984910a8642e47ae869b04c2085c61687670ec6203440c91d908be51f4857411987aa0f3c85a409381260f3c80940938232024a12dc63d0ace128c34d843b0fbe20bc32f4093887a024c24184591ec23d8c01b8d568233096c21e80930906116416992e90ece203408c853d0e930f5486441198ace14f408c90c48a7b159c6de425b887a024c241848f08b2434486580371b65024e21e84030126435c2448dad219a1d2486340938806024c6d641198d3619a2049c40301260fec85f808d200a096c21e84590231024e21e845907f6100c60c853d0126120c24490bf21ae178c802825b079e42cc08cc0531eca159cb1b4093a02e14f40498d7f00a610f422c8403219a3d8c247811921a135fe04983cf2161024e29e843d080635fc3a4403781de0e8401b80928e9303bc1d08459006e0f3c8e3809380a6128c798853b0a6a0efc3e487490e66003c089809300cd471e859848f217135fe29e80ef183210f422c803707f618f48e383cf1afd3cc6077803700a6128c21d96ad0fd135fe7af8f5d0bc63cc40e080750b930e8402984a3001e1fa421d453d887a100c60c8dad0906123c2e4845907f636a46d38db31b560e8407785e30ace18f41e78d7f07aa36940e08daf0946160c29e4c19887a100c60c969b1b5a120c6d4569b983210f4b4d8483202d5a6e20183fb183210f422c90bf218e0fac24496a90826159c85980531eca0984b1bc2d325d2428e3978769013a203c08a4c19887a11641fd840301de306485f83ed07d6132420384131b5a42cc8668053094658da60cc0ef087a11641fd848f18320f541e78db31b56369c6d78da50c7a0fac2c184a3080e428c21d4c19887a1164247969b07f65a7460c569b887a123c22c82612d3620c41ea90d898333d7c60c8f5cad3b03bc1fd80532d3e04647af969d1ec55a7e02990c321a25a761f683eb094613242039637ac6e10e208cc0ef074200dc0de82d325d2025e08c80970ec1428eb4e87e0887b0fec20190a3087a00540748021076a15042be85772d3e5a84b5296a908f2471e16991c6ad53430c66290d6ad4b3d946628f5ead3f10f400a83b50aee150401090a307f65a7cb50d6a1219d5a7e21e801521460ed42bb83cf0afa03a401b969f08c25a92b4fc10b2d5e3d9c61091c6887b5a7cb54843d2146042c1ea83cf2d5e43247b380ef238e3084b59c57d0ced5abe01b96af1ec64314b5a90b0ad5f00dcb4d8f5d1ec2014c251941d01de1f24b56c7490e66044cb55c09d00cd5aa6b54843d21460fec943969709425ab2b54c43d2146100c86696a9218e4a1c25096aaad535aac25183cf21655a7e21e83fb08065abcb5490a3006e3d8c86281bd04c20e84077969f079e30b4b5990b0ad6b06f41308c2d074203bcb59c0532a325ac63b080950e355aa685e969721995a9e2af928709425a9cb4b96a91ec95a9e2af96a71ebd5abe21e90a3006e0fec20184612d4a4a1c25096ab2d2e5ab67af856b07aa0f3c86096a7ad4e42b2b55cf650ad60f541e790d32d5342ccb53c2172c165072b52cf6104c20f541e790c9215e5a8e6168217172910f685183fb080615442a183b500265a8c21e847908c20f3cb5383d507da5a9486984d321915a9e85d864921855a962a883eb07da101cb52864909a6435ab52c55f1ec242bc10b960b29295a8e1fd969f2d43157c1e790b11ec642f410b83eb2c16101ca4a569f87aa433a21ec543076a004c2a8863721460fec201969f07aa0f3c86990c1216a33141f583ed00a6432420384c901de128cb1b843cad3f428c2a183b50026154431b83fb08065a6c7b28f5f07da0f3c2648f5d2d3e33147b0569f81de10f45c39660ad37157c01b8261185a085c3b49459101e1cc404e806b001a044a851c10b07f6100c8518dad1b4e0f541e78daf1b4a36ac2c1969b0afa12b400980152d3236a407784a30cee18dc2a8843b07d61f84203969da3aa0ee2b4dcd570ad605f46d991f70d361d9c4068668a14736b46d390a3095a00546d584611b525a66324969789a61152851cdb308f236aa76cc2bf059e0b4c76c4ee99dd2) (ReplayFast.packedGroup 6 0x386618f867295d7167c5754dfba15a511a6b5c70328a924164858905097a241a60ac34706861784a2e4aeb8362180c4344a2581064c5a50cc48f255d24be31486312be523a65128a1891cb16142b2820b0b49237e2b885631ea11c9601f872491b73b34b408ece91b3082c8e648d78d0a166a392c7250759235698b92ba8b0f46bc82340578b0e015a469c2bf2825232e23a845f2275231e238846f08b644fa0b6c16d212d230e8678ac0917f06ac0d481a7125d22b60e481c70da20d2a455d5852b39226628684e690f72b341ae89ac90ef38c4825840120d921a638494ca8f4315cc2fa479b8e1a4ada2abc70d2889153613393a689a3181426892d88a8b13f439c44f3813608a471043a9acf235aa1d3c79b0ec50e8e387953c85e71a2417942fba10a478c834425382aa13e41af937082ef3054889910707e24482094c60523cd00a670c8dfa804b3fc47a082552065007e7f88f4104a638a200cc8ad2a0a009400f80192c0e239200cc01f0aae00a42a280190a9a19d40908f0724da4e5446a402591b6007c2ab854507460ea425c84bd004a3a0446b402590f600941a6963f228a232a012c129003e0ea41d182fb0932042c279815515d61d343ff81ab004a006493288e9085a21a421180ab02ee234a17dc8d911b504a609488db0a3e007c1d183a9092e566a094c8db003e155c2a283a3074e0ea433b849911be4c8c9ca84e529ea053436192a5117e231c461952f052204a4340889906560beca5987a08a9b0ea400f83a3092e155c2a28670874b468477e84612275034622d8ef8803f43d4472913d11d2541446d84bd074a03442a6870709de55dcad380e30b3a2e4400f88cb0c4606c4913882a8a9b541446d84bd10ed0346a8288db097a0e942778025003202acad380e30b3a534c00fc425003e153430086030c0a0344455952f2a760804146513d885a55dc1d2512da04a40a41f99032a1eb0e940128019085602aa849d09308ea117487a429b8c860a6a894c493028d3a2e2cf91e69cc711d482645538642051a1d2d5d71cc615142a985f507460e941eb95d70c5e398a73cc27704e60d941264e678e12188a731c3a3074a0ea473c913d22520fec7318e669cf30e941d4912d22d60fd474584a31cf1398e2518e62a2530e8c1d283a7075244a289ec40107e65822896c3a3074a0ea489e84a3225958261d283a7075239c42518e7cabaf541446d55bd87b64bfa88ac3f52229568e9918508ab37239446cc4b911b145ae1d283a7075245ac2519156a3fb4e340a4513182aa47f2894d131094644a28e2c09d17a145161ae88bea267128c20550c3835205540ba4e4ba186392c1fa90aa864f56f47a6419983321bf214dc0f3064e0a6c8e2926a887f144c288843e9e2b0b3c1668f149cd34514acd913307f639a28b7d16f2b4644cc1fc8e688cff4d0433f559b87e6566aad1c3f107fe39faacdc4011cfd0e4e3888392915b0e941d188ad07ad233e2b881d4915b154cacd968d20fd03463028603119e0344456559b87460e9c82783f320cd56068fd83aca5c31bac37086baa59f0afc7964ee9825e0c64956415989e2056276cced91dd13e863808fa09fb346ec40185269f4302f4301859f259d3a26173820097173e8410b8fd88ea31d445c54e818ce2125a735c1af25c123561d183a707523ca4837908720f2132c46a4e499c923a62476d01b210e0afc7a74177813a069c1d183a5074e0ea427f91351d023a247358e7502ee1c0c1ed84a308ba23b446f88db11b21a1c9e55577804a0064055552f8b8a569a67dc09d19f5034630c83a5074e034420f4469a2f64504234918aaa0b0e941d4948aa8534fac9959352a39703448e545ab8a7e152c2d595ca828b0c640a2434fad1e0d3ca144f69836a1c5418892329d5b3ab41678ee89d5b3da475682bb1d3d3da615c82d11ed144461fa911089bf1bf426f939ea953568c28654a78af2431aa4fc233248551f620994a0a73f193422a537baa0a0ce43b7532f86224a72996c15f2b0147f60d584f32481269627884ff09f62692752d31d0a1128164ed8ea5140947662f083370499471ea3a8f869d4b4e7c9934da99d4a36a28a7c5d30baa1bf2873d1f52a5d33f629f8cfca16315c485850d9878e04ee349813aa19f566c57c4ee39e2a3aa415f8ee2a1970b24161911ca19327cc25f89eca18f3a0c2ad85d923d13d769c995671eb9322e2a08c8aa1834e9c1c786fc8483090430992f49ebb1c741444135826a3d7285fc36904ed42f61b480ab04ed42e632484549f1b453cabb8f8f0abe3e32858c041265a0eb2857d4a923193bd69bd90af1dda11d477a50af88ee11e488450ada7261c72513c4bf0972289a849d0e708be43ba746cf0108e23bf2743ce8d1d0e11a474950178b2a1a1c1e650058a1a1424801c4d30939112622485089d573aac15c8f669faf0e941e396389ec7031c06083ea889b0e941e38135096611342ad4f6184ee020413840eb81d61d723a3c4610e8d31062b88c409ebf03141464f5d8d0e12ca798c1ab09e6149a772c58f1dbd18862f684ff0c413b861818aa89dbf04bc7d1477d8efa0452420c8411ea6097471d4edd8d264cba75dd021057a3b526d4d6731f21369e269958c9b4b06d40a24d7f8476350e367834a8e9301443a4443580a60e848ef871b086a5072673d6672551))))) (q (q (q (ReplayFast.packedGroup 6 0x68c085849a90a72e14342c685196e100c5d5468587fa0ffc5dc45c18d0a1a0c37993210b81214610a82132a39213e27892648f3f0de438a864c8f0f4b6c65046d5894603bc26187ed23be1f7c5fe40cf8196033c9c74621891653ea054c5750d66201a00bc8bb002e108c054443388064152196ce031caa0afc71f42d985a63b5a0eec433185902a63c380a903ba0cb442841dd838a08843c3886303ba0bdc014834d0636215ca6287ad10221e7c45841dd8f0e02a4aa681c51e0e2142054c7870c4222c40e492a510aa02a416c81dd0daa0c84428479f8b3a399a16cc0a903920b623c3c6212b0a1e1c04f809d2cea21b23c3c1c90ea337fc71382bf1c790b6616c902105923cfa054c1c9038a02a236ac1c90d8740d47a082bf201918862ac85470c421b5433846218d86225488985bf0c411b0e2a385590ce200a45c886c28dab0714b4482208d8b06bc06e46c3ab0a59d41b746218ab2151c33840df9aaa4e946c440a99f823c7c15f8fd4802f22c406f801710ce02a40d780bb0e0e1f743e9873d0ffa209406e852708065012054c86701be2344976801711621c1c054882b280a0fdc1fd8bd089e713fc8e242298c0a1882054c8b111a206bc05d873b01ba1c1c402852707f24bb2011c4410961005e06f82290c3a005cac29674802f18742a380230aaa071c00b80a921ea21b2114c86701be08a446881a711c64ce45c888950c3a0714b3588eb1fa23e82252ced51d7e0afc74e432dacd6444a114c0df00520d3485640dfaade037c11488e3005221e419688c906ca2312196c029069a3fc2114d56f11c6219c06f88790452231445688dc8453229c0d78029069a22c404d87512689037e433822911ce008c00b84a50d860e04aac80df0e6e1d3443c8029069a054c9fe40df835e22c405d80df01ba13cc04e832c89e7071427946c3864a0da401444f38c5e3f42252d56f11c50cb6437932510d508a6279956f00520d34458884f10b2218442981ab02a608a4ae7935307b21e243c388050fb64ae43cf9327065a1b5436186c50a4e14a442f84ef09fa1294272885b08822172279d56f116213cc46688a110ea08a40d3809b26a64cac9a244f38046005c05488e710fe22c40e3887109e6227243fc029064a0d9c458942910da4fac3c492d1264a21fc0ee913d11354fae39d809d27d550a64588229013e50a2ab7c42911cd5566055956e8e4f03b439355418f3a050aa9ec5750ced30be02f8c2eaa5f16e42d7855aa5fb1c1c97e552381364c529b1c08d0bc6092236bc0dd0dae4d8c39a4f599f020b047ac550f819e00aaa82c3012afd532e2ba848d0c921acc33a5427891a509a000c001001a045a647cc8f077952ce2a7858f0b1a018c015433986720da21a0c6c9068205928d5c6e70dca076c40a81a5235604bc3ce8c4f0405529e91c93228c4306ac310546f8de61b9435c5465890e4a22393c1bd0e4d5156281852f03164eaaa22c64909124a1a2d4c58f038a15d435786a92be617842ad45a78b5214c42d35413806201aa863c5912bc5006600c90c6a8070064a5345ab803216aa9cbc019272d10f600c843c8b6300642d853ed80325932364c0190d911a2e00c868aa7670064ae5415d803205729d6c0192bd546a600c91a8a6430064990537780324dda973c01925cd30fe00c8c3ea71300649c453a780324fb20f5c01903d54e3e00c93aca43f006490f4e8380323a0a98fc019263d4a7e00c938ea33700648cd520d80324a7a74bc0191d2d46e600c920c82670064099479d803246e2015c0190055156e00c855a8db31eac3d487950f3a1b626fec71d024e37f4afb53958ca2135422b537180321aa42f0964ca5b359fc79f50fd838a43f47ee48d38c7e234a0ccc197033143c62a192d88a8b06ac2a24aeb86162baa465c4711195399e3028e66869f0e041a74ead869a3ab25ecc8152d0d0a4e0928292919f43c45ec42a18ab20a822cac041119d03862ca80e0a6d351945f24f278ae23c9a6d2c3111b494cbe0d695aca5ef1c2cae3454d81021532953c01904f222c4953474f85fa1d3a920c1ab24814b662a59558a36b0bdc8da4bd98bba2f62957c30728dd489e10b95408f2f0dd43cb42a18d1a0a82597c501165d3dde23c8f76a3cf033cac1513ba5a6543a1d4c3a91e3e3d041068d54a1fb15642a386b30ce1388671082511bfd230618a913a805300a446081c5043e15642a388bb10f20d7487e9047064219c287ec1c9235d00a601488c89183230401481c5112a43f48b5cfc522d63d0a84bc3f71b953a069d985269183225484b88c110f222c40ee8029119207147e2835d117522ae2148508805300a474088a70a8e155401493691d0217dc4555097839207140e3834506861baca9148ab838e3fca014d6931156229c0149096a27b07240e2932e805344f445881c9004607140e38017068a0d0c05486eb032600a417a889503ba23028b5c2091b19425e1278023002e02a484b51458b3e188a89ec8bb114e0d54462513b8392071494e5121826201ba889c1c51fb943d62fb8f32a19f02f497b4fab8616167c4344b8b97163eac69050ad90f202744689403119122c60e381c511624954a9a95852cd259d479988a6a12f071c9e05069a2463dec15f909e9fe313fc99b4f07acd63542740c1c726d259a413846d98db20b6a456c1631159) (ReplayFast.packedGroup 6 0x193494354ab844a0884a42cbc707ad51c60c781a101cd51a629f8b4aa3e347c495447f58fea0d2aa14c379158e1d7418d8146a8470084069475d91d21d72a0cc13125762da49c791a2a82319540fd53fd8dd60ccc17a4bf597ea0aa29f9c0e501c606929f5c6910df94ece375833305e13dce1bf828923d201649af4f5780b20802750cf731eae0b0475053a5819a4e3c0a153a1a72610ba9cfc75707ad4dc6307827911620dfc38693ad0df94d7e4688200a39f11f460b4ee3982e120452b4cb78baa2aee365855a956b4d7c347855a95533b8c65b95371f650dd65548ab515c225dc55c8abb06ea02f48e7535987ae108c9545357833606340a45353a5ea1b94a5a533d8d9e156a995c1b5158d4b661bf8bb9249942be87c90aea5a3040494352c188ee11e4239914c8d231a44346855aa38b09e4458837f047e0cd48e252b982ba13aa947c2791162185c30993ed28c5496e2ef86fca4b31aac35886fca49f484ca45521f8d2a1bf290cc5d90ab5485637e834b11d61a52893d58b1245446e04280d2a1bf437c90a91270d3e446a90ac69d0d424472871c6e90df618d286fd0e321be1a6c86e5209975617f28fac551055109160408c1504893a262cb8e88a3df076c40a88eb05d62eac2ad51db9132141a8e2c79d0349282650684bd1411218e10e92988e4b11dc67887250f7a003443151c1a5a610ba8a7ca0f06be259289ec51f098143d61639414a1cf03ec68250d18af617f22d3d3990d36169c3db42a38546156a863c41f085d2e662b28b98815b01140564b9997323ada860c2df289142b60288585282140265b480ac9ffb52c435e857927593f462bc85fc9f8303ec0154ed99db24b627d0c57d0912508a7acc60320113c3e16382cb1ea9090e14e824300553c1ea6c8a3d14820c0457046078c0e4e8277cc15d09d13b6e36484e49db30b4c75d4ed79e9e3ff412a90849d4715bc01e94c09d174f648194e55a7e22dda71fd6130981380e3f884c087430e741d0905a913b4fb444e4d1785a64472682c8eb0551138e271819899df1b242754ce39e9a3b3415e901899a30c7c38886ba997b0b341678ed4996f3b8c16982bd21a132be0af815b0055169e40c85a6994b15cca174c8786fa04bc0d24c73804205848f684ec98db06cc06281a498d73b647ac8ea298cb08fc0af933d23d131862bd801898b7104c954441d8ac20afc20e4c55857e51a232ac05d00b20692083c1070caa523261ac217188130be2b091c0931715c44c54c298ada4b0214cc2c10531306e24991a2982f305c60d8f0f08f63be260dc46308ca3c0260bd5af1e31303e04481a498030b4cae14bfd9eaa422c10b8d9e97f70fac1f485df09d12fa624694709047058c1a483470e3a208c99149e78c5618cc37e479f93f2279c570830113d106460c8879e9777064461745a9832216a25dcc191218d24be0c8892e976706449b84baf832258025d6c19121cd2eae0c8914e89bf064426f4ba783224e7a5c3c19121812e160c8967a867f064419f44b7832212da5bfc191182d2da60c891f48c9b06443264b63832257ca5a5c1911db52ce60c895cc95a30644b024ac7832232ba513c1911835268e0c88c8691d706449ab48e78322487a080c1910201238e0c8935891bb064490a428583220a12468c191251d23360c892588d53064435448c9832247ba462c19124311dee0c8877a8e43064439040078322001a37ec1910df906960c881a4917730a4adc475d8eba2882453c1910c9a521244ed3ad0d75096e2b0825a91371d8c40c8eb690ff12fc25d8ad090f32b2425e8ac690eb150c2e3487180662bf2437c4bd15c121b6019820923b5219e2b68cd090c71ccca0948618a9619d20c8c19129be31b242fc03327c6493c42d485d88ba42c242dc03300a20824035485980760eb242bc21d29552156010824a90a7493ca09475d944e28c23a1c7430eb91df62c683cc8deb128c28d8b8728311b9e18f8368822701ac3a181128a3b00fc3be451b8946482228cc56f057e56fa28bc9a707bf268c25e89aa845719ec3808e8a834715442a185f88323145c28e8191034608ac28c83df194a10bc1e980d5197a2dfc6718053006a11bc03387330f7a4f8c5fd451987e231541efc3d50457068c63083f118aa08ac1e78c5a84572da442a81a318c231cc0c8851904564fcca758031042206fc029839f0a2e147421780d500d21cb48ef949507be1c6c0778c648a3321540d18c6118e6064437385170dea1474a67862110a61adc21780d518d6215c28d8519181e300434d84cb1671215e0298d17006601a4a8387330946207c682869b291d21560d18b4a8df31cc4a0941a38a321474a5e81a307cd1a162bd85f88323064428e85190d0a0f9c63041918df210b40c846f987e20fdc37c86e7196e0f761ea863483230fc41fc861d0c5e31cc5d38b6318e6064462a8b6917d201141e781bd0aca00cc3e08c5b0b4630d41ee881700f610d4a768c6487bb0e7c0de85650b460f7440b46858d0a175c42a8c608dab014c36a485587f22e9c2a885490aaa1a14990880a90a715842b28c0e8d0b1b9c0d1868510a633bc1f88cb690a70ff41fb8ca48d0b15042aa855107aa4eca0d1c5490a321474a71924907d21a1400d94dd24b6214c0d18403175a2eec5d7856707aa31cc12d8bb283471a142778bb907aa)) (q (ReplayFast.packedGroup 6 0x4ebc9c456dd9d063d7a825d04b1d8a3d147fa853920ad07d60fa855aadb748142ec826ead0b1544b4256d9893e12742818456adaf4b6c2cc913a92eb11644ba4ee7adae0b3415b8ee6adaf428415e8ef2adab3b447a882bd20395aee16f88eb0b351d06a788740abe3415caf8906e9c17382cb5d8f8b07f2381ab5dc3f107ea3842705ce0b1f0a0ffc7cf55478d562eac9f648299e9a3fec71a882920fd548e133954698c354d46304c5580663152121c1c7048521c610b8870a8070d7ca914019aa6a00629e0d53528050d462f68a4a85df0d44177534fa7824d3a539c35b14e50d461ad8350aceb175c86854c18c165302a83c19d2a0d50062ea87a0a72f50049cb50f18aa243c20f5d53503d53a5ea9a8e96ab3b194cb3a53e38e025672632c0c918c931b61bf8c6c81c301049f1405f80be0382a9ad535002d534e26984830a820fb4010854308a923460ed88d0970f165c37e453b86f22e1a21ac53b08692e161bf8b8480f3070403c474f86ae1d3a96ec70125b9436686c8ca0a58313fca694451820a114259cc5d31671166e2f9842d002e4c84906859aa2834f24b5d89a69e333d1482a82611c590a8e74e8ed304c237e20adc15b05453bee2378f189d1b3bec9608e8c9df745048a3847f1df55b4e7e990630a3641dab68cec51e8a0af480850ad885a005c8564f1988ea3c62461c34f1185573e82b8f4505a63b12aa4d07f209e100471a4f65859e0aec7b2413385e2552409942edab9e071417656cf89da13ac241850ca39f09ccb65824ca27f119c8e7913ead9b006c0ff56cb84e60cbc13b5191937a2c5c1ae8adc9ccb39948c856c9a0f638d41fc9066ad8f13b42418ceead8b193425956c384720d2a50dd6bb13790a8e01482a30691284608181a493ff31d42008ba282b327fc50d8a1113be056450e56c1a79a5482b5fc0e52b4d31e6010815f18f11ae638686b8ad7b17c47fe44b782624d9c37b84b6ad771404598431d863a0da2b5cc3f922f15ade2868844ad6b1c7442256af984a3bbc7bc82bd2139524ea498e0ead5b1b2432b42a384760a8c1a3568789ba1422885d10b1b7556fe2a885e12c0a1bf2951d68724e1456e8c38fad22b654646f250ada41a56fa752d0ad1d4a127a698d2a31a620fcc69d52a388020fd46ee4ee381120932226cd991f9e08247a74027804e113252bca571dc64a8c60b56ab86f20c8a9cad395093d5aa61a78a0ead4f143426a849ca217447c7bd965522152e9e0808ba6ad4b13fc4cc56a1a3b209cab4fc4fb16195a7617c89c4956b2ad437e45ab8e1a16aa76cc10b1db14d3e5398a628b2b168c9a78594ad373b7c0d9865518da07fab4cc1b32d1f04bc0a156898c1e3c82b43c6eb156959fe184830b14c159d619982a6ace7022c1f451a98b6e156a87fc4ff12dd29aeb398a6a97db135428248c5918a46a25b6cc870d220cfa185c30506162b82539c35d12dd29b6240846d21fd0e16382838494d329a45368a7b097629c2536d675097229ca534ca6d14d229aa528c81516de08245f74207902a2db4106820716b529365268a6105fe29425b6c81516da08245f6567b897a59944e7567983b607f4468c81511a121be523886f148959d625f8a69897a29a23c3c7871db959ce27d8a6eaccf08247e2564d9ef636ec10b911e92ef4f044c1435986b225da4bac45325290d461a8835f12e9576e1a4815b1a0a0d129f0c16102be1b4a856c49f093a135c284500789fa259279dc50112c13ce627e8a22917722ec9f044b7896e12d42ad4ee19e8a415c15f90109c2b0dec0d249f98296363a12fc9f91dc1095670a825f1c2a0954803425184a2359a72fc043158d361e02f8131079909461288d869b03001c080849c9aa702248f042599b02354c12c8d5a9b03095412f8d809c2b576c79c4db5842242b212ecdb51abd095e72f8e1504ae097479d48618a7e21821f7c08b02ba0fbaad3d5a726ed09461288dbeac73282c1af8960ac03580472f413786fa156c34888eb026d172622f85c880af0e7402b5637a8c618d2b0ec1c7027a001c02381a500c602240155613974631d41308be49dc31e7c570830b1dc1582e27f8848ac035804b4756099e86410c10b8d8ca72b4e5424e56058b161a52b00c35f06b22be2afbcec305a6411a9e1cc3104a22f929e0c35b06c22662710d3c11c42097412b8f2ea677093c99d93c2908321047a18e2b04c24112af9d3f929614f0e61893c3174557ae01f8e9cabc7093c1b74d6d8ad635b2aebce270126407a905cb692415573e34882f0a4bf06d492f55cd83361efc14654e581125392ae5c0c9253d571e0da8379243a2b94ac155c389521bf2adfc5e50ab556e6ac1821eab3f567c284552f8d9e1b2ca97554786f20204aa38b86ab5f268c91855a78086051a353c7010d4d56763818b4e8adb15b42b8919d1f7d566e1a586cb267956162ba8b630ce13c669608f18a9ef308c6d494f702f9560e2c78b4aaaef2d8c326849caadf1bcc37286ba8b1b163425a4abb86f61bf44628abaaab31b2c1a5400980122132a85c6eb2a15554e9d686b6aa6f2eac2fb42478bc2091aa85c5e50d21541e07f8d04a9db1b44a8554eba75a155aa71c579125e19daa6fc579191617daa6ecb690161533e5b18784a98318249f69552a97b4aec34a54b597760f3219bd2ab0405091e19b8246a50f) (q (ReplayFast.packedGroup 6 0x3f347a69081205a365c02893f4a3df5d649c750f7836a48cc38a86e526ae48740a4812d2bea0a341bc814711ce4d8c98d900d87a6431a655c30128b52c2e1e4806293df27bc57084bd13e5293665593008bff2e441b7424b8e0e44c2103c8bb2cca092c2df85fb2eb62b9410383a90b1e5a6c1258b0b28da006c2ff92a506ce2b940a38a4d254a1bb4ab792012aae53d2526d2a5038a051c1b791ef0d5254bca7a436790825c6c1b345ffaeb60ea42c7824b1616007400881c5028e49ec2ff900d07aa2932806d56f0c264fb40904a4d840e035c2d48a4d25c628f417f8a40949b0dbc86e45ff87525d6c57282070b1e5a6c585946d1765092e1d4858f15ca081cb4d8b0b28da018400d975b0bfe59b493a9753049607cc65082491e6621bcb3f929684970ea458585ff2ea6163c2e385752eb62b94103969b24ea59b4a36801b24f647041258e8b149a4b8c7a090352e8e0afc197900c8bff0ea42c78edf15ca081cb4d8b0b28da018400d8011038a5d6c2db90f70de6189c3078609241a48042ff81fd05da192c14f8f3310de0d9c86e50f78c5e0ea42c78ae5040e5a6c585946d00c2051cbad90f719422ecc534886f2cfe38a48198401204a12541b79746a1ef2c2c21183a90b1e2b94103969b28da5d6c06b8e8b149a0f547274e8b84be3a2a585c3a90b1e3b7c0a4818d15ca081cb4d81c5028e5d6cafa930116164a942df85b921ee47a4a52975ea1ef43dcab7575fa3d216a49c5836f108247be52590dda35a5d1c86e904696170ea4980858f15ca081cb4d91ef23820ea42c791ef0b8e15d4ba9975b15ca081cb4d9275260257d40e2814727162c2c1e98ca114d2472c9c74b0b9d16210478c91750d3e11d41b3830b047e4e3c58551ef87524c04afa858f1dbe05240c685b723de0f54baf51ef8c1e163c0e2862d003247bc3469318aebf2b9410383a90b1e5a6c76f8149031a051c980860f23d24e2cbaec4232e392ece1b788408d5f2ecc35751cb811a472abadc8bb036a0524096921d2bea0ea243cc87915c15d6663c836ca7732d8c9dc57579aaa3cb46c75665acca40b2baac0230a115d4e2bb929891df028c04f88ee9c3f1a4455d429781da0a5a694d3490ab5083e694820f0432083470f5751893a127c25494a881af163c06b574f8dfa2ee434a574d8036059432a525da4ba415a728cd9d1aaa09846924e1d806a019a694ce511a52084470e4e0387a63282334c7b90d36380a331c6690a66198aba5c1cb0e495d265e68a16accb365c1098f4ca1ef192c7414fa38caa4c022ddd301003a16ea037c7571f4601ba357c6af16c654f22cbd1dd0eae12bc25885971f4512d6b3281fb25b607f409c84b4a1970ad479f42c5a1963de41628fb2a1bb0b247a14f6f9ede437416790f6ae8f46b481157458552484c09a57438bda28daad0d3f124265902581cd05242603ec24d435786ae2c0a4c0d6a9130256842cf8b1aa34356b41c59517169921ee43d8b0ca18b03b407790c4874b433478882bd1f5903468d083a508e60342ba0c6b116c65d0277dd3f106d13a3677d8e8c95f72bec58655a1ad5226042cf95a095f726b41a98afa9e375d0c8c284611e355d0e22f84791e1942a65d587a09f1742a47c54b2f965e269a7d3c15d2ce5098e7d38ea908da3eca12bc26304ad42a68a682bf21515d063699258ae7b5cf4b9fc2cf21570adc855573d9f220aec7ad4ead9d5a31aab9dcee71ef95ce638c8baa899f055426757378a165cd60ae84ecae673d7c9c9957aaa171bcca8552bd8a7e4af2b98d0b11d895c26b848e9ca27f42c47a04a1181fe284260bc42d0bf5295e52b8c1708fe44fab3bc70f2ced5cbe34486b68bc317849f653518aca4d440ea572d97564812b95c7df2e455ca692d83e6998b33142a89696974f138c5d3570b9d8e5c2c83257278392444c787c4a511053856abc864b0207040c07f8e15054d3b067878f411d820b4c81a5725abe21a6cacc4b578a122d5a9b0c2cd26c15c8e7a38f4b16e23cfab90d6852db110ceb908e2d08664142b90d72107fa0ffc71d5721a10a5c7e2008e36ae3b1c7443b571b9e660cbc4205361857a403a43bd36110ed5c667a19717a16240dab8accfd2a8d5c4e23b845d1d95176e2ed85df119a59b2b88c64b0ced5c3e7a08ec1057a4032801d003093d2dde9b1836516ed5c3652c8b62a4b7176c92d56eb849e5baa3fdd5670ff53c3e7878e9d05923b52b85c2d31e8d5c261688f54a93723942b2949aadfb5bf47a85707ac9648129fdd3fb04dd5c16568935eae0708cc1b455f7abee3d0ab80c35f158140567a49015057e41bab7fd59f09390aaeb6582aaa7774eec71045e18bc2177492c56fd9da20b4c84556fb86fa1a245d555478d62551a252ced909495be638786b6adef2eac2fa53eb86fa4faa971d0251e824b8c79656ed9e8a0fd47a45361adda4d8471d56f5ac8214223fdc7fb0df95bb61f996ecade7559c1f583e90d9a4962b78c70f085d49f6380927caddf559c26c86fcaddb0fec71641f5846e07d2b70c0412dc15bae9b18f3290eb152c43a56e988c645fa223c4471db55b969ca88cca397472c21755e5abca5b94827847b20f54b8e9719034adcf09bc2ec87a0adcb11d42389050ad035a0446d8479210d56a659c8feca36b46d4ad490310d3640d2b71ce8305195b8601d8dfeadbf) (ReplayFast.packedGroup 6 0x49c41e4925f085a005c9c7848d1ec215fc1b48d7f1fad1abe726943b04e51a3624e84ab2ea11a2e4809521120d16364ad932712a912ee4ae8a07143a3ce4424443da89e42c487690eb07ee43921b3cb6901550a8604380d2826f10a409b423da27e4092103d09321d107d62c6855b0d165b1209bc00f028e4d5ca06823d0b1e04dc41481fd0c564b54357843c826f08f42c79357028e003c09b9235260208042db92d50c1e4c4c11a925f03ea0a8402190be826f08f42c7800f028e047c08e925f040e097c36381ff07aa10b400b85b70c5618cc09b944106ce09ca103c3d50b6e051c08e811f047a163c216800f09761b1c0ff801b0c5618cc10380ab0d1a09cc57b8e4c8977003c0a3811f047a163c92f9357085a57d40fe801b0c1e4c4c85e427d927209f44a084bb12951b1e30796de83eb10b400b81f525a908f62df823c8c83365c8409019209e3d3401a88d28b973d6c15a8f90847b172c0a3925f001e40b412f91f3253a1a3407d82ab00861bcc375842d002e16dc11e86908b9719041ea85ca8c83051c1d4925f085a005c007825f0b6e16b48f9929d277a1a34906855b0dd603ec3ae82ab023e08f611e80aa8bef42447b682bf21dd172e2d685b7028e0ea49ab8f3724be5034572842d002e003c315863308460f4c2e589ef0eba04742fb812f23e64a7409b80630dd61a34155823d271d17deac285ad0b6e10b400b8d05055e0da455d86eb2c0a48542dd8e4e8b974ef425b948b242635fc50796a914660da4a9090db07fa43822ddd55904ce0d1a253c23b0ab508366c7820d1f8d10f6386842d002e4b8435d8ad1087a129c0fe423d810608f42f244cda9da1422253c23701ad0ca6307939684fb12fc25c8942840f16b421680170b6e49ec09b8abb0b7503c6570887f10f1003e0078f6f01e2026435e40f19ede003c45d85f713aa46d404cd1d3028d01ce00e974c801f46b47b785f7040e0f5c2158421076e0e648df8ae526ae50340db92ad190e4aa45dd81231aa255ec43e88811392274c47e89cb138e273c14683710e1206b428a8603017a4b5c5e6868113861f5c3ee87d30fb21fac3c587b10e7a1ca441286df094e09f497c80dd00e60ca4a0285cb0c82133407880510132003c36351ef888212a4b9451ad8852081a7b7c3d50b3a17dc10383991ede10ac2df85af255a3ba42108edf075227244e389d311fa272cb4e94cc9edf081c1cc85f7237e2b949ab81b7255a321c09695f5075227544e489c7139e0c047e1902d1b1640947a084bb10bd3a2e81191ad25c5399e0578a13ae3a3cca479c0a3013e23ca2fbc5f7040e0e641b7495387e241b2453c49d2db2535445345f7840e00a421485fb14250bb621485fa840f081c4eb8e8b1ede0dbc8f78e6705da254c35e8579028e4894b2585f6a44b005c7fe85d7015e53ec900c50d269547be0a382ed12a61af47b78e67040e116424684952c1e453c6c68f43206e217c7e293590bf5254e90091ef040e27547b789c913a20bb40a38953247e273425f84fd244a271291fc459138a0d7418390df1ed61254903d0b121b548067b7836ea3df3dbc176820706de453c8f790df21ba2b828f7ce67281a537c4978784a1ef39bc87b4e8b885a3a2a8e2c047158d3dbe92f8e8b8bf6399a162c2c51edd399e7458b911ccd0d4e1a98ff094273fcc50988409d173a2c733c36f1ccd3a2e0a38e6705da081c57281b5243a052409691c51d16275c19392eb004a472e3508a38a38b06d491986e113ae005c51c91b5236619cc1b6938f069602049eb50f7ae9e0f5a7acd1c506d9399e1038e671fe6275a733c029040e284c4624cab9b0e0f5a509c14727160204b5f48c59082275a33dc1b526ed0bb6176867b0bf50bb633d82ed0b3a4d5c10388c51722284c9698cab26363ccc4e889d311fa27244e181af0c0a399ca64882b105a1cec3d892b525f205bc4a94cab942610940574a1385da2e44462867b0b3a081c5098f5913a6254c65589ca9eb30dbc7f94cab8c064b02462c1471d164e2c1768b91040e2312509c9d1145e258450596391eb2284a357c1c70d5d23165d989d6905310b400b870d254a1a2435d94f50c96231233dc5bf05d90d9e2f1887685db0bb4945862f05db0bb487b82070cf6481c097813106cd19ee8e582ed21ee16741038cab015e3ccc70189d113aa27244e789d311fa254c25e867b298e4abc4144caba39602bc65551cb85da4d5c103842d25aa472c4058f3313a2275447e89532cf6027471a51cb885a43dc176820710163ccc4a989d51392271c47e8301013a38a21b3c36713a227544e489c7139e0c0425e902c86cf097c01242ed85da3a2c94583669d17071c9ab81472636481c0218a4d81021e721b3c2ed21ee051c103938b1956380c1ea836713a227544e784bd2a910d9e1e9966d038e4f4c1b3875d253a047c08e8a4d03e6472c0154caba1ee081c6558fe50b8e15dc74589d51392271c180929685db071c2d685b723de0df409792010bb218b4313855b11d60bb2900c147085a4e2c90051ef885a051c9c591ef0c5e32ae87b859d040e3a2c4e889d51392271c4e788fd035a32aa8f7c42d028e48f40c7938b23de48061ea975ca3df16dc2d681c70bb218b4313855b0c9a4a8a87bc147040e06d490e923f27ee0524919812d0dc21c54afa88752cd643dc8f7875d284a)))) (q (q (ReplayFast.packedGroup 6 0x3540718b2f158e1164b8c49e1ad0a33f44f09706a1d7395c67e826d00520f5c95581db102a43ac1e1842f014a029c0d980e3263e001caa050ebadae44eca9850e9859e42c482b4befa5a6511c2174b2f902a2fc45f78ccd16dd26964d28b09165d435e7a18d8d0066435a872cf432086363481c8537185943865e38220a1af3d0c8218d8d2d4640e2864d46b23464c5c09f813d08b21db45b450bf8d222ba285ed0b120a1295e55b934d15910d1643d88c3068a295a855d4b705a257c284ecdff216238b284dc1e70441424e5288c4aa0d3088418b8b4aa063116c8264f9188360f5a7c0ccfd03fd395e7c08e57062a08847c893052636470272bce5704de3e049369031273e3f741b48a231c4649bca395031a60a49b418c867306d240c47ee8fc39c46288a72bcfc304de3e04b348e57063249b4a04971506d21274ae993109caf4c1493694090e320c8c09783692062032472b503186460b7c1a586ed23d23fbe96d83d69caf4ff41a583d705c6395a7c0cf811f870c541108bc51f2351241eb4f81acd23e0417b8f9106322f147dc8fdd2e0e3e727dcd23503f53e46b348f8105ee2f143398cfd1f223f747cec50d2bca12ea7c8d23503fd3e061378369023e047479183d7085e3dbe06783c508264cb49c74f6da51e3d9695391e887df047408f813f06fe4b4c06492a703d247a4390826f271e174c1f7932d06d13ce67a79083042e36620f9c11d023e032495381f3190e057c9c74f27a4e21bdc6944f23a74e4c6a6bdc08729410326143818d033603249d24bc5a5a62f146bd4f1d9cae0f5a6bdd2df238124964bd809d1249353ea41938e93c3551c3c249a993522782528c37906f6230a4f0c2cf1be608247f749a9859e085c1058d7a8edb29446a7472b9ef21a6c7c041e593c21db47be8f231eea356c0f2872b10b11db68ff89a90ed93c062108cb8940b149c4248a049d6321244f44e87869e2b02720d1b3242612626f5cdeb1c8226e41fa8e4d057e426a577c04915dd39ae065841e82c34e3c0b087209cc34f8c3838b528197032ca874e5797562bd437e4db78a125a1cb53813f03491db60ea90b10ec244147ed876d1b6d2cfe8588b3f1371241e4838960967f42c4b9f477183ca1dc4a4a49e19c0a42c472b4907920e28bc4f0927d14612bbe973814295d35744191468195d22bbc3408b3e93bb181430189dc882f2e7c20b4e4f9d0e117423a83f522d9393688a8e60971702745c54bcd9dba2f348ee4d69859a0b3c7804d57ac4a1354ae189009a9f31448588bee850b13541424c9d8d36353a575c475193921b64368eb0959706b46ab4991958626444b44ac39c9a35a24dccf7521320afc88449a99e4e15bc2b2915093374504463411b9742147c21083d72552128408d895b1c82130c3f987f10ed61ee442c8db7220a30b47ba411b956e2b2c08d8ac293030074a4849018c9a4a22463d64d1ef642c488145018a022592234c8c708d111ee4808e4d130211ec237847122a124066b48981230e465423a914888f7463c23d914289eb140427a89b8918f231c4cd847b1201266e46396e9228d2646af0846f08e242ac7c843df932226a44d583df15d64d9c1e1899a965f26945974e4d9c9a11bc23891089c9b447423d91009af3583c8ee83229a5304c425988cb8dc634a21a2d4b92b1a0d12234c4691196453422e91809ad34464891847522050d161a283430ca2546a6abc6051be135462cf922e961313d428089b6934f2c241ae89a69a531bac3798ab49a4727ec154812b02852f365e6958c996f43245414c0f93f6541c0a14bcda972490a59cc1af268125a64b49068950727d44f988ff13b218147354105820a3c723e8cd690576355a202c7d108091cfe1bb873e81b7027406d48599e4e216250ec9f513e623fc4ec84f312ad276e59c87a093a712749098eac92d33d947dc82b721ad256eaf0911d213a0afc7bc49598dd61bcc37b8ab48207040c15449239c1e3e241fa8f9c9203119489c47eb950625e45658ac909e6248a106cead24264a5209bc95b0fd6083421680172d7a04da3cfc6c909d91abeaca8b1a8b2b01442c286ae841f256404e8900841b083409b925f12b6088c216801713a61faa106c7eb041a093c4ad8594841b1fac4ad822324be1e7c2168017041e348c106896913a717c42f9893904bd1fae4ad87ea92d310046bc480b923202744b5479f92b604dc6a8842d002e497c111880b0be217cc4b489390f3d25a6405824f12b635442cac61d0b2925764ed93451201238ea3591a2894f238c253887c92b718bc09b495597760694042802a92871e7403149398d2247ca440c25f189121fe0428c0e90fb238c694482981f62dfa3f5c223001d034e154801d01a6284220bc41703491f668a789d684b3405c00d94a084a3096412847d7ad5205da2cad0251f8640c47a088df0b0a165209bc21f026d1cf6ac489308e530f1c65b8ab48dbf25a404e89128c0f2b844f589d913e623fc38186068887110c964955b2ea25d5221ec19500c504de21e8137001e0f5c21192db0eae183c9ab931323e11abe94085a2887b04dc9fc91f324be52c412f902d026e348c214814715ca4fe4a589545085a003c36f875d08b20f5c12786af144a10f424384ed0a111b7e09b83d727f247cc0a38ae5001e49c407e92130dbe468c35746dfa7f2) (ReplayFast.packedGroup 6 0x1e842ea8573285e5a1438c8017043a0da41bd90a9062a31e4b02813124023a944fd938f06960f2421e474badce0322294c8c32e311126ac3849e8237046c62843c5928600aa0bacc5126d2046e8588be481930324215811b01924ce4188926906ca49a41a681bb0e2e0c7c1eb842125260edc3ab8cfd09de3f746c38143021625940dc950d140224340d381750e961f4cba48a36837327dc4b2890d034e27f451c8a03144602743a740c982360de412781b904da0e34b34831f06220c6c06480d52422483c9e280c30182031ca088fdd13ee28cc4f094a1260a4e3c28685230892382c8ca8feb1bde159466640c982360c6c18880c902c34e7c7ee40c982360c6c188831f037259a41c6838f06ca09a41bc85e705ee0f5c3ab80c907ae33f4b4289e1085e0f0c7c883c50eba1a5487b8d8117561b4c0b09394819328cc7308a37121a4fa4294880301922044a0289e48d4b4b6c7ee4529947228cc0d78529100220e44fb85230d4a19f44fe4641947212fc25e8a231fae28a2224d0071445106e953828686af0d5c4e0420f83d200aa0dcc0290236083c9318cfd0dfe1b941889693083609ac05280a725ea1e740fe8fdd0372050c048969306f2042c9f9814d146655544b2441b8236083cb4283110372348c90892630dc209bc90793c50bb202149b7420f8052046c1bc85e706225a4c9598cfd2d0a2784107933f1fc207f47ee92b30dc21b8c0da9693062258fc01483d71a4610bc1a383c5270e241c9368449271e03c4541420f82360c4495986e32d260f5c3ab842f2726104c20d83c5270e046c95986e100520de44f081b52d260c4432087eb041e04f45b4938e8fd7046c1bc963f062206d495986e10c825a14153802913c21facad5881b215631aa40dd72515c11fae014938f0e4202241374641ad0a0a9c01489e125a214342728469134a25a43f5458d8e3a09ba224d6412dea11221c2cdcb1e5a358a107cfdd13a628720f9cae1150e25fc56d927d124d05be38186a48237046c0b796691edd05be0b7811b00522784b4286e928122dd4949411b82de10ac0b7811b2d0a33f4136834d036e093c17b83d708420edc6c3814303e62ac48708c4325b63f7447f8459213a083c320831910360e143d787db0b1a216604e890c9037258c04e890a8c833f7484e81b70a3e0c8c69186972df2190426382590fe25664af887b9103621646178fc691ff48d451183cd2bca35e42958d5683e706dc1eb8cfd0842361c0a19685002e09a4136913b07920da447f8903019207cc8fc490399fa361c0a1913b1af203f4b428455024253b400982a9249651f418c8fdd2b565c9451c48ff86d209a413681b7062a0fbc69194ed0a164a44a3b9292823705bc215811a86ff3934abe411b82de046c1bf88ff04423f740db85e705ee269c0a192bb1c4604acb9089df1206281c5658a1e934f08840db813d188611ea47fc16f036e0f5c21088ff028633f46c348ff82de0f5c08d8fef06fe093c17b8c4304de3f745e382270bb250ec47f8af52b56269c22c90e92dda42724d3c9a72bca14ac6ab8e4e9fdf0dfc1104f9d9186395a726ce4d0d36397488891049dbb48d456394230241355e3268d569c9f393caf8845f20992f360ed8815027a11ee021836686ff046c7f7948502373e7408d837f04d60a1c06682890052518c73780c9179a0c8a1bfc11b1f3a05bc0db826f04660f5c23d8323025e050c67e968529e60dfa23dc70f28c61adcae9828d0d0e4b621bfc32315d23b74379924d0519046e1bf802902de046c955903a82373e740b78029036e093c2f382f725560f5c8fc8f0108423a242cc924b19ce0c6495d88dd04de09fc1198235190e4e3c0b284d7118611ec08d4f9d84420dfc014816f03d23e7481dc1b71e0251aca0c4f9d840a093c137823311862f1a7b7c9e106f60da2491c923216255c278ed0b11aa9395e715903707ea40ea726ce4d2211300e3879552978f40dc823971908ea40fa4aec52b2ded05be4ae81c704d617640b7931b010a4c6c0619305271e4c6c7b1920090f34f3456e416f82de1bcc37286ed0df63c74a57816f92ba05bca1d83d687bf3d1482982171b1d05be1ef816f10f2093c4ae826907ae4b6c7ee84592e3209acad585d9044e071c17b9205085e0f0cacc95f10d362f1c18c88ff21d2274c15d8f6f27363cfa47fc9f513d223fc9db89d8978f24144f18a0d276e28d243cc95d07be05bc1eb92db0bb20bdc43c49a793be281c50f93b7120521e67ee92051f3905be9d083d707be1d5c17282e712ba09fc955816f046a0dfc2ec81c7240a0c6438c86fd271e36dc24f416fa7420f5c1ef875724960b9c4ae85d904d609a4902831905ee14340b74449a79a25a21efc22107ae2f1c4ae822125560f7c0ed881504d6071c11a827f06421c64a67938f0092127c3ce93891b6e11221efc32112ba08841eb8bc70e32076c40a820504d609a411981e7175e19cc21783c30a1a093c1ef899101e245ba1efd16f10f22cfc705416fabca45bc56684bb1e721d442c389a702de0f7a5f7d597083d2cbe82790b11e99281616f8c0285730ae49b08f3e92bb395c8758fdd044209b404882f707ae2fbc1db8b2f11864644a5c92f725ca4f34293880323762814212884912b928169728a04965f09b4014824f165e50244f08ef52e312cbe021813f2192)) (q (ReplayFast.packedGroup 6 0x13c427f897c82130b4c6aa40d38ee20a6cb03877100ca0a6c21089610e1e5724b7d810904d2070c1b496852b92175463c837b0a5a034c9368d7e92c301942bd9597021209a40e18a14853701940e1829a920f568c1b4429bacb62fba084c77102b60424b03415b80ca15ec2fa85d92b2e596c137804528d60fba084c06509de1dc40e1857b049e596cacb85f519fa5a142ea85d917be4dfc02283d508b2120c1e7940702121c3c568944128d6576c6358baf053504261e7824f05ee10bc6c083ef080e4b4c0ca818d0336056c872810920d22f8468488491fba283a14dc8c318ae0a6a46dc2df053e3a5a43ed68111b6420423f907a8ee321f4191812f06fa1dc413481c300ca15ec9368143036e17d41b48aaf05c6350a3b8c96110fa070c032824f0bce0f541e78fdd260a49b41918c8705ae278c0db842f080e4e4c48390d70ee227bc4af835d1411258643e81c300ca0c8c0978cb704d60114b29946b288258d421783ef25a657024afc96112c612f44af487d90fa28ac0324cb78af64fea515c3d5044121f6032965b043a28ac032887d04d209b40e1801707624b9cb298befa60a15ec1e78bef085d21f610e8315038601941278bdf04d64c149369635288251ac02280170af60f3c86b8cb7036e565c67e88c3235621f265bc42f07de4b4caae4bdf84de1764ae480648e4f0e740298726979b396c88683f922312f1675782d31e3d2abeb9c85f49457070c032857b0bce28ac557837d025e594c5e28bcd1fba17d438c8bab05c6129465b8ae0979b01942bd83b500223e025e2caaf038601942bd812f2ca64dfc9fd826917892abe5158322946b06dc95d44f589ea1342515c0650af60ed400881c304420c54acb85f519fa17641018a15a60a47a2506caaf17be2ae2418cecd210220c483849e3879e3282268cf11231611b48bd43ef802e0f3c735842e8387070c26886ad0d6a04f409f806507de15ec4ed95970671134603281c307de15ecb3741c39d4a0fbc6218065023a04f409f8047002e15ec1b381c30632574c2fa8cfd2d0a17641548f6d04de07f41b48d4318f206549c783cf00c5070e0328047027e04f475283ef18860d9c245811d29ce0c8c0e182e305be3f742bd80170bce596cacb85f519fa3b6c9cb8bab0e32108426896c9121a259404e81f9a3a238e20e1c0650af63a941f794e7002e0f3c0e18ae916da1b8c37985d7252610bc067841e83870194023857b079e0fbc752811d027e122c22c94e7049e2f34b2d95970bea33f42ec919b23d2070c0ff415d9db6139c0fc815c89a3283451a8a2b142a13444f14e639cc6420a752d4fb00c9393e13f81fa87df0fbc725c3d500c90a6e4ad829a899707a49c443ef80ca011ca7380170af6093c1da862108b2392c1368269023a0c8418a82212cb633f4b42959707de0aa463590e103875b2402581c32116408483c906520de421c6cf864309963dba0e1ce4f1d4a366c71c802f00ee070a752cea50d361d445704f6f89463062776cf51057e4072752c69b07f2398e6cc8f4f2caa417a727d06b202a5082725c0650af617d42ec8c6304411dc66cb907d1f9a1dc482e4d81879e431a635d3890405318e09f8bcd04dd315e81c8fc5207a1bd4807429b9ff640fc8339019053641c2607d0430d36411a5e3cd9f0d36366a0e1d08320ea40740e1906a96eb205462b851b18c52db685f8322968f0df4a074af5a91a152ca484aef9ade5c62528cf472162412219cc1a114a20ce46254aeb90ce3d5256dc2e306661bf2565ceed05a64422453c49f084214ac2968503114d2ac682990b11ea12a1e1bd82a4950708d420d4a1f859e0adc7254a1d9f12429c15b910093bf0d94153466188be398a19cc36906f60ce20e9c63f057e19840e947eb86ba283a039c07303fd0ce60d283390df91d2e24b844908ad03265b6832280cb0324215806482eb1214a1940c981921fac064824f0e9617144ed8c5102ea319a3a5c0650e9609b4934826b019259c410e824f0f42277c50e849f068a206a50ed269043a4c5c03f9349140f230c40d49df81920194b38821d0f4217543a5946b0ae6565c136826b049e277ca0492691c460f4c295881b10f6230cb908ca12bb5277e98b807f00fa110c3bd474b819259c418d874a934f373c15f8da29287014cab9960d124f14c4a77872c8e9703242b9942f2696019429580c900ca1d2c1349671002e15ccacb942f07a614b44938aef090e0da41bd8315291623fa493d6850a160da418a8c0f29d9242e7aa8fd50412367a3b6cee923f110f60c7852e80cb10f467e826d0192093c3b680c9087a01943d080a7014a09b4127821d0b8a322c014879d0366038c1e99541088655d49c78ac68edb48c43b64065819201941bc890a80cb10f413680c9049e019435983210edb276c221cc5114a2319c575876c80cb1c6412780c9087a09ac13687a12d0a51acb3883150552019446190c9281223fc3d085d528d615ccacb942f2d0a0f4c217841f032a066c98e844308aa12c2485c31b13b5240e27c8b46887b10f41bc80c913b60c6c21e48ffad0a5814854443d8e96032421e836906f6276a329c2a50ca60d220bac17508ea31ea40dcf431b1a599c5e3443d819210f43f5c6b319d510f621e93c50e9609a406487a12d0a06cc18a8d230e9f350c1b4443d819217143a582690192) (q (ReplayFast.packedGroup 6 0x41ea19fc37d07ae4d6419f895486eb02140038429004e17c42f980d7002e5034024848b1a5218bc162c8bb13ee0b144af8a390fd6437a042c027000e093c1bf808506ea09ac1d885c304420894055807d25aa01fca359441234e4384101854b055207c61a181f086eb02140a382f7234e001c214837f0b86009c2f885f301ae093c00b86310c52108c1e784b70886120c9098375000e021422191a724260dfc1e785c32c8213d6461824f21ad110e0038429004e021424d850906fe0f3c21185c3049e09bc38e8393a64607c646190d6810b009c1bf848b000e170c1e781f1291602120f8c26b1456318c112408581ae001c01385c306fe10a421183cf0c5218c4248848b0be6093c00b808506f64fc4a5d81f105ee0c54581837586ea25a49e6919121ad0dd643c90d723221cf4424837483e32b949ab8223094e4cb40f8938e810b009c08e80070b860dfc1d885f1002e0212107c3eb00363e9c6bd83e70e421bc42744085945609bc11281db041e20546818ee3010a1dea1bfc0070b86009c2f885f3002e0d1621183d71fae4aa4110433d86fe2b8213fcb9f1af61dea064c4ff1465016e284959f2d59009e00b80070be617c4013934701ae016c73583230d2210a41da937f0026143460994fb0c6218a431783cf13c65aec7568e7501e241ea02dc0d7000e009c02d80170be617c40248429049e18c4314862f08464acc1eb832305ae4fac28680c904d60d1477a899a81931434127826f0726261413f405b802e17cc2f88049027e4d54191869106fa04f431886290c5e108c9f583d70886339c57480c9067e20a402d833d11b62eb41374443920219447f2932084ff339c2348fdd10f60792024d40d026e18c4314862f08460f5c9ac87570e5247c2013c007264a10a42f885f301ae005c318862908461ae418a802726fe53ec1da83cf24da50241378015096e1c742868d05250e3ab444c80f109ea2f32013c017000e1ae42e183d704fe4c14013826b25aa4382013c5f10be6170c1eb822100924d6440d815b004d09fe003862908461ae431885f10be604fc47192350b86093c00b822104de110c9ac827f02b649c45d391e090370884137820f21c11ae62e1822487273ab42868caa800f001c06bc017196e3a543d085d50ae616bcb428d572b2e171435c83d500ca0e4ca0b8ea527de1c3c34386891ee6229c06b824f04de206c1d493172d5201fc9a44ea58ae63a5eb42942f26ae2e2a74ac6bd2c7e034a35cc0170d7232de2f985f129d51ae635c806526fe32da745c651264139d656e84fb15991ae600b86b91ce909fe13f911a8d7317cc2f885bf275a1ae273ac1470d7a15ccb428cfd1aae238c1374e6ba9f6051a44ed3ad0d7e16bc44e4e619de23dec15e909e80d71cc4006806a9cb7171435e4b0989f62c22727c2b121b51b5623086d48113071c044490389fe240a2ddc6cb0b753156a9a96e28d1f15bc62a435b86b6502a02cc0591c9d0f1e34783c69c17147c7304e03892619ca6f5d33b2c2516ae2a785aa97df17745f74d7f83923f026abc1c72431238600b842d11c1223600b842d1119077610881dc8cff1c1c33f4d4786f648522e4c63d0b9108ae289822a9a87069c9844c8f873a323a69bc6c92d8d208e2ee95be883b085c20e43418da2208a044c0890681345e1bc932a99f70bdc8574a439e0e290a57cccb90445261619e924286c30f4c031435586c20bbc1aa898486b70d6c1aa8af8995705b4794897898af50245e24b8b802e30fc8064917813a245a003c0070bf5244605789c512222e2c4b34bc5a4da0f5c95d94b49487290c5208a472d2a259a436ceb310da351a556cbc51fa90d661778aad06b229025f7c2830fa90aee15d8f3e943f37ac50f8e0a92b34a9c0f9ce8323d1056e3718958800f001c0ad93f703e52f86280914097bf13fc67d458b91764a641d441f381a607cc86e8be115c107ce0f980d317be437457091b50ae6171c94c858b23e52f7e0f9825f01a6093c7454a85a40e3daa4aed14112c11dc60d7952c83e707cc06990dc83e7034c0f9826b12b907ce00380d317be2a1412785e7044a09bca008147044a07cc570820511c64c5c22c807f06921dc41ea8b2e8ee312f4701877097c30f548da4bdf81a64d5c112821f0b662f7c101944112b92f7e2de968503d5083e11a820e92bb5b9c11248ff87ae10841e643979cea3a5470896551a6d0e562438d56800f5a1467e81b7000e0de41ca8ba126e601944be857b25761a544ae4007872e59c4b428cfd002e034c5ef86e9036e051c9ab8149000e04bc09688ff29f64e3c1548be091ff06dc21088fe97bf034c1cb9671036e33f4949842117bd2f8615794831186437c5704bdf828e539c47fccab02910e5e0db88ff0e2e0e5a47fd1b1036e5a14069814726ae50345728007055223fc370834711864d5ca068147000e5a141548ae5055e2b8486f85bd03d656e247fd685236233f48df8695036e0524a068bab084223fcae48caa8cc33d343308f54955f4b340a34a8583ce087a508ca110549285686c8ca121821e1a14dc29b1e2a54e47544a0d8f2a4e424bec0650af658bc06994e71742011cb2d9597023a0fba1e3c3c7095d258e055807f00fa1dea27ac4f510f510f621e8baa92c33bc47bd82d322451dc655c8a8515a62834987897a85373bbc68b8f788387) (ReplayFast.packedGroup 6 0x76c40a8ae526ae08942b985b3067e46c40db968500322d2a19fc00703720cccb42802726ae08946528b8a86670cfc03241b9828e001c03295c9191606e2003c0270b86001c1124269899a0da2131d0ef057e4242003c0270b8608840ed88150be217cc00b86310c52001c7f28d291d162ad2003c6290c62009c2e1822103b620542148315000e19cc2f9824f04de53ec1da80151a0a4a1c1998aa9159a20c41314007802e001c01385f30be20d142e1822103b62054214831504d2093c3188629299e14141e784b70b1a14241bf459b9ac637bc15f8dac8b1b1b440b188d11a8d0d162e183448a0b0c6c1b444f59d26391c15f8e0e8093143c28985151641009e0248027000e09a431784f50a0a0e6438796850f425bec0a38ae513f61d3a282c0490c5e15cc0138e9689eb0124317967087271bcc8f440498726009c003826900924d5ca8191e9028e1af49398ae523a60f5c96d95e9236655a2024c027009222ec67584a7a36a28e21c9c0271176001c0138399069a0d940da890d24661bfc4b28a33226a054c5014049800e009c92f836906f617c42f98017009218a431894e3113a533a024c027000e497c1b484290be217cc1278017028e0124a738621079e4fc41bfc2c501ae41ea1bac4e90589009e0138375087a0e4a1bac62f004d0ce61b48e1f0645009e01380650af60dd400b959719d6278418f86ab0d62063c19c4375804e06e2199c4a501e106e600380d3071e06d4188831f06f20194ae4968519fa25f4a5e8baa804f001c01385f10be609b4134824f002e18c4314842306ea0c7c3558369242e2aeca5d81b8841f27a4b6089f2837310a42848697041e06640dc91d304ff4c1496a420f91ae0f3c9a541b9858a142496d8e62804f005c65b86290c6210a42f885f305ee001c136834d002e009c1b483230d224fac55d921706663f9428482c520f60dfc7248f390d1602744af416994162a5404e9314810b41ec0b48a32804f108c3148631085217c42f9800704da09a400b837906ca0c440da8baf094e06e41e7862129f6011ca7384b7041e116408e8f65004e27dc519896509fe2164724402786f23f7404284c92b6609fc79c802707f2405213fcae11252009c492809d097a25fa0dcc4a7000e18c4314837906ca0c445d78423085217c42f9826d049e0f5c3ab8fdd13ee28cc4b284ff0372116427a907b04fe248a27ac0170c81129e00386310c520de41b28311175e06d4134930502864b5409681fb1fba110e25289f6887b1acc95f439381a60de44ed433fa3a625f20acc5c50449001e0ac80072e0e001c0ac839319d6005c21e826b0cd64fdc2bc814715ca33f4249855b0ba2581c6779349058a0cfa21ec1592db6001a19cc19d06710f1e1ea822487270564003801700ca5c1c7d0965b0af2123c67e85f519d6278476d86ab0d620de41bd843d072505661e3800702b202621e3c159000e005c09b81db102a06644979320833316b42cc83d682b30564190819884df170c9ac82208333001c13780170f0a191c322867309264af42bc86310c5210a44978abb03320de4915839391860b1464d433f91864102137c159000e18c431483212812533a0b4d34d2d4905662f880070af2005c0b48be923a60cfc1c9867328e647948dc870d0c8e4dc4314842929c6108c5ec8abb0332319c628826f03b61e7c2828fdd02b22c2422e8cf68727005c00385f102d20cfc5f4837527da0f1c8e98429092611641278017268e0c649ac83d71fba46cc1e58d4f094d05a600b80070be205a419fc5790d664b2431686270c8e0cfcac2416982d2001ca0494e282d310a422c85f1000e093c00b83930d561c349f6866b2982108c137831f063249b498294091fca1bf40b4859b1fba0f3c2218e41094e0d0c135934a894f230c06488c688871424368852882d3005ca608697049e1d5c9ac8489091e139cba082c52626442c0fd94411e723b3c1cb816912c90e4e2f88007002e0dd63c286470af218c4314892f067f4facb5540c981922592162c903279a26f2137d2390b1907c6b7f850c82bb0a2c7ee40d7a10e420c34d8e62804f009c71e408583fa3c843b78b8680e7548450440279a4a38e47178e330c7a3dba003c007268e009a02dc9c109fe2d42013c085000e17c42f980d7002e016c135944128d601cc0a3926d28124c1496a80270b5a18b43139301094e2dfc5b64027800e17c402d826b00e602142f9814701ae0c8c09780170d2250249368429004e093c31886290dfa05741e796bb03e101ce003805b010a009c2f885f301ae005c98b807f00fa18bc0398b470ef501ce214940d0092122c69482c480b7001c2148085004e17c42f980d7002e01cc0a3940906461a4413785ad0c5a189c99088eb0c9a016c24d426f84de021406b8073028e0c8c0978017000e17cc2f88691281210a401386310c52108c9f5871d02ba0f3c4f196bb1d5a093c19f84430c4a13d219fc50909060e4a0aed3052812051c6db955a80e7021401380070be217cc06b8017023e04741378375064604fc1be86910d8e05742d6862d0c4e23249908abb0d9223ac0398b6c82bb001c2f8808501ae0c8c2f98027023e04743638a15002e1a441be813d027e10a4318862908461c7419f848b09220f3cb5d8b6d02ba110c4ad8969279a2c8c8c88c0e888721e41bfcf3913de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9bc1bd816312aa53b20b4c36f06d2047c09f813d064605a42d685b70c5618cc19c823b04e5064624382690e3a241a043c42303e20e34214871506f2009c2c68073002e04f408f831106ce0a242d685b70c560f4c043849703220bd43a58845023259cc8f042f588821b2490f4087802e121c284948b0d921bf4b02855110ee136c1f580870ef50a26039813d03e20e341bc811f06ce108c2148715004e0f5caa2965117720a2424b82f5088209be162826e85eb0f5c1e6801b2ace2112144c37900e60f5c38a8027256e04f40f8838d023e0d9c2148509051221da150c23b04e10a2600b84db0ef62eec06782a083e301cc01380170852108c09e813f023e0474144945f06ce4d1c0f8831524260a9415484970a9615442a183410a1107c6a2f84290b1a0c8c16f82e303e2142424b924324a632841e483d3005655140af8955069107c68f689e704ee07c2144c0730512170c1eb8205268e170424b811d023e04fc09e842308521874013801721c655141b382f508820f24162802b0652230ca4488448653446488191231b76169c88f42f5804e170caa290e307ae096419482f5068e057c282884485eb211408285f485134d1c2e0849700e6047408f813f027a009c00b858d06460df40b4862b0c660f4c3268ca105ea115a0b4c37d07ae05a4144878707921b942228f651aa600aa2e0c073023a047c09f813d084610a42849641268e17042e183d70a12009c87193f906ce52a412c83291f3a136c2fac77b17760a822e0c4290a1204f409f934705e90cce4f4933713e50bd6b2088c3004e1634191837d06ce09dc420858714950a260b492b70f0d09be842971f20a101ce24f84290a1201cc8018027015e21da0b4d3f926b20bd2039c333093e093c2148027002e163403985c30b5a16dc315863306465024abb9305025e156c6db86fd200a05a4173823b06d2281a039c5c1004e1634199849d093e13bc21484590a12110414485f504de5104013842308520bdc9ac8e6f0c6a1bfc7ee895f120a27bc3f580728513009c9fc860f26b20884574949f051117d6127935922962cba2e0c027093e10a480288768667009c199858d8b7e1702199c49f093a10a428484d50e2a0de40138017036a0c442c683332ca117466c48d4110ce367a2e0d3f90aad163631585b70b5a10a424f849d2aee4014284855b02d21104411450589c20fa226fc71d0c4907c67ee88c482d316b42db81f10a125a9c856407380e605a2266cedb058909761f9825c896f373484b8dc489530ff41f98f04883337346e283fb1a59068e0d19472872b237c7a2856520a50dfe650924e867f0adc75f41099a8204246cf433dae7a26e2156d70112ed096610e8cb8811f1a6c7764027804e006203dc86d156d009e03d8321004d021676193611e8501865438d04804f01ec2e180270c6218a4211806104de0c541eb807b0442512c00394f90f0a0bb46038085011e1bf4254850d09ca11a412c89fb015e0dbc50f8acc84b30dbc4d2887b12c22b32047d4f90f0a1bac938810717da023c057929106de18944618ac3067a45044b4408f86de3ab473a95df1599018600394f90f0a01ec2e184230c5218c417683d7180e005c047822104de512c03086fd0d2612a4042849d092e047c12c408f800e53e43c2807b0b860f5c2118631180e005c37885d5044209bc03082ad092e127c8f78441015e1b4c18a808e866f420480c82bf1e99023e19b938f023e11140af823f011d0ab603d85c307ae001c603826f0dd6108c1768d8729510966b9a8508837f413c6208f4c810b57e42eb944307d501ee04282590d6a1ab435985bf0ae6001c7f681a32a6e52942eb96fb06f620546288c67037e0e6c63d8b65186231740289399006a01ec3da87bd0e361dac07482ad188e1a3c5f24259800e53e412c85790cee021412c83d7000e005c19f837928964da41ca433f980e551a12cc0070bf6001c042831f28c60c641eb833f0e1a108c2ab837f202e0964a36934a872b1f6422c80af06de38ac4778aee867f0f5c00382ed072a1a3419f439582c23f0a19fd30507ae1d5c003849d242617ec60384231e6e0f3400d946d094a0dbc9dd891083cb4b547ab82888373265c4ca84bd132502fe05d80bf1229021600385fb000e53e43c280270c6218a4317833f000e10a421183d706fe301c19181e5168e0bdc057923506de06e41e687d91af21a4c561808501fa137c7268a2083cb0b5c5a3813d027e001ca7c8c07002e1164224811f20120dbc0f292ab05ce466c0158bab0dfa4f84643437f980e2d1c1ca8d7919ce0f347ee801b28da1f64a50836f1cad0cfe003833f093e18bc31484230852009c057836f03721f644fb8ef512b90cfe003802706de0cfa1a2ca4110de4d34523433f867e0b5c01380070c5e10a41eb80af0a1a1a3422c935903cb3f743ec81e511de38aa19fc02706450cce1eb8143177210646c34027800e17ec317862908460c44003802705da0e3c1c68379067e04f41eb920b068a53e41b6833326950d16a7c839506da14241999322867f18bc0038c070846009c1c68c568667175c38e83e729421b4463c41b9800e301c7ee92ab03fe57e49a54027a68e00662fd8007800e00640138321078d00660038019004e171403282248033001c01380170b820c84af34007804e001c0dc8333043e) (ReplayFast.packedGroup 6 0xa41a681c5049501561ea80550112018a047c56102dd023683e8f4d244e365a044c8152666310a031c08d023e047404780291e464e9c1e783d5084a124421583af091604f402a81b301aa1c845b494dd271e093c0318295005210b4044854903ee035ca1f82c527e22faa06bc42d04e9022606b943f058a022438e84e481af00a413a408f879e0f54212808d092210ac245811d023e04f408581b3069a0cc404780e328be09bc5b4939b1afe0b7c031408f869a023424583cf07aa1094248842b023a047c09e810b00aa06cc21680d506620244071825718861c845b494dd029a093c136808f04aa0cdc7ee81c5271e012c06b887927e21b9c5708bfd06962f1c34d872f1ea1035e12780d6866f27cc4fa956d12ad0956ad989f6811f0d34198833704aa0dc418f805b91da2ff4047805a86e30bd4476425583662da40488255009600ac445888d2ada21aa12ac1b329ba09b45b4845901aa095219cd53525ea256430b91b7088d095e046810b023e0474248848b085610941ea834d06620f3c09e805508b206cc06a8205063608840e281db102a2da4a6e938f049e012c12b833901ae3bec43c4339a0fa40647a69081083a365a12bc26d01aa0cdc12ac3390a620dc412b825500da1cb48ef83bf094646142b3918286e315942b0855f1f7d0d2e6b68f530abe3d4219cc0df00da480cb95872c866306cc07393c51e4603045fd81c509ce092e1108fdd11162234435824b11110ca64c184ff15b90bd677d82c4852b035c8ad428985be49ea13accfd2cb61332137c37b03920cc49d3877a84af549c6f942559f2e459c15f90b484a73ed48ca82bf21a509468598f95057e458a11dd0cd23160afc7d6422988060fe48b841c39fce37946668fac82d30de49e2921128210576b659451239d023604681b3028604ac0b48029025a4c7c9c6408d87aa4c0c0d9816900520114aa080810122050c0958123260a49b464382f700aa116421680d502ba08142a9831b03723ab41a18ae106b202342fd81c2811b3ab41ac8a49147a259c51f8a41011a1c040a981a9070e1cac3d786d9239a29520e1c25100da1b043b181c304aa44920e1c44f0e55057621685fb02d201540d9926d260a321c0a1812b260600a40229541010206e4756812d28123fcc0ae89c48373194c69141919d5a0d1c1ac41698366050c096812b260a49b464392bb281201541d8816908560c6c18f838f084a039c1ea819106ca4c7c50891131106221c445888f097a2aa20c8d3050366039c0a1812d24da321ca04842d016202041458b851fba064425289d913ea255c4e2822913e506466918a592a0d05a602a816882df1a6c32f41698366050c096812b260a039c1ea816903e20dba0b4c36f2e4e4c7a02ac49500aa051a050c19306de0da41a581c704721e72046cf7d21424ffc7794055891e10ac046849524da122402a922b27e213a427386cd085a596c2be8671063e0da421292390e3a09d4b008a7c80ab123c21582c5011a12549369409085a015418d831f257e4af4b4d8d7514650156247842b058a023424a9305036649b46439409076210b402a83230d661ac4355972d037228ca02ac42b058a4c140d9926d190e050c095957905ee1964216855319d607c402a8ae112fe2b5c55e80a1148d01560b7805502d105be5a68b1514f22d144dd80a1aa2e094a02ac14302464c149368c87257617ac2f685e914f6297453b88a1113e228c5278a7112d6545c1b881a92a9e14440aa95410cfa1eac3d7898900e21e5441c81870142024c14993e70d460a542c28055251905a67db8f17057a4352046c169092a49b41d8848f091206cc216819127e2139cb2d816f063e1acc461836900525504041808d04ae09d41e790ff221505be28f9305036649b40a1940900b605ba0c8c1690a3e1254a0483b105ee123c21682c503220c8418f86b30d621aacb9681b912ca27dc9588a0e83734c140d9926d190e050c0959579025a502487e8d752a823b7c51381fb0ede569411f836f0685064628f82c5260a06cc9368143281205be0d98c87025655e421692bd15c205bc18d92bf2d3635d451c416f864607c49a7836f1cc105a62be84950912123c0b784bd0d2e147c93681b3257650242168671257a48ac162816906364afcb4d8d75145105a624a926d091e1a5c2be8671245606cc244816f097a1c0c0a19305190e4aec17b83ab064605a40f881b9038629120b7c6970a3e4c140d9926d190e050c09595792812116421680d502de0c6c33892bd257e48acb4d914b058a0e940c841698d2e4c140d9926d190e050c095957905ee1964338922b02d105be34b9305036649b46438143025655e417b8671064648ac102816e83872b3c55c825312f506e625e81c3037107c6096812b26364c7c0e28a2a837312f434b81f10a3e21240dc41f1a5624bf452d87ff0bda028c20241c389fe13c44d7416f88b203540b781c303233c446f28fad218a1d0c036416f874a30949a6898c82d31a5c0d9930524da321c95d842d0d0205a425e8ad3161e4ac44d9416982de20f441f88050f6205a455f8ad909e214920b4cc250f662c62043d05518823d4a039c073023e05a4a2f81f1010e0da41b7813f027a009c1b396ca82d310a4039801703e2021c2118191089204f409f811f06d2009c2c6849706f60d9c0b485c307ae)) (q (ReplayFast.packedGroup 6 0x8f40a4842d00ca093c22c80d51f1a073a11ed38f1afe153ca9a87870799073e02592ab1fba09020b7c063025e0df413781b302de047ca6e416fad32018a06bd55100c7018c014826f00aa11640d9842d01aa035c12780a5014e1e7421295a72a820bdc032811d271e4e9c025824b07a652ccaba8271043a49ec658871d246231b4119823d04d25d3494c80230aba095414a837102de073a14ac55d01aa5cf4177872f1b9212dc6e18487052a371a177d44f1f123e3c7c184871f0e0a562518ad485175d5c3978f4484ab40dc1b88d5b1b824b3c6d0424b81ae018c01481b304de029c0529541023a10ac9c7804b274e042c21680552b4e01943ce824f0122116406a83d707920f2c14582551f1a058408d81a5029a08f419b824b0bc20a5450e837118210a56191895f24c61bfcaaa8a3284832ac4120967d1e390a2e13780d7014a018c01481b3014e55049c7805525560882134c6b30d6a1ab493d823305025d3446684e309ba125a12ac26f01ae02940318029036610b402a95a700ca09c2125cb3f067a0dc40b78d5a84833d146c78ccd1f8d08f619d8a10839b0b34a0a41c7941a200206bc063005209bc02a8459036610b406b923d2a964d5c0a38ae5281a003cad388e7040a59242128af9043e560c1208c651fda3fcc2944191844a003a0b7c7d1056e0b3c6d94163a69e0a5206bc26f00c601540d980d7027a047c0c8936929b9035e02a816304de4f1c8fc842b00c606cc21692bb24da035c18f92b3049617ec3728f5f048a3fcc4eb81612b6e4afc4e9886e81af06cc02a816304de4f1c8fc947f00c610b4a04926d257611641258323032e05bc12a86b302c2035a0cbcec31e8640dc4c5900e82c70814137806300aa06cc0c892bb02c506469e3802908b204f408f938f29ba020440a8c5117ca046c42f93c316dd058e1378055084a096411085bd08560c6c19080e305ee018c01481b3085a49b4a04824b0bf6058c0c88c15068e1b2cb6e4191930e0d64044896d05de54fcb57416fa72a06420b1d47f02c62d5c38c92c92c824a84b86416393a64e541a283471fe64a84a0f406380c609bc0d98163014a569c0e2954d075222520b1c16300c609bc0d9836f06f2552c9ab814915ca003c473930b26a6087c37087f506d90096012823c82c7051c031c42d00aa018c03285fa80c709bc0b7813d00c60de49f9816f038e018c1b2939b063e0c6c08e813d021609bc13380a7014a093c048805508b210b406a814d032a0594264950d02c60584212966b10ea59b421e94b307a64e3c91c855b009655d42ae927b04f2065c0e68371039f3cb41a541cd88b2073c3978f851e6a07347ad41cf88b2368c6c18dc5104e12dc3bf84870fce51d46e34197a73611640cb41cd904e513c3bf84870fce471a0cbc0d501bf3b841b880de82c728cc4b28e0b2aa9018e0b7813d04de071c127806302c64da49f94163827a09bc02a8459078d018e0b783550646047409e826f038e099c05380a500aa06540cb956308561094134806302c21ab435a86b3296616e43fd944f02c20f4c13380a7049e116406a81631e5a27e48a9927b23f20ce402582c50e5e0e120b1c26708b203540e781cd1dc20eb43de873301be3874025828b1f91018e13780a504ce04742158269084a065c0ca814d027a042c053824f0122015422c842d01aa0cdc03186ad0d6a1acca5985b907a61feca2790b1070e0cc2031c26f0856042c052824f00aa116406a8f8d06d2058c03182c5271e012c7a790b12ae6372a1b8ce1d006a346a1aac16f027a09bc0e3824f05ee015422c820506420d5410e8371078f046c9f94331a162454c198437184de099c1aa8205014a015406a956308560f4caba938f0ab209a4964938f08b20dc41b44387983a014c4d34371849e0d340b182c5070e09442cd805306e10e1e45a96c115b90dc67c5859b2162342c8ce8fb686ab09bc052805504420714955938e869753f46b34331a1620cc20b7c1c702de0d9418f831b036609bca0480a7014a10b40718a112a82151c2ac966b222619c4787416f83664aec02a826f038e502413380a7014a10b41a58323028649b4aa0812b170a153c2aa83552a0205ba1aac1c51fba22521a5c1b300aa09bc0e38267014e029419095410496151c21582692ab5071e13780e304de06cc0e3807f06960dac390434b84de071c02a81b325760204010824b0695071e137965f038d0cc6ab989a6838f06cc0a1812d00aa09bc156940908b210b406a824b06de0c7c1c78355038e1534aa0935f005a330c192842506620f4cad789a30b8e157492e85d1075a3f2492843558366050c095805525760d2e215836d29da2d5a198c14302564aec1eb8c5717724af49ca42ad86360dba14ac2ad149509be137934284eb3b9c755973a84df10ac1379303023a047c085827500523c8a13ac31f063610b41a68f232cd6444c445888d10d61c1c8988889115a22140a984ff248109be981811d023e01542168f23038e00a41b7806504e5035e4eb87d92e86035a12bcb6b173a234c5ad42558af21ac435595368497050c09790f11a4505be35996e481af3dfc8838dbf10be3f7a044c35506b1015606b8089036601540a4812d0256064c98f85550a8e10940a383d508562abc91c810b0916139c03140d780aa003c02a83c6811306cc02a91fc80c7) (ReplayFast.packedGroup 6 0x1f6c20780dc84af175cb41425384a61c1c7534253945e1c0451842519e665c6c42a82a4849709cc7b0823906d1091e216890c847b477425983932891083e01480aa83e304042da41c98a061104a2a852f0dd654920e1c03903a906fe0199460837340746c482171e7d06ce74e8ed1042e35020cec2e703f905f66ff8d25042e38e20b9c1a7013a05ca0b7d74313ad05a66f1905482c301a493f948e81e3388c7a68ecd21020b4c0df40e78d362c9a071cacb1ee9034629f854317e9031e37696ce818b091c46786fc8167164405940c389060ed2060cd851aca376c6a585391be5029e16295fc814b0e74029871e80cb349c0498db080ab0df41bc8c43280e2202014c0292812019402a948128e1019621681b300aa00a40ce80a502920f5405380c300ca093c06040c382921acc4309230818350240d9819d0292314468e945f18ce205406a80df01821a5c061847504de095a061c815173a333460640c186fa5aaa053cc512812093c63388150342015406a82052636468c07e8be50ae233345c0845d023502960149409014a093c633881501aa51c49b4842b014e0f3c6288bf117ca046c11e8ccd08ea11745ce8b81016303f460d40a78dee4d9ca048c6700aa10ac1eb875d23a6501a052c02900f74ccc40a4029805206cc9ab814700aa397c9a1402980520f5403d8055005202c417b81b308560294188831f014e4714a7d962f290203142a081690faa3f747998160814f029418f8311085601ec01480b105ee06cc0a1812d025649b498292bb00aa4c6c06095b126fe01140fd802b1fba0204a14832702c10296052802900f6015405881b3238a050c93680a7018309e4458812f03664c6c5c280451499029e0d98055238a050c0978323025a49b40fd931b1fba56c49bf804513ae1e741da80810a8615f47f98d23014d029603d8055005202c40ca80c5260a038ca7d962f0a7e1504b4d87d51fba3ccc4eb407b805201ec06080550366471493680a48183015406080c5260a038ca7d824b2c5d01ee0148055036601ec0ca91c524d901ee014807b00aa029498280e329f609da053d5d32ad101ee014807b014b01540d981a5263604ac09680a7263e151c1da407b805202c417b8055018a4c14023812101fa35e403d86972a763ee47ee930500aa011c09080fd018603046bf80e3018e03141a6824f08560f3ca7d91d32c5e09cc052855d0e3a13b44d28507041e0e5c129825119be166a03dc0e3260a031c062824f005202c402a80d508560f3ca7d962f04e6029429f871d09da5a6c4d285071fba1d748ad40638a7e152c33b86b6805300a4068842d016256a41e98425085601540d980632902039c078831f2cda01ea078c0d1016206cc014842b084a0f4c031813d00aa52049e28c6d1f46039c21695a901e256dc0608055085a05bc191966d19421f547998a6882df1ab435a85b90b5e1fec43b406380aa06cc21680d52576050c982926d025e4e343df816f063e21d4b36928b284a348c968923901be4a5444c80630a0e269422689ec82df06cc0a187bf025e0bdc02a83230d66388c25d836f02c645aa068c0d1027a0154014948101624f14636816f01e105864e289cd138e274429089d481e3109421689d70bf6284a068c1b3016200a4212842b00aa10b495d9305178a15242a595dd25a23e340d98143025e04b41eb92bb255249b4982805501aa039c0b097332472517444c8507134a3b5c0e180d11399035e0788a56814b0304b50407b9ec621da014c425085610b403280b100aa06cc0be80e3014a029c72f95412576050c2a781c50a8e0724014953518ae361c91885c7069a1ad406f831f00aa06cc21680d5028604ac06b929500c601ec4bc8ff1159105f6216806504e6109421580550e3a5ada0b7c6a507ad02c617b80550366554418d83210516038c72f92bb028649b40b7937f008a10ac1da81f10a8615f478180b11a464b4444c80810a0e26941b78ed702f905be0d980552aa20a2c0718e5f06624aec190831b085a10ac2128259044216f42d985fb0366015472f8143025649b495d836f02de4a84ae68dfb0dda184c1a383412af225d4283887b02ed05be0a1812b24da4aec0b78ff303720bba198c1b3028604b409592bb01c60c841028055085a035403280a5014e4c7ca5f81c50a8e1564110867525a2037c94a83d329ee22da145c42b05150ab6032827685170ab414542ef948629a4b5742adaaa201540d993c501ce4e3463682ef26090a2e14583210636554402a81b3085a4f14073938d18da0ab419b85fb108214341984337a60a348c07d85510faa06e2198ca430ce625a44c88a6a855b0ab4145d55100aa06cc98d92df278a4c1414582ef87aa58bca34822085171094216806505160a56b5a827285170154286426f80a20dc211ec81517e22f9408d8ccd047a2e32134cd310831095694d86a68497150473c424585be32fca464241ab72089211ec4fb1e75073e9f28a4a82fb058c756834482df517412285510205037e2b6915280c736a40be80631845035e9688a59250d018e029837080ab018c09781b304de0df45b4805508b210b406a80d72a7605bc12780a7039e5a3cb35811d271e4e9ca59804b0292171c918855d07a655d416f80df2eae0dc414541cf80aa0f5c031812f036609bc1be8b6901ae05bc0538143084a))) (q (q (ReplayFast.packedGroup 6 0x18f402994f108763084165872d0fc23dc461b806723aa081406a851b077e5104795858129211946077803109461d0408b464788be36f2322c47910260b4c85144b382622da425946418a56143207bc0f901ee51aa316c2d30ace18f4236965d0fbe20bc33346278ed200f416987468c4318bc7fe4607a8be439a1b8c05506e117d601a87488bc3015447340618de601822e8c15f2d85171e01487c083e708042a581c50a7e07cc0fd45c1836200a43b845b9835e19fa2d9d2232341169e09f961c8b1708142c5459b8afa4ee2259c02911a90e96a9a895883a715bc0e942b9869a0ae21a5c007015d0c9e176842b000d092628195ba8477140c949417b90fe0922062c27702c501ce062926d036a050c09584b302f65944305860d1b0e166c7b493252d123f741938429048e01ccaa28715256e4d1c1a68b9104760d941398a3312ca2ddc2d38a392d9e16bc50095b484775944b448fdd0c1210b411d93a905464f4c12888ef0eba386c6ff8e2708b2236211dcfdd139e27544e884bd04750c9e259817b08524c9403996510c1a4fe4aa28715256e497c5c893471ed2548c8db834b147210b4b2891b70852182c00b83270b5e0ebc69b83a48b5f28cc25e8a28874b0ebc21685af100e5a4416283a48b5f2aa41528365015d0c9e30e88e90a4619cc1938ed522be463c20c8fb2869710b44f796cf0695169e04e89648b3712cc0bd96510c1606d406283790c1a2f1223dd27f282503160398f69264a12cc0bd8b91268e497c0da813d01890a56af68e3c818b5944b448715256e0de421680c506ca45cc23d8272818b3f749fc92b7085a03149058f3313aa273c11d84bd0852274211dcf4d1f9a365c294907c80e712cc0bd93f924be06d4216823b24e24aec2c8848d00e508ee259817b2ca204c438a92b7036a3da499296890c1a4fe49a38379085a4d9c95d83cf04763b74009956710ed05ee92f8b9102f6169c14a859b06f206d40988b69085a23522cdd25f172205ec2ce82f708522b84216859a8b4f2b842ce82f7085a4b2470c95090852166e4c18add12522b540d3945a86d7054c6a1429586d612cc92f842d08520f5421180730a1a0a52234c71d04e50dae1ea836b096610b42118e6686d7292c0bdc3d502f508ee216920b04ce010c1b5417b87a60de42cd817b1ed21c5431590e71722561411d811f0852450428688ec847705ec1bc925f1ed21c54315859b21ce2e44ac29325085a10a4039823b024203f4a45417b8b4e166c22c83791ed21c5431590e7172256142599347085a005c1e984290b5a16dc2ad846926ce522c375929101fa468c22c850d02f609cc2f1884482f70db40bd8af729d911a622c869512021bf423486cd1155169e1bc925f1ed21c54315859b21ce04f45c89585264a10b400b85510a8619340fa842900e6169c28684688b4f2e441bc9585047748d428691412bea11343ae823a8b372e441bc87150c564d1c7b481b50b362ebcace9563065e268c95d8d468b372e441bc87150c5656142524591808e122c96244b397223da492f871506f210b4013800721a20f3ca7c8c07175612cc34a458d91de25bc04e88fc8adb10b400342a9941e27dc1ae896483df423c2ad81ef05511566b1781468aab19b42dc86bc8a9f3ddc2684101a86e134c2a8811908aa3114080454d880e0eea2a3c213037d14be466800e8a53159419e452585624082290c029004d147602994532839145e1fe89528a0f141c818904e8a0f118c23790708a0b0ff481b4223a5a648f4954877d04450dae92a8edc834304f402a813f06cd063ea859318823701540218962811300a40574055805201548499479011102c607e951080ab00a4374818f00aa14bc03dc0290922238a02ac0550df60684b1a8d8080ab20540ed80b1044202c403d8054816318bc21683d5011331445128c5d07e631d203dc81500f602c408d8be518de31245b280890d2e239493f885a823702c403d837d06f20bdca0d825e816302c4359940c816301eca06808986fa46cc40a81db0dee0de4574407b902a076c10f807b016208141bc86b306d619cc04485048163474c102824f102a31445f2811b0ae2319c237845d067a2e040588b8c8a0b116424a811a89f73d3c71b8261210911f65708aab06022b02229c55b03de24e21bfc37f08a50d6e1ad847d08ee41ea1adcecd08de3b3a1acc35b06b113a624796b289cb13c451940d381a609da271c029002e4dda26ec2bf1939136e2eb8684899b00e4105949a833b1bac37188d10339018637182e300c112de9b5883685d70bac10f44b3a91604c40da8621028512be46584ae8953001c2fe44579e8e3c7c7a586f51e7d11262408c28888f15bc01982c90426075a222c26b0bf510f613391e880d3128c0299573124e01a220ec565042e226c61644198aca226ca89440f8aca101610b83cb80a606fa1e3c029000d0e4e0748120870f00a4512438589a652721bdc4770a390dc609f813d24150d56afb8cbd2e110d2e30389f107b627aa1a2c029085d0d06003827681c735a4071433d80a208240df433b9dfe12a477e83f71ded03de07b93f286731c5495b408986f60224625416d82da25ba13ec27d0136145a19bc5fb0ae60644198c42d0af6009a177c5430a7e2604a4642e7a4264fc49d1428b885a01ca137c3db25d909666f887af0e76) (ReplayFast.packedGroup 6 0x14bc572820503da090c86e904520463d0c016830d074e4bea2b9d2a5053e17fcaf483190052005c2c985730b1e174c2ad85dd0be5174e02a858f267a1aa2121c2432691164e2ba8573863206422a6d2a5053e57a418c8029002e15cc2c9854d0ba615e42ad4573863215cc9398ad10e1a17ea2b9d2a5053e17fcaf483190052005c2c785730ab6355c2f9cae5269109660d68603017a096499745efa08a38ac20090368a5f015429744a98bb200a425444cb8026008426544d98026008454144cb89964e5a264c3652d2505b6389823a8267005414e8132818721040b640c1885a17cc2f8870d0c5e005caa9407580ea000484480c12b32001c45d80551fba51041028e890bf618c41989208818301d4000908920d6030476894e7000e3ce41fc84d8818301d40009089117641ac7ee8205069605f41fc90832b6603040088e89000e01542bd92090c6217ea060c10b1b3615ec50c83b501865bf41e7845920ea194483040759ea21324829862b2112366cad98075018217bc79c40c1879e418407b907500ce00dc84594311c7101d67a884c920a6366cad9862b21120f3c8308ed123a62ff4316908301ee289483a807508be407415f80c116e118b626490530c5642242f7c4030bdd18ae26490530c37001cb3a45efac6a38e2264c4c921120eac01388ba89b302bc71c44c980aa3d441d58fdd040a10041fe8e392106510404191b7144a136429e8ed10992134c83a95d90c5a422c45d92591316407417788068687230c1a181628b935c0c1b7459797222b822c0c073064501a6019806882f701540bd454d987e51ba25bc8f3122e25ba1a1c2330686065425b436780aa01141b342a180aa1b9437990a911860d340b1858904e20a84119861a89bb15ac2b2908886fb02ec36243798c1e52ba0eec01100365502035c2d300d50156a04805509ba31ea02acbe526d201546f58597174600e42c08c6f17f21d848ef854d1892077440a81db06fa0de42be866f0646319c9df8b7489bb2f9402a858118de2e8c01c945f188e205426e8c668b2f20542c08c6f00aa2e8c34b84cc8b030f540ee454d85ee50320eec1dd005215340578ba30a9f027c04e896e8a9b2d94014854d102a314401a81dd0ac636d430e80af0bf627fa0eec24f102a15345b2805103ba2f922a6cc6f0a9a31444ff8ba307ea31742eb968c8a9b0154a0445478c9613a2089c0310225146e02894130d3649fc21d447f8b2e5b5a236c6330c565612123c247121110ee1088c2e8813104c91c43bf851610ba1dec4790062197a1d9ca6d222d0dce2a78f7708fe119c8bf436396e2128c115c7ef0fc10586029816083871734647412994ce4c3451d40938e024512046c4011bf101d60008129011a070c04980e901f601d20e1c1291e1a025e023962a8127024c04683b3012e58ac76a409781260ecc08a8e390002025cb158f12812f0eccb15845f0ad6098402985471dd608ac0e1820504120bbc75a4093800204a408a808d1c7209842b592cd0126025c768422b894618f43b091df0fbe146c1dd84371d6a101c26482df23ea0f9a04bc05301de4614322917c81274b340468075822a014c71c8039037a00040498ed51e263c3478d863d0b92128c03a843b1d7a1f8438e91d50a99024e02982610ad60e740498039037a463c8be92e905a611b404b41298906369a049c053006e19148c2408d8afa123cb888001095a00542da91d3022a38e4049808d1a96378407682bd0c8647dc6f38761094611845bd408d822a014c71c8093000212b400a85b523a6098401c856b037a0e740468f0d01da0af48fb96b10e5d0236029809304c200e40de839d01e604a46a691f70ec21c6c04a808c825300dc7684115879e418207bd4d309060ed40098015198903062b587df105e36f2000c5e700024ea483583f307f600047368581079e34e473b80531a7215ac0be81be80f303dc60d4001a0d60fcc000905280d700f4751941500d61da2033c4a30c8d00068eb80012862422a000d07d0cea11e42c082d3007a475c1e7867f0d02204c3b48767101e1cc4406851900f20354060800100cd03ae28f84c680f341ac1fd858123ae41f433a83cf0d0201e2060cde11b5e120c1bf407b81563d84057407990261d944108767101a11e42b5807b008a50c42e68079109617bc29a863b0c720b4c4098767101a11e433186990d3e1e943b48731101e1d848ef803d000202ac040811501d62e5c5c98129018104566698ccf0cce402a075c1bf00ce0efc1de8409299a08ac1b9836280f311e416988130ed2203c07587310ec200f41cf80af2086099c8308d9b18e23ffc029811500ce14e403c81a70e7d1a0612780888cff160432384a320c1191e23c82d30ad603bc31e843b0fbe20bc3234675a3ae01ec7684667825214e22c0d06b07ee16047da465f81da18fca6b45818b0241ac1f990528b03359483583fb1c2601142c0849100aa03dc0904581a0d63b442c083cf1f2d194e0149440826b04d4a4c458187f6384ca1885811f7a15741db86531f52120c32f863f06fe3d9a32fcfaf1f7a11e41db837f2a523d9c07688331e79194e7d78fbd08f200c4077863d0ca230841658f711f5e128ca78843b0e5a1f8461b91d5040a146c1778f2a8b0300c41fd8e13008a50c41da80c3079e11647d78fa91f7a3e5c251865101de)) (q (ReplayFast.packedGroup 6 0x68601483f107aa011463e86fd0e4617346868c0908be58843f4876b088e068464c45cd87e20f5437e872318fa18f405685150ac21ca42548d0f180a331c0de80530b06323c2e68a2519c112a6218845f09511ca61e783f08bf3144c28785f88e4731f41f88b971712117c2d083cf16f11bf61f8872323be1bf41f883d50a262e0c67f941d079e3302391c3f107aa31f4289850f0fda1c8c6798cff0d361312391c3f10dfb122caaf43f198fa1bf41f8963307e21bf4b138c7c87e300a437e80ad0e521cb4391872f07fa28941f88cec8e5f1bf4394872d00521c8c0568d1507e6289467247238dfa1ca43978c7d0e821c8c056873f1a0d1d060568bd707fa2f72394c0290dfa039c0568c7d175232d465683f719461d043b08a25015e2f2412787288e83039c5d48c7d015a32d437e8cad07ee328c0148a25015e2f243a0824f106a2fcc3b588128e8331f48ef80ad196a1bf465683f719461cbc28a8bc90e82327c209849f16391d0628a851300a60f0429a884d05a62fca397cb730dfa1cbc5c7473f87fa343a397c0ad07fa2e6a396c0e7015a2edc1fe8bb48cd3020c04086688dfb1bf4629472990262fca38fcbdd07e62f3a37ec71f18fa1bf45c480350e5a2f543949623089233cc3da84d323be49240ab8413198d1cb65c4803518fa588c0588cf28e5700d401f8b588dfb31f45b384750df91ca60568d0f07e6338238fc0e70e3e2ea2391c4810dfb144c28786fc8e3f039c5d880e718fa144c287847516aa1bf6a6893988a6f14dcb1445f98d3613022d0c5130a1e1a6c71f943889b71454289850f2c3d12a628a851309521f1426d872319a5136e289850f0d3650e42609619198112a6289850f0fca1fc4b1084c10d3633fa1f0c5130a1e130a073c0e7015a31f41f08d0f196a0f3c1ea8cd51a322e6ca1c85610d36477c40b948f042e302a1f0c0e718fa145428983e10952314c1ea8cd31a1a2e5c02983bb0f8a1f943f883fb19d2136c2d0845908be11c4b178cff29a6344a2d0c3d52c4233fc07b84031a25136e68685130a1e58ec26144a9879e0f4c65943e181ce0f84222c3cf18a50f8663e80e718d21a6c289850f07c2327c22284c10fda1f7c1fd96211976330407b84031995111663e845f08e2330466580f707f632ea1f0cc690d36144c2879614866f098461640e798fa02b40738337007602b463e8cc90f6a477c2008cd502ae2e6a19bc0ad07a60f8419b84011a310f860568c7d01cf11d4073433798fa00ec056844501cf100468740ad815a2e941e380e70bae0bb419b85f885db1454287842d0e3e108c214809f1269039e07382ed07ea317a073c57b078e31f428a850f079e0f541f086fd0bae136c30e8631084610a46388c6911c2554c07343e187aa0f3c2bd85130a1e16846638cd30d361ca426087ed0f960f842548c3a8e53116423c94fb1795168628a85130b4250e4391c3bb00a62e5a2d0c7c50f86477c3f887cd102e0f846348c710b0615842bd85130a1e1a6c26085a108b211e430e94fb294a2f0237ec5130a1e33a465d8ce10d3650e43e287f10982116423c94fb179d0bb61e385150a260cdc17683d316e6327c02983bb0f861f3431794a5245219a661c83e119450bb665480ad17520f1c63e8cb30d360bb41e3850f0cd2009c35e8a7b013e252a334c3c7182d1116289850f088901ae10b806a82b7056c9e545c7a3f650e2222c669199102b663e80ad088a09b46198be7189a2d9c01987450ec21f2c1f08c5f0dfa3362222c5fb085a0d2a056cc7d088a00a41358081015a18bc2e38c5316ce2f9c6388043178612041698c348e43584407787228e3f1454287842d0852108c0038a648e371f94b0841578a2a144c0ab46fd884a001a37dd3f929510d461a88ade8def0f5494b46f1835a4b0a0d2c029002e4a9c11a81a48dd34bbcb2946e78e2618d20d2c79d03491b6621083d318ad1b4e33a95528da30f4c7ee46cfacf23f72366d1a507ad112e015844b1df11b2e32a866688cb0af49ff437388ca0dcc7858ed485b33a8475d82bf05b10cae0a9832a89a325bc0d481a7122511961b984d11daa1194784444f889e00cc5ca44b385be567202ac055096501e602a807882030154080446d80aa11b2360c05510fd12be02a84ae83e301540f846b580aa56a2356c0552389090602a82408d53015450846a580aa2b6a34cc0551db9105e02a84168d2b015441441f580aa07d22cdc0550b35176e02a85da8d27015492d469180aa5bba347c0552e511a3602a970c8d170154b79468580aa5c1233fc0552a8d19d602a94e28b4f01542d3466f80aa5612333c05526bd199602a92588cc70154a08465580aa195232fc0552411194602a8bb88c9b01545d7464780aa2eaa322c05516d118ee02a864c8c7301545b1462d80aa2b1a315c05523c117ce02a88ea8bbb015446645d380aa1dea2d8c0550e4116a602a86fc834b01540d24593a75611047f4457380aa0a042d4454d80524c5a297d041206e0ff482243a79d3a3b1c7688d4109ba1012186c01319b50a7e9528319053e0c341acd4f5028d0c362ff963f053e0d64952924306321a5c86e9023207e411c7a1903d0ade117c31e8665106a1dac2238d8c853f15cc18c86bd254a0a7c18c8029002e0c342d8800e861b15cc2a685ff2c7e058c95283190d120b5c34b86cf2ade) (q (ReplayFast.packedGroup 6 0x1234aaf404981aa2f4c395804881ab0354020803b009200a4512834b19ba0fcc68040b18a26143c05840498a26143c22e804881ab144c2878bff08ba2d7401a80498986144428987ed0fe21f7c3dc8049086d02c6a6880e0800b001406a83b707ad00160028c77078e598a002c0d5016211640028ca909b62dca002c56907fa116400280ad01b21cac1d687b523be055c5c18485171d03660568493091a33e2058c0d9000a0fcc05883fd01e902c61f985690bce001401d815723be1ed41fe80b119e6337467880830a9a2f4a058c1190b1e07140ab91df0f6a02b42ba803b0c92039c2ad8cf101ca0404058871e81cb02b432481c5007633945eb80830bbe010c944910f262e112c27080e50ca9046601a815723be1ed41d687c90e6600ec056815b01ce33c40f88101023107c60ab91df0f6a33c43e48733015a1c7c60f94cb0bea324a0adc15723be1ed4002803b015a33cc67c8cf100f22f4a08ccbd7184e532c2fa837e81eb00ec5c18b8f02022df2073c03b1a0e040467040d998a60356056857d000a00ec8d28459091207c46794005807602b421880d5000a50c468391d317aa119c2548b88800b03540028ca881ab001401d80ad01b2116422d846101aa474c03c8cac81b3144c287822b0a2a14442898439086e003429a83c10f8a1fc41f040d5807602b40f08bc8800b1454288851301aa117406c8439086e001408c40d98a2a144c3f087e523aa1ee41dc83bb0a621f1a06ac03b015a0354235846317aa01e468340d581aa1ed48ef80e681ab14442898257087210dc00280498a660eb201dc0f5009203640ad80d500762f54235961104af1f848ea80e782ae2e2201dc0d501b2056c5d280f500761454288851308ba039c21c84370233003429995810775039e07a80d902b6035422e8ba50076145428987e10fca47543dc93650771035606c815b015a039c12b80d50a5a046402480f517a633cc23b81f189b62e0a06cc0e704ae0354296852b009203d41d5841301b2194436c411989a604640f8415b81ea039c06a8ba5015a10a4215815b0802335212bc2ed01cd056e003825681cf2e9407a83f5080233b419380d581aa10fc5d240d5974a10945d280d5013a03d420083ff00920eac05685130a1e00a400b8415128200641e183b517ba335426983e32c7a039c49d8d190aea056a06ac50f01aa109e01488f481ab2e9407a850f080214544cf88730a2626c41ff804900760eac1cd80d5012a109c1da80190786134c5ee8d0119aa58f439080531735109e28785150846267a1ffcba507fe10962168423082b1454287899f013a24d21ffc415049e02b41ff82570a6d10560148ba50a1e202c00385368093012421284150a1a0ffa20ac049082a02b2079c7e301e51096014804908520ed220ac49307ff03d45d283f507fe33921dac0f5174a0fd4200801919d90dfe64a846f192d012602482ed85da14da0e4c1c90dc61092176cba505da0ed40564049815a012426a8427098a0ed40568049082a135429586392d16124c1bf953d095d135602480ad2d16124c07a8ba50a22144c28784d5166e2cac20083e3084648142c944d58092104c056968b291501261bf80ad2d161354a45804889ab02b407a8ba507a6100425785d705da4812257cba501ea00ec6808c8d1a1e3464079845d258e070a024cba5095e01221bfc0f5174a02b4289850f236653d42b1837f2d162efc0f1801309aa104c21093d1165610042c9cd0108ba343a26ac3eb0a825c421bfc0ad236653d42b181e3002613541bf947d0a6f03d45d2840107fe345226ac5110a26143c9f884d50826108429b4563815a145428885130a1e124c24693f123ba2cdc2108b1e8a6f4f4459b44d58a2a144428991dd163d13165d2840101e910fe288850f136e02740148946884b1b842c940f5974a10fc07a84c517921094210842b0a2a268428a809d126d109628a85110a1e1094592899f02d632b42868ca90882586c65344258a1e26f4212850f013a2532262cba50a26143c25789b10092109404e8940895f1454289842b0842267404e8932876b15e4a1740f5887e03d20d1c4af2c9e4dd207ac0ad079e0f5407a84590912068c5ac8b791706585c1da41a3834612a466384c1ac363302254c15709b61f1438d8cf2834702b42be85110a26143c5ea8bcb17b62f4c0ab8c190f8a18dc3f89647098103d61ea83cf233e068c5ac8bcb17b603d45de41a3974a2d9c1e780ad0afa144c28781a317ee301436a815717fe1f143f884c50d2e50ca0d1c3cf03461f240ab8c58834702b40c0801500220f541e7850f0e66068c6698d0d09b61b54029847319fe504c42d8d132172511426a8205185619044f1866683471dac3998217066e30b412781a3186e33520d1c0ad05da068a21fcc5307e3474c05643b5a872055c5cb40f38c8603cc21f41c38ac60eb20d0c56329a20eb207ac21701ea50e2073c5c725e102b60738ba507e202b463e8515008a0f540d085a108b20ed41e7855d2c5a58c4b1d853709521a6c23c8bdd17a62ef45e58101037a00cc10b8e530b06014c5e7865b038514de28a8bd51a1a2e246028537198d168663483f10b9a068463e85a10dfa17e4391c3cf179517e61f883cf18fa17e43f9876b2c5216845fb46fd98fa17342d0872916f117361f883d51a1a0f3c66984db172d) (ReplayFast.packedGroup 6 0x3d3a1f8c11f07e1064e0c9887687e30f1c021804707e2143421943f58d860d0c8658f5487e3010c13984210e3a011c43b434180520d021f1c2b51c010bc637593b30d2a0bc21f0d5650d310f062d691a8818b0d3406243b98e1a5bc21c8d6e123fe35740178e0686e3518c308861527d90cfe307860b0c1a5b34ab3427d88b2060443e424194be10b448941e58b86079211fd535023e4e3c08e833e84471c143808a5e8203040482041eb87fa36720e7c1cf14dd075e15e8d40833702c455641938e3a178c20b406b88f201aa0c5c02906e101762e088bf1329007e01383d6800f007c3df858f1dbe08140038d8b1e8240b481a80330ade075c3b487310f764e6481283d1186e409a00fc01f0f7e1b0c003c0071dca17143df80290b86081402e8459028e1254a6f86f72716009202ec5c50ce5001e77285bd003e1efc0c9818b025e0904014805d03360ee40f583910b7600a4003814706d21784138401f8f7e3b940c9818b025e09040958029040a01740cd81c51c2a0a9413e801f049e08cc00382231b163d048138d6d0795007e0148205253e08fc1118d8b1e8240d4813856f00a606fc057801e84fb3b943df812f0256066c0c58e15242604c401482050b8a051c8d186ad0dee081c193902d1c5209f47a0902d204a217481543b9800e1bda1c8d23307221b9421e41198aea15cc335811923d10ed60d680bd0dae4c520e4c503039105060f39221270a4e0c94e86f304660a3434a814087571c145a940c384ee030a0bbc1771fb90e8e2728a2c86ff00048c943438592149200cc029003102ae02280af0156001c7b0433f8d823d92176cf1f1e961bd47a3429d8b7e0796386860f256e079414e860f085a005c38692b705da1af431c93c106630634ae542ed853a183c38692b7085a005c198867f2e5e0c84176429d8e1a4adc21680170a9214fcaa9829d1fa1079619f85490bb25bec0f283210e1a4adc19f964b0d790cfe21680170e1a188419886d286771424aa296ce801b50543b4800d0df10c9626c8f5c85db1c3431a81e50bb24fb4aa942ebab3a558c36542e386aa50ac04242bb859e0aea15cc1fd0cc64decb3c429d885a001c2df879a800b4de4002405f86420e8c2a985c51cb64ab48e9805f07ad09fe25e93e884db1dcc82a406b8ac201aa135c2110a35095e34d803d05a63a8c57e87670a6a2034a1a424d83e63f7201dc03b0e1a16fc31a860927f216ac126842d002e1adc9f683d70afa1b320ccc6892cf104ee38286f0804f01cc013408186b63b14239904e804f09341e983cf084610a40408257085a02bc09d826704fe009c9fc944105ee438496d8fdd033209ac5f084bb20f619cc746426b885a09341e784230852095ca20802707a64fe409d8199010202bc133827f21c24b6c7ee824f08b20efc64583690812189416290bd289d0666284850d077e4cd495e83cc82770f3c2168257004e0f4c0578429084609c409d822103324aa487082330672230c6c386fb0a5d04ee040926d085a02bc1e78257004e09c4a1d83d32a8a5104214842302763f740cc92a929224b6ca7f83390df64c741628343208104ee21680af079e095c013827128760f4caa294410852108c126826b0a960f3409d833904664c7428487d68277150c2a8854b25b604ec2c0426b80e60f4c1e784290102095c2168027015e3d84055826b04e250ecaa293f9049e51aca208423049a19c429f83cd04da49c425584550df613aa136c45905524c741628509118d09ae216802705ee0a2c2bf850d214a3ca4b2884ba84bb09747924257828e020621183cf07a610b412b8137262e4aa403e808125aa089425a4257885a046a126c42d049a010c21194410156405c03e807f0ba6579a126c24d00761c34216801707a6530431a424d849a10b4a35424d87a600ec38686350846095c80b855723ca0f34214870d049a1bb493890b924da4c7212bc42d28810936349840884570da4b65836e83e323ec27f894c83a3008414e824c83430b8c175418787f2100c6ee417791a207fa0add1bd27d1055e008801b09c5046613c88b11d0504067a782c3205d03d680f8f53057a3b4a002c0050eb103ce002818681cf0394af58f4481cb010401e8ec4810b021415c833f1d390366a27833b059a05da060cec51d920fcc76940b1894a0b7c76040ad8caa0802024c029123100fe22e903c807700fc2168017009200ec9bf8007180e19fc007403b809218bc01f85790e1a10b401d86ab0c8e17f433a826b04da11640398319015a51040f9807d262e4c12056c24f1fba0aa4b8c403b885a005c01d85f10c4100ee01f862f0c5215e4216946d0bfa175401d4049885a005c02485f106421882024c03f0c5e18a41128fd10baa199201fc42d018202ba01dc70d044a1a1409b400598d200fc01d8c0907a6001201dc049007611dc058403f809200ec23b803f0a26143c0d04005800a316201dc049000a00ec0568445193e01140c08489098103560da92ba8093001402480d50e462f2206ac049007602b406a80d901060204014813f07e219a45f98b731922328c61c87cf0066084c3c0876b015e093c93581d1064a0ac4a7a8c7e81b3153401d40d5809200a401d9317007602b403e808300fe321c31591b319120354a188669194e03cc63f40d58a22144c2738b3a809301245e1803b015a))))) (q (q (q (ReplayFast.packedGroup 6 0x581c34b83291cc5051607c831f01960f3c1ea816306de3d0c81c808520863634b04844e81f3051c1ea8478819703e402381e3019603e424a810387aa1af2065c0f901f6011c00996070052005c18c89fb05ce04841528551085e0f5406583710ba60fbc0af83ec81f30a3c0099607260a051407c814705ee0c7c17392132c1e126c1b98b33166221ec4d293370b82499458381c715c503e60a28e148027004c04b930500c301842878013012e0f5418c8029002e03e40818e150aa2150ca3195531806143428484550772050c1d883e5297d03e607c80610a1e004c04b83d5063e028c01481b70a8e518c0c484552c6a08aa0c4c0290a1e0c7c03080a3036e10bc20383cf0312004c04b83d50632574ca31834908aa178cb1a80c504a2439207cc50f0026025c1ea832106320c7c05182f709de0a9415386a9003a31142a581b729220da44618d6f0472151c115835480c3018400a84ad07aa1c3428780a32c6d0186009850f063255e40308556802700a400b850f0026067407c870d01460f720cec6b1091e15f431c964b23ca156a07cc50f063e0f54ae980f9082e129417b819c85bb15bc16e419d89de067220bc50f07aa574c07c84a5082d115601493051b01105e287832107aa574c4fb831901f206dc387926d0d963f7207cc029002e011c09f813d09224b342c88121246a0f3c2a0802101f2105c21084552e6d105e217841723b508e675889f280270f54a31857d091e143c37692cd095a49b40098fa109c6142c27684210d1505760ae82730472519a287c50f287a051a287c6bd091e15f42ac450787e2051a1d9c3b31d851406ab58a8883d736640f58d8e89d300d41d642ab8d3a28e20e8c1d10555139e7a9908d2112095c76944e59e92085c6c944e3891e1432111c70904462982270c0012a2902ae01480aa89b71d842e79656832b0654953866289831b2477c4479a3a61af222bc0292c690bd624484ef05e90d6e1f88d7e868f1af47ee84a68543170c00f42879f3e3edc1fd8e1083df08cca76419780561b0420d40e581ca0762057c0a304ee02ba0bac0a9028d02ce014801681531acc23c85750982550c18d835b10c619cc2499305032e02a42e482868153065c0f786b308f215d4260954306b619cc249848f08b205d4054831b040a218c05180e706de093c22b80b3120d065e35984790aea1304aa1835b0ce6124c936848f08b202a418d86ed068e230c0cb41ef8d6611e42ba84c12a860d6c3398493260a123c22c8c8b01520c6c2c486e510c600a400b842103de0a8414385c9032d13061ad86b3098214ac337435babde0d6cafd864907aa126226aced3098b3b3c1fe8ec4898745acb8c435babde15d4359847910c600a400b80a3027a04fc24a835b019e479c2d8938f00fe022c42244c188f21acc95f866f06361c621add5ef092a1acc0518c8b06b512ee38186a32536149a0d8c1ad0362246222bcb2f08ae42c4b6890551d8a00346c744b5835a06a447b44af817a180c91d92fe8957351415e8da2823700a408d44a9805251aa02ac1b700a911f6a979272885b13fc1d1c1af1d010d2e098926086671a94303419d9582212456e40a3878e067418d8521003210b41a5857b033a170c30e83cf2c06058c1b780a31c42381472c8d2b083a3972193ce9d042e3b420cec32700320f1c31880730a4215ec1d1865f259a4c142bd92cd09de11f4a7c8c0709d231840ce8fdd0fb20ccc1b78354874700a403983c70746062c1b78163014638aa1d1c521260a49b42bd83c70c62187423e8029002e186ca7c8c070bfa31846778647033a3f741d190831e9e3f3c6cc85650066165223ec62f1c961ad2236c29903710f0610b8f48877f142cb03435b84da48e421940a38a9e23ec051891c81030d6c040905085f7170c2e28cea801b15ac00692fa84db09b417d435f9afe47b495c848718e509b628b826c86630a741989312853b184cab7861727d907d638481ad013648b41af94030f5e060c3a9913702e10366341865681af18bc21485ad015e09c47b0827701ae170c216846d08460f54145871d0a1a05b4a2081ff089a4c5c79480d913d9035e319862f08fa183cae6829d015e0bdc21680170b6e108c1ea83bf04ee3d84138823704660f040fa8073262e17cc31d92951d5a2bec06b447d8c1e0a74319866e815f0f5421680af0c5e11e414584330852143223cc6b308d900fe81f803f206d11be2d78a388897112c35e8a3885bb15ac6ac42d99fb2036a15ac21904220b72159c2d905660b2415a416da792286a002c15300090326014896502da13e40648a2c82db140451140c9819213bc48689f71742283cb03816d147228dc18382590842285a126c205049911ae72a949c88cf564421744638d72003a0eec029002e077222dc08501520d5222ac3d729b60faa229c47d0d5e0be41838af2889743e467d902c808300d40208d5485770aec8d744458e02354209cc13916150f8e46083e287571c241d54133804204ca0f7c68d0ab507160e281ee84a3093c128443f873a147211ec23d096110f61c085b287c70c5422942638686098a165c55511390ad615a82cb1d3d0ace76a902105660b62196c32d06860f8c70b442b8a9e246c05188f8884b20ec9c0922e83f307e471a441584f24c02204c50720e641ec22e90508327064c21943ffa17a) (ReplayFast.packedGroup 6 0x110c17082a4801b0f5402b8089049e001405180a91ada046c07381d50ed21eec00484a9009a388c0708d8f0152093c0518d6d01ce07543b487bb1c460384ae7800d20a9013605480a31da63b141f990b11d9203b494a400580ae046c3298e9d000a02a47aa83d51e8a013478f885710ce3cfa026cf451aaa01440548f5510a61122002c0891aaa046c74e80310a4a3cbc02b800901223d440028045095a3d347aa826b1a22515c78f8f3f24963d1a002cd551e8a001423b8f4c800b3d140518f531ea2157c2e78be309de093c1a688431e9a1ef439987b50ef21c94a09806d0016013402781a7000a08c202bc009023614942548653014602047a98d551d3a015c7aa80a928620e547ee8f4d1e8a2bd467884770f6a1f7c1f98f490b6a11fcb9140578236020474e85250952194c02b8fdd01b216047a2886715ea3cfa06ccf511fba01f412682d705be3cfc3778f4c80af022405180811ea6159c6aa811b1d3a00c42928f2f0b9e0024127865301b23c7c08b807101063d240a58f4b01ca03bc31e83d100ae3d1a0a5c1c707e63d1208bc0890102194c12780090a4a3cbc08d8e9d01b219640518f53095216047a280e501da04261f98f4881db50dc2a885db05165a5a072cf45073619646aa80ed1e3e028c7a985670b9e07041278f4b0c7a03943bf875b03be209c7a48325093a2a62072cf451aaa1eec27440d98b3a028c7a985cf09de0bdc0ed930110ae57d410d82791e7e0b5c3ba82990f4e1e443c787e72386209c117822d1e924c1c038853d2cba134c7a540818012046c044824f0a4a12a4329808101ca160408b81091a82491406c8326822f2ff448580d9838e0362084c07d049e204c3b0878d0212071c06c95b70c4e3f2c1048d9481b315dc022930110ae57d462786c7074a1bb406c975282133f7412682d705be11b2072c65309520224127811b0012020407240eda48a27e4240890a81cb388c0728d8f02123cb2072ce230296028c6b6821702ee03943b4880f01ce06741ef89f9022e215c0769010829735040ce8ec4810302a4a1895b31fba0f7c44881b9010211dc0d94081833a075c79640098236022412785250952194c051814b0012115c2c0807d0102066c05481e109123f7426e824d08fe224416b82e5074e0d9c0dc803d071a0af40ec87610f1a538414b419b814607ac10b820907fe066c76943ff87aa00020f5d5d51b39066e84690012b8a41b47e984150a7102060518f531e9e0fdc7a440098146066c0048f5307fa3d12004c0a301020f7c4fc859d0152215c0bb80088103020405181eb033b085c796817701523f7444896d482ef05dcb7e88570949066e04090511e9e366479c844d10be02a4afa819b1e59052e08d8089049e052c04080c907fd052e064811b008a09f4044824f0952194c0518ecf1e9e42146cc856b08ca406c57a833d1f9d00260f58009211a41547698c011ea500260a580090989052e82b83fd210d0026004905110ce406a004c0c907fa052c1ef90112bea0b5c0044029805206720d8c029036112d601484b4816702cc26041978166065a03dc02900f5160601496588aff00a4806429d81660a721afc0b306bd11f6059847c8af702cc33d433181660cc2233c02908cd0f8601483e0885700a4215405d805201722b9c02916bd134601484d0834702cc0d1456f8052202a03ac02900e912de01484b68adb00a42c6437980520de21b3c02906cd091e01482468ac702cc657418f8166063a05fc029017d07c601481f0859702cc165455b805236021f7c02907dd15660598f268aaf00a434c453780521b7a29ac0b32b3514ce014873c8a6300a4479452f8052449a067c0b3019d14ae01488be8a4b00a4aff45218052562a28ec0b3271d146e059929e8a2f00a44324515805224a2015c0b30055144e014891c8a2300a4489450f8052246a285c029125913b6059855a89c700a4487449b80522482241c029126d11e6014891488d700a449f445580522432217c0291255105e0148950880f00a447843ed8052253a1f2c029123d0f7601488fa878b00a44a643b9805225121bdc02912610dce0148948801318fc004829886e3032c373403f807e5c6210ac565042a43d20ccc70d019652c493992b703310d2687d82bf212905de485810905a6491205cc0cb2a8a05da05bc305060e28e2001c003016e02e4a2642f581964fe211cc5712e960dea0fbc0cb2be5071e241942c833b297448c90cf14c906262ce82f70d4252c451c415f8afa201a0a2c0cb0bf5050e04e936c8257170c95b4103819621da07cc3951562168c40e881f0f761dac1d68bf91e89032e2b680a30196003a069cf4f1b32420c20e905e819718bc0518224818b02a41d4408ba3a6005c09f8102802f004cb038029002e032c07c80a1008e04f42c883d5079e0d9c06995d328c603641a2812b023a0ebc06783ef0ba6022c9c783c5018a07dcb2140c581460c7c190846b018a09cc1b7412b8146581c34b816d09f6398a069d1d3014103160518277018a2104b0489d68143051412780f9063e032c009960700521a5c1e783d5028604acae994630312034c0508e63094a057a0c4c0292c6a11520afc3b11ce904ae07c81450286057c1e79121025651141ea824f063e032c00986971cc6021477d831f0026581c17a89a482bf0f3c1ea824f0026)) (q (ReplayFast.packedGroup 6 0x88a0cdc3330d2905fe34d843a82a31b840a8417781964ada0b6c0cb0c6904ae065812a82d3032caa2415b84222d820a8c6ed05e1052e12793ce8263158c121412785820ef208bc217089d015e139805702b901fe30e804900fe0902087c1ab034e012202ec15b0d89013e29585c1009e0172084c6bd01f3089445d84a681e347ac0c183a281db1864aae4021803600840e240d986ca52e200cc0cb0031034e0658338818f3d841ad40c1a876099c43b40819eaa38f4846935d007210043b490570e620f3c8328c371b3d01c60a3808b07ad018615282a7003a528a02bc6a905061932011c02300e20e6420b8071004601cc1f687010376018441f882d0fba1fe421780570cfa0c6c28a84550b3e1a9c351852117425434277800506e6111424d8081018228d41dc40c187ba1084241860307b644cc26740818636047c08e813d09224a9c040801b0d8207cc0cb40818146049c43b402380e2018441f882d101210bc02b8417078a1c0c04084bf097a11ac1dc81311fca021c06080d507ba031c1e48022818f047408f807307da06d41008197245e126a060c08708aa167c03983ec810f06d418d923c810335ac03983ed0b3e115418d902c80e30dec03880808047008c798837281030f142178057069a01fe0f8952080e30dec217806106d20dbc28a834d082e0f740d495050f5e1d4c3d58793036e015c038846b0ce6148408884f71daa0b541b9828f03de0fc4210855680e310a41f6834d07ba06a4a8287ab0f2a1f740388c85272206141dc84210392120cade837280e310a41f6834d07ba06a4a8287ab0f2a19f414987af0ea61f743fc807107721084147845908520fb41ee81a90fba1fe424186031f5601fc1b994ed0a06137a03fc603049e06a428b84f907b6430c0a884cf0816119408784a3014a3582038c4590352147c21081c909060dcc30184f907b6430c267840b05820d8ca3d4061885e015c20b834d0f6201841bd957f03520f72030c7a30f321d542178057082e0d3403083c50e0601fc1b280710a2a0f742858c8527220cac90d81ab0a8a061409183b90db60dcc235844109620edc1e1848303e2104203fc061078a10bc02b84170a2a144c03f902d063611540e58f4c80ff14540da85130f161ddc3cc842f097e12f423583b9247a0c6c039845507da072c2cf912f0436126c0ed94e9257618ac08f811d254d01c61b285150522142a030c42f07ba1c5c3d187990eaa015c20b834d0a2a0e6418d806106ca142c148939d190a0dcc0bf823b174211ac277873880c301cc1f6845507ba1e0c28981cb04c9015e20b82fd0a29013e0d684268017014c26e81be80130014102811b0112093c05180090152087400580df009e02a474e8f451eaa355478f844900a2214a027ce23009b42c4040400b87aa002600282050236022412780a30016187401d95450852009c02684570b02002403f84eb058a034a026c61d01ce01343398459156203e42c18a50809b028c214861d051605b428684d5210601347a7403dae623a72005c005040a046c044824f0a4a12a432980a30016115c2c0804500e2013c110807d007a407c7698f5320fe1194273943104f900f632984a90a4a022408d800508ae1604038804f044201f4102824f0146015c01e80611ea235547a48f4d1e7e34447aa94312391018626e9512807b081401e87690e623554a09805300d900f6044824f0b0201c41028045079e00f403080871b1100f601e87690e62031c0608c3720c1031e01e8ce320321c9c82e40c1807a1da4398804500d630dc8329013010f50c413e846480af3a7402b8d410ed200cc39883cf186e3b1a02bc089049e3a747688c2d1a81013e102824f014609e402780571d3a350475c8ed109b630b202bc0571e5e355467a80310efe1cc461b806d879e3d1a02bc4dd007a07543b087690ef21cc467a8d7d186e37da027d0011da63d4c83684dd007a530a005c005040a046c29280a3009e09e4969822100da002c82a80f500ad002e13c852525a60224002822100da046c102824f010e002c74e8f3f07e63d246fe923929da15042a8831d0ce22baa005c5250112093c08d8005040a021c32990b107e611641a28e232c8a002c7fc867301061a2a005c39501ce07543b08779216211641fe80a30b9e08bc0058071018e3b3c1d380c10d22405c33940c7a16211dc0df8d96810f0e540738f451fea363c0ea85cf0ec21de4117800b037d01b608d8089000a08141278525095201b4a4681071122154494a9239209642c4084407da95a2812036c2050112093c25480a320aa3d4c85881691122088202bced3010e11dc83f404fa9560012026c419225630048b1400d80024632004c58100fe01f422b804f0a12031c20f4005801a01341eb80570112093c0518005001a137408d804d01ce07543b487bb00121494254865301b23a24b6b859925b61d5ca7f806d08fe007c24290b909ae119c320852d0509036612780a309ba020406c80e59a823abc2948ed081b342c423b8d97067a3f32040cd8f067a3f1a036c0f11c462ac40708d8f1d8a01ac82b40619b3e366c12b8d96809f160403f845706760d12026c58100fe115c006800901460134214833a809b160403f807d08ae0024026855b018e1422026c58100fa002402284ad00ae046c04484a90a5a191403086e906ca) (q (ReplayFast.packedGroup 6 0x4f4c7998e5110824ea45f795612a56006c05c81ff0b4e0a8caeb80c91a2213ec8ba80132d2100be0178005019621dc1ea807300f60014065827704e610a40b4802f000a032c1b483352d9e1424053407b81960014017887680ef0014065802f07aa21da01dc02f007600140658096807700bc01d807f043201ec03f859d03ee00a401d807f043228e4350802f00fe167401d8219013201da03fc02f019601fc1ea814480ff0014081407b8b3a04dc0028029019639a40cc91ca80ef001401480cb1cca1af4155403b805e032c002826907aa0bd4002802f019609a41ea803b10a2001406580e91acd00ee002802f019609a41ea951d0052062400280cb038100be211871d005e0014065827308c500be03980cb0e3a0014139802f06de02ba017c0730052032c38e800504e600bc1ec861d00761c3414f816d2d123f7412389cb0ada27244e28a73076900ee039802901961c74002827305ee00bc30e803b0c1e0cfc7ee8247138615b44e48a39017e04ea01dc00506e20dbc0b1807f0a9e38aa017c02f000a032c799402f88461c72013c4ff05b100160138009000a00ec06b8026803f09740008217041635cc1f98d70800b009c01480cb003e0114002807a804f00ec065802f004e40cc03b820f010640a41f99025028e0fdc248902e80ef141c2314027805200bc0a3811d001e010c039825f025e093c21480cb0c3a009c1c3865300f615340a883690ba20d7c28482c504da07ac7a7908520be10741ff402f828e0c342a64029805200bc08d86b8805f00bc0a340699b2e3d3420e905c805f00bc0148049801202aa017c2a10053170c11081db0d720bdc052909b005e0e4409586ff03ca034c06280690196108c0928a1310ee10cc1ec871d09de4b5405a8a63036221241c58049113e29ec527802914ca1eac3d786f1012a1e543ed93dd27ce01dc2064125884600bc052860f0196132c139823707d621da017c3cf005d03a6a4b8d20805f01a401780a504f2081430e8423025203a471a81251a4904a67178f4726ba1d843bc8db907f63fdc38e9058824b157c10280531d6e205c40e91df0e625984a0980e902ea38ca074c55f040a3adc40f876b102e1de42c18db926ba049438e8f2e805f01a410280cb0c3a367471d90631ea600bc5cc40a580d20814065861d01d202946ce8e3b005e0f3c8318b991ea5029605280e900d204a42c1818703930f3c717418780d2160c1e783fb20b10496102855f0b46207c3b5812482530814034855f0c3a168c40e8731102e477c07483cf025238d46928e2f2cc2014c719941302eb16446fc4129840a01a42af861d0b46207c3b580a5024b4d741fd8f48814b108c05240e98b8652aa052c71d07b2170c06582212dd609cc0ed8128812f40cc71483fb205101de092843e80d301a421185c3019601dc8448469000101a60348077804e05d2034c0970b86081406580012a3a45dc2708e9b079e01dc2a7802f1f7646348b281bd014a03a49d480532ae6250c03482dd094251148c140978846025a087c96f021e02742b784e308f21c2c27f959326b5025e38e8187012e071e2a78512830f170c065925682eb170c1eb85c30196115c0a2c0012111025e04485c31c71005e1278144801b006408d8877030e071c08d8019085206dc00b8175080657f41fd91d3001a1244a1e92cd000215740e481cb0d36076410b8591012e074a0ecc3cf1f25074e1fd826128b202744d5845f03a642ea0e5c3cf22b1072600083fb005e0724a2b8fa504c210120e4c3c1000105d68e981c7030e003408d801902ea1244a1e81c9211205d40db8429002e00bc00c869b290e515c5708097079e3e6415f90b68393011c8e9802f233245e47df839f00ee06f410b83cf22d2014c1c9944c82eb06dc214801700320f3c1ea81750392072cb5c919683971a6c215824f081e3e6c14341c9a2ae0fe48b041c7838e046c00c8e3a838f046c00c887707aa0f3c00081b70852005c8e98187001a046c0e381c907ee3a14738869b04b611c473e848b166907268e98e990d36052c1cb41c7836e10a400b91d30236071c73d8e090d36025c57082bf1c85071e2af81c71c2e24f420241c78d36096c2c8809715c2391415f8e0c830f003408d801904d2474c0c38d3d1a760f3c1ea8d2f2a3a096c2c88d32830f06dc2148019023609a400b91d3001a061c0e38df51bda50f4a8e8d670d360f3c01c842b1ba6093c2c1948726a1071e00c8187023609a402391d307f637646ef8491287a4b341e7951d0a7e150c6e88d5f0d36096c2c1803904c213349a88dd51ae6081407e946508a2466c315400d8236006473483d5079e00340e0cdd71bd234d2006c00d023639a48e981c11ce63a4473f83f71d1e524c08b809709e907060068e6923a639942b0802f045207048c4915d09223ec410b8117081e4a1432e853083830fec8aa949304c2103a0bac0011c720dfc1fc917682e318442f2410da52e0e1c89640c58e2604aa037c10d02e1018e210805f1dd2283c062806f08b205d4031960682eb06dc91a81dc818b108402f960700263ba422c8175246a57d40628a0e82eb05d471140c5818a27e4adb8475121501be8908fe500de1b42031c0130e1e10841eb88ff202e018a0dfce252a3e1b7412a41bb8012051a0d9c18d07c1050e0d38142832b06340ca419d8c3a) (ReplayFast.packedGroup 6 0x28da087c00514fd040e00282ac81ef00141d540f5800a052a077c00506a103b6002825281d700140b740e9800a0fba070c0050879035e00292be81a7001443a40cb800a59b2062c00525ed030e0028a58817f001494c40b9800a2a6a05ac00507d9026600283e4812b001456f408f800a2a7a03dc00512e101d60028a8a80db001458c406b800a2d22034c0051681019e0028b4e80a30014594404d800a2bc201cc005160100ce0028aa4806300145a9402d823600568e980150152028c01980311bfe38d40be802c806302a40518f8d013200c2019c0a3086600e405180332d1621da019c3f1002a02a40198b9102c60dbcb04803e806700cc3394039806604fc054862d02423e442ab8673027e1aac8f288dc806f028c7c68fdd009900ce0518495092610ca018d0531e8a363c2029048802b028c799813d002a1b8c37986ab027e166c0c94015827a04fc00a402d9c5a00a442e83f31c6638c4b458432802b028c1278f3310821b04467853b06dd002e71a8e391a4a00c400a800b0e661ef4421802c806311dc016c0011c59005671c8d25002a38cc6ff817d033e473471481071c4d00560778e351c7234946ff817d042a01ac8e68e291c7a006471380010c9600c484e400b9fba386c02894128003027c00a800b07aa00dc01c802d000237fc01b81f91a4a38f410b806b006637e4023849103c60f3c3a88e531c5d00e6016801500160f5401b800107f6019c01c8069042e0cdc3b487670e62203461b806d01ee0f3c82d90650c7a117c047406d879e4162034c3fb001601a46ca80f71b2501a603483cf1b2101a6016801500160f5401b800104b6367a033c00b07f601a47a5806700d901a607b8f4880cf00b400a800b07aa00dc000825b1ea900b61ea8015001600dc000802d07f6419c84080f7079e0e84838905d0c7a365c7a68261037a160c2af8337083a30f43b0402d80160f5401b8e34802b002c1ea8037002a38d400a800b095a00b41ea80370002157c2f383fb079e3d349e995b31b2e01a4833905d037a4d742f480f7073a160ca8c87610ebe41c404a8434802b002c8e983d5006e000400a8e9d1bf235041fd83371d921d841e780f723be3b1cb308eca802b002c24784ad005a00541ea80370002157c0338075016a0fec05c80bf00f603dc2028d9480f70fec03d83cb1b2502fe7a585b51e9102e62f382611e663d2c1c28f48816b157c692817d19024a1203ac00b07aa00dc0e4800b095a00541fd83cf20b616d482c4067800a15f4005848f07aa00dc00085e708c22ccc2f683cf00ce3d1c6c8821708ca5c44aeb406788c210c425181a3165900dea1880b48003019c1ea800b20fa045471c800101ee41d48e98ed1006e366a033c3d51c723d4403a935d0ec21f7c005907d022a000407b90752116019c22f8ed116e2011c24881e32039002e1ea80b9008a179c1e780c3017e366c7a880750016418205fc0b9016a01141e78181091211648e9855f017e3d1c6c88ec720b6085c0cf80ef039a409c0049038817f02e405a80450302122422c91d30bce030c05f8d551e9e3d3474e8f4b01de598436a84a30f8a13c43f284388187093c0c893df00123fca05fc5e70172115c20781ea8173179c05c8dff1c7238dc1fb8e31079e38bc05f91d31bf2030c692817d1c6a11cc20791cd049e3ccc93b8e26817f02e471b83f71c620f3c71785e71c7234940fc85831bfe5954438824f1e66210493b87508173179c2018f4f09f6420c1e7905f081e366205ac049021102be1698080814f210413b81c7014b38f471582cf1bfd027e00c80288133100401440818102415c1aa8ec1014600a420080091c7902061ea8d9f1d82028c1aa908b001245d40408f552caa0f3cb8540978b0a014423d85a4810346d400c835500122ff4040407fad96018203cc0b1094a0d54191838f05d5018616f806080ef00142c5407386ae2b82029c0050689012e15d858700770adc81040299b3a00ecae2802f0052474c025811b044a112a025ce3b005e00a48e9908d00763d4c26e80332b8a422483f869b079e418cb2a809f02c100ee1ea8028805f00bc0148d9c80635c6c684402f828e3b4c6ce80311ea60f5484484dd2b8a00bc16982cd01ea4234822864b02be15f433b8fa10d2e116483b8135250a03bc831803b0226012c0288fd305be12cc95480ed0cc900ee7a98ed3005e0b4c84682cd208a03d42a39085028e05ac0048e3a805f3d4c1ea90891b3a045c1e79062805341fc82a8f530ae200a47698cf10f7a1dac01782390d024f52017cf530ae200d40ea8c012b8a084c84680a9206500a6017908d00520e1c03c826c805300bc84690551ea621dc219802901c21ee43f884931c061a5c075850c805f001482a8f53273211d43da87bd0f721edc8ef87df0ed61fc440c84472066046c71d8877086600ec83b863d005e42241e990632da6014c251821d077610dc2ed8b4280770e142438273096d00be002869b02fe59847e9906318b6104c250913d068900a623a845d211a5a2c83b4005805e0014065803b0e2a2ecc017802913ae00bc03b803b0e2a01ca03dc07507f61392039c36f02c6582201dc073007601dc21482f502d216a43068177005200bc00280cb13ae57140be83fb021e14da01dc07700f60f3c17a81690b5218243058177007600a401780050196)))) (q (q (ReplayFast.packedGroup 6 0xd3403d8ff112e501ee1a68aa3093625cc019870907121ebc39d8143021101d60318a93151e0d4c4b940639722018c02fc05f154d018e01389e526722a8a02fc0511526005c18392b112e501460288973004e27942648a8f02a6126c381831b27ee0d3489a4051801628ea013c205004e03145c88aa6804f009c028849b035e1c044b98017013a13fc066830901e2060c03182d12269014624d8973004e017c0848aa2804f0814062809900f6009c0478421002e43cc0284027840a0264062807b013a06d40138703035e13fc066852701e20614400810b0f2a369403a867d06060ad4a2d92bb0171009e08681110132023c381802700f504460868aa309362f7c4b9410d8066126c4b9805f0213108454b40f5841a005a077c311036a006473c827300da04f436040c581de00cc24d801f13ca25cc2108a9700be096455382f7018903be00f89e501de0c1400b40ef81de023c00f960b00f503be00f870909362a8c4b9809d2c1613fc99880f0818b1c3c05e967724e61b3a05ec017028e171400c8001172204a400f8305021901b600b84a513be0d5202ac001252d011e0758028803f01b4077837b003e06bc02380552d3e499440191bb13322c340a184b9160a0d2c588401f81ea2c4c036800106f603bc0d780c501ea263429387fd0fa609bc50793410ffe1d3400f80bd0a1226645828a9302aa44d40b9834d1186042c9c9849924da051c083884681eb0dec07780c5017a5a944cc809d019a01b45e8818315264bcc1a68c831185011e077801f008e2634284907a808f266407a80ef018a0154507800b00da0dec531810900ba060c89a834d1906011a084c0c500da0dec5498b3927d103d61bd809d133103be00f8b1680e70af46d540559636007c58b80551331018e2cf94c90dba12ea02ac01f2a6601b4507852b06f6167c27f80ef013a009c06692c10a4e187c07881850dba20042f5810b0f2a20e40a382f728b606fc3518b11024e564416d8ae6804f06bc013401f803e283c210806d133203bc58d401f88420004507805500e6018c00f86530eda0ea200fc653003202a41eb8f01003e35da031c06300e64924329870f141e00041df87f7021207fc07a83a8821301cc387806300020efc9248019017a03d4165829d25c24ca207ac0091dd200344e9801680e7108403180bd003201cc00c824b07d1015600c870f00c61084343868f00aa01ca031c109163603d40318b0c821301b4210899901de283a07ac06d036e140c94982490dfe2c6c2108a0f0b3e00640778407131e12bc014800123c503be1bd805f1609007e1e692a90a9248e400f40bd8016298a04dc5f704c6172a04ac343069101e6159801680d73acc65e83b280a301445d084ef013a1c5c05e81431a861cdc0aa874d02f2044408a823b00d5017e0a1927925b9005e00b805f15821c5c94984ef24d2006401480ef06ca0d34210851513062b14559809d017a0daa02fc515002e01e457080951dd210845558ac500be096417f89f680f31a5c28a8017012a026c12c8078813f108402f40178a2a025400b8add09e6260a00bc0171511024e30287891056109200bc3290032027c56e801715824a0c1a681091d0d005e00b813b01261c4434492370626063408c4093812603d44fb409395c204ec00b8add012a4b2c4018811012618049d781b5025e08fc6d240f5802e027c56e830f1582212417b8140802f2aac56e813f15824a0c42482f706020d34570809f01ea2b341988016827f04fc56e80952596200c40889f7028a2b1496e8596828b025404f8983267e2acc0a98add25961ffc3a6939302e6000408581b503ba47e209fc09f036a4c2c18d86790a3604ee07a8acc813f03bc04f40f593062b7427e80f515c204ec5c88add03560254932800b15824cdc1a68533117a22e42dc834e827703d45708b9115122b0407a8ae115ba13f400c851525060d340b18047021308cc13840f588b2143456e84fd15ba12fc83d40cd813a10b204dc3810616114c8d889f680f310845624073800221da023c697002f230cb1f8072802b043c005c24f0112093c00a80170bfe00a407a809b036a01e40238f192dc2002c8ba93d308ea3ccc0148015049e1a7c9ec831b0622032ca728251199204ec3dc8867101a0a8c09e85d3119e05ec066823f0a5e04fc9da89ac80f3002c8ba93d300524f6c34d80f4808f002c8ba8f3327a600a400a824f013606d41ea93db02121a6c18d8311071e2b8451c8fdd00f2016415c80471eb1026eaf1801580322102005c24f0016210471085792c05002e12785ff003205140548015054600a404d82610015026e799824f1916539495e8dff013602a4127836f063606d418880ad1fba259204dc24f01360dbc1888022828b093c00c814706de3ccc12781b507322e44919836d0ce6380c3708335091a0dd427d413f84c21464713413b9e7e098471340db83a209ca001c09d01b6000c37841198d761afc335866d0232315209bc00104d904d6051818b06de058c00085ee8257136411a81f2825303245078965025228cc089845503ea275c44988970e0e013c2939337069a5aa42dc8ae508fa4ec44f2412982263ba42108a0f08aa285c4fe825905f227da002c005137d01c600280708117001404540a1800a0282092c0050969045e002857e822b00145994113800a) (ReplayFast.packedGroup 6 0x460108015015200b400b8011000e426c909800b007e0b347668ec52e2600f200ac0210146005c0088007002a00741aa804d014609c4119939b29e60c64069401d8042028c00b8011000e081400e804d014609c411983152735007606f80170016039c65e80e303aa363476187690f7633c414d4015802e001c00a9609059e2ff200ac007002e008400e8355002a062c2b680a4802b001c00b8021014600741aa80fb01be002c008810304e2468c119845900c2005200ec0210146005c0058011000e081484d822103d20074063804d8316029a010c0170022001c00c8021001e09c4119835921b9008600380170022087c0f390dd2366051a00ec01701ea0172008c0070042028c00b801d08b20044054806306a9004600b8021014600a42b58007003a004422c8037005a018a01bc00b006e0b3407240378016363419e8fc4803b013400b8021000e00740548289001600dc1679057121642c201bc00b0985007600b804d0042028c014856b0016001c00e80fb005a091400ac05f00290076005804d002e00840038355006e335c00e889080bf0b3c4d490b100d100566c68d6f21620052026c0170042028c003804d08b2004411080a900be018e07d91a3014d017e11080a9062a03d2008c459002e041c16f80d12e2201ac07d81e3002201f2026c00b040a005c01080a3000e013401680df00be08748588063059e01a66e7833d1fc5018e00590b1014600b406f80151b19017e010804d005a002c1028017000e088408390e9007d017685880e2809b002c1028017000e42c402682cd1d89013600597168043001c00b804d21ba051ca7a800f00320084b65404d800e089400c821f0b1e005c026864b0aea2fd427681a103da051ca7a80c7026200a4021805d053e509202ec493252e04041618504809b001c86e801680433d842a64015867a3f6a003c0070042013400a95632366002c00c80fb004a010c1f8811f026a2e440e78294804b4a9c2e94007809a00549cd832f004227ec2a191b301f6001c00783f103c6106c19880bf00ee129a003c021009a00549cd832f242646cc005801700320814003935723d21b94ab7930b29b2081c01240078042087c1128205009a00549cd832f25a627ec2a892132366002c00b801907e209cc0f194a708b2125c28492ad2162001c16490568043013400a802113f6193cab191b300be01742e9806303663e440698cd10269018e0c58019019e08ac061838f0335017e010804d00ba0c6c09a405d8042005400c800902b90086026801513f646cc010854b03fa0d1c029c0bd01a50086026801513f6150c2a8854b2736006410f8203004200442bd86530455005690e8015003200241154015802a013407d800f07e2014cac783792dbd014e00a804d001e0fc40f184590016005c00c921d003e014c05b902521620ea445d93010036083c1154053802a04bc17992db017a01c200ac315043e079c013800b009a005c112821f0b3a076c0ac805303c60fc490e810f033a134430280150c45014e026821f05d205440d081ed243a563c026851d043e08942de801901f608ac1b48573010607140b88052809b01340a380a90016017402f88070ce60bbc22c803680bf01340a380a90c960c64abc959d2e8a0074737866480bb01340a380a90c960884083889105be342400e80ff065e154c40380d1260a08f473791e880a315d405e80be809b06ec0a3804d002e028c01480af01190136ae78016808f039cae78e23075900e6b8782b1058e3afa019c11b068100c6051807e80570e0ca62812480474cfc013400380460aa422a8113004e008c00f870907121ea49239267044e02ec00183c7262a024413940158c0a209441692470f6220ec288850f060e56b2001c02302c6005c00584d112de00ac00a8a630a26229445480312362294c17c80028063008c0058a6312de3fc453e402b8032011a011c019000a011c5c88005002a00140158023000a009c043800b14ea2a0428984bd0176153c02e4023801629f2002c02b004e00cc5c884c9010e005c90e8005078a02ec4de8b3d15da2d4457f81a700a1001690e8017010e13245c880050356008c05a80bb006200e4034804d00a3054c14882fd0f2d008e5c881b5000a487498586ff2d260c6c01181ab06ee02ec04988050e764b2c1be81670292048c0794005a43a4c2c37f9693010e0c6c0028023012627044da880504fd00ce4b2802b1466009c22a84f3022500ae0158717004e4a4c210933909de044c4ee89652672115400b9339022602ec0d3809d142e037439a8737248e1f4c3a6827b04de089c516950d14461ce406c8a028057002c99c89d6804f009c4f28033267200ac549403380562a4c5c8803300a2017a019c02b00c62a42015c9730352005c01588af1166126c0198307004e000a015c02b154d017e02f8aa080074cbc3d7873b0e12000c0a7932f0f5e1cec3a9835d0e120274037800280570264019849b035a01ec03a809f265e21243d784ef100a00acad08033109e2a72015c09f00f6002c03a802713ca171404780170d120c5c0f686bf026628ec22c800b004e3f8401583b12ad62a1204fc07b00ea009c4f2808f05ee396c2aa866b013e2b941f1937d053d027e00b82f91519023e04c8a99093614040474099804e279404f8aa2811f4a0c27e897280f7)) (q (ReplayFast.packedGroup 6 0x87c0048001000e0fc40028003261601dc00e857a800f002400080050006014c003921d13f5001e00283f5002d00060048003000a02f400083c7000e15d4a138e03100e0154014804500ba10242b484e90f6a1f7c1e98078800f000c000804500ba00fc02a803527321ef43998017000e081461b83d3004100260028146800f000c00280bd002a010a002c005063e00241f8800d03c6001400180a9000248d40908311063647e407e800100f6015402583d3000d00360048033000a0c6c004811b0012000c065800506ca034ca79800d023a04f422c8001078e02a406f805d008a13a43da87df00aa0e341f882730122018c04180750a3a0d841e9805f00f2041408b400d800a2e84210850307ce0032004c003000a0c6c05480d3062201b2002c00500020f1c014805d0802046c01d4005800600040548005040a08741e380df002e039c022804716c200da002c003015200141aa8016800b0bdc004801f069a00ac3d6881100061a5c00b80a900020f1c06f8e2300aa001402387b90fe2131c3858319015200042ce959d2426177424e86010c460452004c0170006116c00180a9078e005c191812f2ca6013c06980cb094a02c400780090119003e17b801f01c21eb440880a900021674711930500d2180400788690229003e1a680a905ee00042ce849f09de03dca90862300cd001602e803f00a2219c0254003801e2e4400882250022004c001800f036a4d5c90e8149025a0fc47ee857b000a023a009c011001e06d4572921d015a4af407c4011801e0c6c00183f1005a005c0078311036a04f400892351a2e004c7ee8523007d004e1e391f900b20d9c1394011801e000c09e81b507e204740088fdd000a008c03f8075004a01c404381650dca04e411d846f00a90046001811d078e003c09e81b506220fc40168017021606543ab85d307ae05341b3849104ee00c45d0834d002203b44b28a3301924902008c05b2b65000e0a3800f0636004400b8003001e38641aa4011802e000c0078365063e19cc04084a50a4601847ee40038022003c188831b036a077498280d50005004602483b1075e005c00783c704ee0e3c1c6836506220c6c18f81dd00ae12947d09691257a322c2ac9293040202cc1628fdd08de00e2007c019001e22ec1128128801f003c00c808b064200b4008806500aa0174022803f006e01040ad9398801f051c00c83c7005e01942af80510632005c2a98697008a4c14035875707ae028400981b7009a0b14013806f05ce00f400780851db2006c13980730cc9009e03e802680d701947ee8097006d009e035836905c5006600c8017002a0bdc11240198086009c1e3800904e202ac1eb802900ba50ec1f98018804f00041e380290076100402e40039cde47e40348fdd000500960128026800b09e4002409184f203ba001c2790005023e0958026811b09e406d4087832e009a003c00705d9020e0d2802680ff1364013407d86f2009a03dc0070cc101e6003972280ef09e4ae34075a54e009a039c27923b101c69cb802680df09e4790406ba626009a034c28d004d01960038f5080c708d4013405f8502009a02ec0071e8901560038f4c80a3001c74e404d800e3d3a025c0071e7d01160038d548087001c7a0403f800e3d5201ec27903f500ee0038dfe8073001c7d64037800e3c7a010c0071e8d007633c80268033001c7a44015816e007a008c08b06324e7a007c4a9008a115c07440078032004400e8001001e001c0a383f1004212a41c38121002a44a409b4021803a00dc00880070002002c00b801500a200a401f856b0802008419e8e1a800f00dc00b801d0022001c1d4805107e900de01b8039007612a41c38c1b026d00ee008801d001e00ec13b4039803a00e400b403b806e004400e800f028e09cc8e980c107ad00de00e8017000e0fd2010c017003a001c6c582b100c9007600380210052005c01d802d02361d44000801c8043005c014801101d6008413b811b009900860048001006e00b40104037801200da01cc007007100ee01d80a9000e01740dc821703ad00de01e805c802308140038017001600441128001006e0abc02190b108b202f4339404380860adc7274043800e42641619090806f00dc10280170022089410f8001002a0bec02580430ae615d42c78007011212a41c3865315ca063c63585350dca4c2c1b4404b80aa0ac400395d6807f001c80882b1204900de0088146802b002c00b8007068601e404d90b100321164103955f006d004600b8007002a00fc00880a9009500460038275208600b4008403f8012028c000805f005a00fa02fc017002a017600384a501525b5201ec00b01ce2fe43b487bb0aca001cb688029080200f46924015802a005c003805d005a012a02ec015002e01360038084802b002400a802d0002028c01fc0170043001c0148751003b100477040158012002c102800101ce2fe43b487bb0146005c01f8021003a00540e1840108ee347a01fc00b040a00040738bf90ed21eec00b8565014600f600396d10052338c678808c8077001c2524037800e0cb404a84010135008600384aa803b001c69f4015800e01cc6a44011800e0b3c01d40078002001c00580170042028c00a802d015200441028fdd2c12492c16683a680230084051801501523e340168017000e004401b924b07ad) (q (ReplayFast.packedGroup 1 0x16000854e8007144c000c0050012087c0018005017a001c0008673001206d40a3930b00ee055c00e851c801300140018007017a035a003c007000a) (ReplayFast.packedGroup 0 0x3000200ea001c0050016000a000c0010111)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32813 : (runProg 6 (evenMask 217) (s32813,get4 s32813 0) p32813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h62 h68 h76 h78 h82 h88 h90 h100 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R (R Z7409 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z967,Z5253,Z967,Z967⟩,⟨(R u38 Z1943 38),(R Z6212 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2806,(R Z6904 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z4191,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u65 Z226 65)⟩,⟨Z1168,(R (R Z5417 u62 62) u126 126),Z1168,Z1168⟩,⟨Z2156,Z6414,Z2156,Z2156⟩,⟨(R u63 Z3037 63),Z7012,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4773,(R Z7692 u108 108),(R u65 Z447 65)⟩,⟨Z1401,(R (R Z5706 u62 62) u126 126),Z1401,Z1401⟩,⟨(R u38 Z2366 38),Z6667,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3269 63),Z7136,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5112 u78 78) u90 90),Z7839,(R u15 Z728 15)⟩,⟨Z1606,(R Z6006 u68 68),Z1606,Z1606⟩,⟨Z2594,(R Z6782 u68 68),Z2594,Z2594⟩,⟨Z3525,(R Z7247 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3813,(R (R Z7500 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z5296,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6264,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6932 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z265 38),Z4298,Z7585,(R u38 Z265 38)⟩,⟨Z1277,Z5504,Z1277,Z1277⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨Z3091,(R Z7041 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4812 u62 62) u126 126),Z7728,(R (R Z510 u78 78) u90 90)⟩,⟨(R u76 Z1440 76),Z5824,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2475 u40 40),(R (R Z6714 u68 68) u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3320,(R Z7176 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5171 u62 62) u78 78) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6040,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),(R Z6807 u68 68),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3593,(R Z7269 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R (R Z7518 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1065,(R Z5329 u90 90),Z1065,Z1065⟩,⟨Z2110,Z6342,Z2110,Z2110⟩,⟨(R u49 Z2929 49),Z6960,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4466 u62 62) u126 126),Z7609,(R u79 Z328 79)⟩,⟨Z1298,(R (R (R Z5541 u62 62) u90 90) u126 126),Z1298,Z1298⟩,⟨(R Z2263 u36 36),Z6579,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R Z3123 u108 108),(R (R Z7083 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4890,(R Z7759 u108 108),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1493,(R (R Z5861 u62 62) u126 126),Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3412,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1791,Z6111,Z1791,Z1791⟩,⟨Z2691,(R Z6838 u68 68),Z2691,Z2691⟩,⟨Z3644,(R (R Z7307 u24 24) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R (R Z7536 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1095,Z5371,Z1095,Z1095⟩,⟨Z2140,(R (R Z6372 u24 24) u88 88),Z2140,Z2140⟩,⟨(R Z2987 u62 62),Z6991,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4710,Z7641,(R (R Z379 u24 24) u40 40)⟩,⟨Z1370,(R (R (R Z5586 u62 62) u90 90) u126 126),Z1370,Z1370⟩,⟨Z2339,(R Z6611 u108 108),Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z7101,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5069 u78 78),Z7792,(R u79 Z659 79)⟩,⟨Z1517,(R Z5970 u68 68),Z1517,Z1517⟩,⟨(R u49 Z2543 49),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,(R Z7221 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z939,Z5218,Z939,Z939⟩,⟨Z1897,(R Z6174 u82 82),Z1897,Z1897⟩,⟨(R u113 Z2744 113),(R Z6871 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3699,Z7356,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3764,Z7442,(R u1 Z7 1)⟩,⟨Z973,Z5262,Z973,Z973⟩,⟨Z1989,(R Z6223 u82 82),Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R Z6908 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4234,(R (R Z7564 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z5430 u62 62) u90 90) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2170,Z6438,Z2170,Z2170⟩,⟨(R u127 Z3051 127),Z7023,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,Z4781,Z7696,Z455⟩,⟨Z1409,Z5734,Z1409,Z1409⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z6676 u108 108),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3273 63),(R Z7158 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5135 u78 78),(R Z7844 u108 108),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R (R Z6011 u68 68) u108 108),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,(R (R Z7252 u82 82) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R (R Z7504 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z1025,(R (R Z5302 u62 62) u126 126),Z1025,Z1025⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6280,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 Z2888 104),(R (R Z6947 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4311 u62 62) u126 126),Z7593,(R Z294 u78 78)⟩,⟨(R Z1285 u90 90),(R Z5510 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2229,(R Z6551 u108 108),Z2229,Z2229⟩,⟨Z3099,(R (R Z7048 u82 82) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4825 u62 62) u90 90) u126 126),Z7733,(R u15 Z531 15)⟩,⟨Z1457,(R (R Z5836 u62 62) u126 126),Z1457,Z1457⟩,⟨(R Z2479 u40 40),(R Z6719 u68 68),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3327,(R Z7184 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),(R Z5175 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6063,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2673 u36 36),(R Z6812 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3614,(R Z7280 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3880,(R (R Z7522 u24 24) u88 88),(R (R Z87 u68 68) u82 82)⟩,⟨Z1072,(R Z5337 u90 90),Z1072,Z1072⟩,⟨Z2116,(R (R Z6354 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u113 Z2946 113),Z6967,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4550 u62 62) u126 126),Z7620,(R u79 Z340 79)⟩,⟨Z1303,(R Z5568 u90 90),Z1303,Z1303⟩,⟨Z2295,(R Z6584 u108 108),Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R Z4897 u62 62) u126 126),Z7763,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1497,(R (R Z5867 u62 62) u126 126),Z1497,Z1497⟩,⟨(R u113 Z2530 113),(R (R Z6743 u68 68) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5197,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1800 100),Z6131,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2700,(R (R Z6843 u68 68) u108 108),Z2700,Z2700⟩,⟨Z3651,(R (R Z7311 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4048 u62 62) u126 126),(R (R Z7542 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z1111,Z5397,Z1111,Z1111⟩,⟨Z2144,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2144,Z2144⟩,⟨(R Z2991 u62 62),(R Z6996 u108 108),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z406,(R (R Z4728 u62 62) u126 126),(R Z7647 u108 108),Z406⟩,⟨Z1381,Z5640,Z1381,Z1381⟩,⟨Z2344,Z6619,Z2344,Z2344⟩,⟨(R u127 Z3252 127),Z7106,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z688,(R Z5077 u78 78),Z7796,Z688⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z5976 u24 24) u68 68) u88 88),(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u49 Z2547 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,(R Z7226 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z949,(R Z5224 u90 90),Z949,Z949⟩,⟨(R Z1919 u102 102),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2756 38),(R (R Z6876 u68 68) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3706,Z7392,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R (R Z7491 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z980,Z5285,Z980,Z980⟩,⟨(R Z2002 u40 40),Z6236,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2846 127),(R Z6913 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z4247,Z7568,Z247⟩,⟨Z1236,Z5460,Z1236,Z1236⟩,⟨Z2180,Z6455,Z2180,Z2180⟩,⟨(R u127 Z3062 127),(R Z7029 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z478,(R Z4785 u90 90),Z7709,Z478⟩,⟨(R u76 Z1426 76),(R (R Z5742 u62 62) u126 126),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6686 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),(R Z7163 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5141 u78 78),(R Z7848 u108 108),(R u79 Z746 79)⟩,⟨(R Z1653 u88 88),(R Z6016 u68 68),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2632 113),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3560,(R Z7256 u82 82),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R (R Z7509 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z1048,Z5308,Z1048,Z1048⟩,⟨Z2083,(R (R Z6294 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u104 Z2899 104),(R (R Z6951 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4366 u62 62) u126 126),(R Z7600 u108 108),(R (R Z298 u78 78) u102 102)⟩,⟨Z1290,(R Z5529 u90 90),Z1290,Z1290⟩,⟨(R Z2237 u108 108),Z6558,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3110,Z7058,Z3110,Z3110⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4858 u62 62) u126 126),Z7742,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,(R (R Z5849 u62 62) u126 126),Z1479,Z1479⟩,⟨(R u49 Z2509 49),(R Z6723 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R Z7189 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z768 15),(R Z5179 u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1753 100),(R Z6083 u108 108),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2682,(R Z6816 u68 68),Z2682,Z2682⟩,⟨Z3619,(R (R Z7285 u82 82) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3982,(R (R Z7527 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1081,Z5350,Z1081,Z1081⟩,⟨Z2131,(R (R Z6362 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u113 Z2955 113),Z6979,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4646 u62 62) u126 126),(R Z7626 u108 108),(R u79 Z346 79)⟩,⟨Z1307,(R Z5573 u90 90),Z1307,Z1307⟩,⟨Z2319,Z6590,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4903 u62 62) u126 126),Z7767,(R u15 Z620 15)⟩,⟨Z1502,(R (R Z5871 u62 62) u126 126),Z1502,Z1502⟩,⟨(R u113 Z2534 113),(R (R Z6748 u68 68) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3455,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z885,Z5204,Z885,Z885⟩,⟨(R u100 Z1847 100),Z6140,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2719 49),(R Z6848 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,(R (R Z7317 u24 24) u88 88),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z194,(R Z4158 u78 78),(R (R (R Z7552 u24 24) u88 88) u108 108),Z194⟩,⟨(R (R Z1124 u82 82) u88 88),Z5404,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2148,(R (R Z6391 u24 24) u88 88),Z2148,Z2148⟩,⟨(R (R Z3013 u90 90) u126 126),Z7001,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4757 u78 78),Z7665,(R u1 Z424 1)⟩,⟨Z1390,(R (R Z5651 u62 62) u126 126),Z1390,Z1390⟩,⟨(R u38 Z2350 38),Z6628,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3256 127),Z7124,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,(R Z5099 u78 78),(R Z7810 u108 108),Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5988 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6769 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,(R Z7235 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z953,(R Z5230 u90 90),Z953,Z953⟩,⟨(R u38 Z1929 38),(R Z6194 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2783,(R Z6881 u68 68),Z2783,Z2783⟩,⟨Z3729,(R (R Z7399 u24 24) u88 88),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u65 Z23 65)⟩,⟨Z990,Z5292,Z990,Z990⟩,⟨(R u104 Z2009 104),Z6252,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2852 127),Z6917,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z4252 u62 62) u126 126),Z7578,(R u38 Z260 38)⟩,⟨Z1259,(R (R Z5493 u62 62) u126 126),Z1259,Z1259⟩,⟨(R Z2184 u108 108),Z6483,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3083,Z7033,Z3083,Z3083⟩⟩,⟨⟨Z484,Z4795,(R Z7723 u108 108),Z484⟩,⟨(R u76 Z1430 76),(R (R Z5751 u62 62) u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6703,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3316 u126 126),Z7169,(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5147 u62 62) u78 78) u126 126),Z7852,(R u79 Z750 79)⟩,⟨(R Z1657 u88 88),(R Z6022 u68 68),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2636 113),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,(R Z7263 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R (R Z7513 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1057,(R (R Z5312 u62 62) u126 126),Z1057,Z1057⟩,⟨Z2105,Z6311,Z2105,Z2105⟩,⟨(R u49 Z2914 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4417 u62 62) u90 90) u126 126),Z7604,(R u15 Z305 15)⟩,⟨Z1294,(R Z5536 u90 90),Z1294,Z1294⟩,⟨Z2243,Z6568,Z2243,Z2243⟩,⟨Z3119,(R (R Z7068 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),Z4883,(R Z7754 u108 108),(R u79 Z556 79)⟩,⟨Z1483,Z5855,Z1483,Z1483⟩,⟨(R u49 Z2517 49),(R Z6728 u68 68),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3395,(R Z7199 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5186 u62 62) u78 78) u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1786 u36 36),Z6096,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2687 100),(R (R Z6834 u68 68) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3637,(R Z7289 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4018,(R (R Z7531 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1085,(R (R Z5362 u62 62) u126 126),Z1085,Z1085⟩,⟨Z2136,(R (R Z6367 u24 24) u88 88),Z2136,Z2136⟩,⟨Z2965,Z6983,Z2965,Z2965⟩⟩,⟨⟨Z364,(R (R Z4672 u62 62) u126 126),Z7631,Z364⟩,⟨Z1343,(R Z5578 u90 90),Z1343,Z1343⟩,⟨Z2329,Z6598,Z2329,Z2329⟩,⟨(R u63 Z3237 63),Z7096,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5062 u78 78),Z7775,(R u15 Z634 15)⟩,⟨Z1508,(R Z5959 u68 68),Z1508,Z1508⟩,⟨(R u113 Z2538 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,(R Z7216 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z889,(R Z5208 u90 90),Z889,Z889⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨(R u113 Z2733 113),(R Z6859 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3684,Z7340,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z4186 u62 62) u78 78) u126 126),(R (R Z7556 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1129,Z5412,Z1129,Z1129⟩,⟨Z2152,(R (R Z6396 u24 24) u88 88),Z2152,Z2152⟩,⟨(R (R Z3017 u90 90) u126 126),Z7007,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4766 u78 78),Z7685,(R u65 Z437 65)⟩,⟨Z1395,(R (R Z5662 u62 62) u126 126),Z1395,Z1395⟩,⟨(R u38 Z2357 38),Z6659,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3260 127),Z7131,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,(R (R Z5108 u78 78) u90 90),Z7817,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5995 u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6777 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3517,(R (R Z7243 u82 82) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z963,Z5236,Z963,Z963⟩,⟨(R u38 Z1933 38),(R Z6200 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2802 u102 102),(R (R Z6887 u24 24) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3741,(R (R Z7403 u24 24) u88 88),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,(R Z7418 u108 108),(R u1 Z4 1)⟩,⟨Z969,(R (R Z5257 u62 62) u126 126),Z969,Z969⟩,⟨(R u38 Z1944 38),(R (R Z6214 u82 82) u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2814 63),(R Z6905 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4198 u90 90),(R (R Z7561 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1171,(R Z5424 u90 90),Z1171,Z1171⟩,⟨Z2167,Z6416,Z2167,Z2167⟩,⟨(R u127 Z3045 127),Z7014,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4777,Z7693,(R u65 Z449 65)⟩,⟨Z1403,(R (R Z5707 u62 62) u126 126),Z1403,Z1403⟩,⟨Z2375,Z6670,Z2375,Z2375⟩,⟨(R u63 Z3270 63),Z7144,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5114 u62 62) u78 78) u90 90) u126 126),Z7840,(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),(R Z6007 u68 68),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6783 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3534,(R Z7248 u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R (R Z7501 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5297 u62 62) u126 126),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6272,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6935,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z267 38),Z4299,Z7587,(R u38 Z267 38)⟩,⟨Z1280,(R (R Z5505 u62 62) u126 126),Z1280,Z1280⟩,⟨Z2191,Z6539,Z2191,Z2191⟩,⟨Z3093,(R Z7042 u82 82),Z3093,Z3093⟩⟩,⟨⟨Z512,(R Z4819 u90 90),Z7729,Z512⟩,⟨(R Z1442 u90 90),Z5826,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2476 u40 40),(R Z6715 u68 68),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3323,(R Z7177 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z755 79),(R Z5172 u78 78),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6046 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6808 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3596,(R Z7270 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R (R Z7519 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1069,(R Z5333 u90 90),Z1069,Z1069⟩,⟨Z2112,Z6346,Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z6962,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4468 u62 62) u126 126),Z7611,(R u79 Z331 79)⟩,⟨Z1299,(R Z5559 u90 90),Z1299,Z1299⟩,⟨(R (R Z2264 u12 12) u36 36),Z6580,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3124,(R (R Z7084 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4892,(R Z7760 u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1494,(R (R Z5862 u62 62) u126 126),Z1494,Z1494⟩,⟨(R u113 Z2527 113),(R Z6735 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3413,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5193,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1796 100),(R (R Z6115 u24 24) u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2692 100),(R Z6839 u68 68),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3645,(R (R Z7308 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4038,(R (R Z7537 u24 24) u88 88),(R Z139 u68 68)⟩,⟨Z1096,(R (R Z5372 u62 62) u126 126),Z1096,Z1096⟩,⟨Z2141,(R (R Z6378 u24 24) u88 88),Z2141,Z2141⟩,⟨(R Z2988 u62 62),Z6992,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4718 u62 62) u126 126),Z7642,(R u104 Z383 104)⟩,⟨Z1371,Z5601,Z1371,Z1371⟩,⟨Z2340,(R Z6612 u108 108),Z2340,Z2340⟩,⟨(R u127 Z3249 127),(R Z7102 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5071 u78 78),Z7793,(R u79 Z660 79)⟩,⟨(R Z1522 u62 62),(R Z5972 u68 68),(R Z1522 u62 62),(R Z1522 u62 62)⟩,⟨(R u49 Z2544 49),(R (R Z6760 u68 68) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R (R Z7222 u82 82) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z940,Z5220,Z940,Z940⟩,⟨Z1911,(R (R (R Z6177 u24 24) u82 82) u88 88),Z1911,Z1911⟩,⟨(R u113 Z2745 113),(R Z6873 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3701,Z7361,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3765,Z7458,(R u1 Z8 1)⟩,⟨Z974,Z5264,Z974,Z974⟩,⟨(R Z1998 u40 40),(R Z6227 u82 82),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6909 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4238,(R (R Z7565 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),Z5440,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2171,Z6442,Z2171,Z2171⟩,⟨(R u127 Z3056 127),Z7025,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4782,Z7701,Z459⟩,⟨Z1412,Z5736,Z1412,Z1412⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z6678 u108 108),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3274 63),Z7159,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z5136 u78 78),(R Z7845 u108 108),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R (R Z6012 u68 68) u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3543,(R Z7253 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R (R Z7506 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z1027,Z5305,Z1027,Z1027⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6283,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 Z2891 104),(R (R Z6948 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4340,Z7596,(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1286 u90 90),(R (R (R Z5520 u62 62) u90 90) u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2230,(R Z6552 u108 108),Z2230,Z2230⟩,⟨Z3101,(R Z7050 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4837 u62 62) u126 126),Z7737,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,Z5839,Z1470,Z1470⟩,⟨(R u104 Z2494 104),(R Z6720 u68 68),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3328,(R Z7185 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z762 15),(R Z5176 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨Z2678,(R (R Z6813 u68 68) u108 108),Z2678,Z2678⟩,⟨Z3616,(R Z7282 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R (R Z7523 u24 24) u88 88),Z88⟩,⟨Z1074,(R (R (R Z5339 u62 62) u90 90) u126 126),Z1074,Z1074⟩,⟨Z2122,(R (R Z6358 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u113 Z2947 113),Z6970,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4552 u62 62) u126 126),Z7622,(R u79 Z341 79)⟩,⟨Z1304,(R Z5569 u90 90),Z1304,Z1304⟩,⟨Z2300,Z6587,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4899,Z7764,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1499,(R (R Z5868 u62 62) u126 126),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z6745 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z875,Z5200,Z875,Z875⟩,⟨(R u100 Z1801 100),Z6135,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2705 49),(R Z6844 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3661,(R (R Z7314 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4122 u78 78),(R (R Z7543 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨Z1112,Z5399,Z1112,Z1112⟩,⟨Z2145,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2145,Z2145⟩,⟨Z2994,Z6997,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4730 u62 62) u126 126),Z7648,(R u1 Z408 1)⟩,⟨Z1382,Z5641,Z1382,Z1382⟩,⟨Z2345,Z6622,Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z7115,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,(R Z5084 u78 78),Z7806,Z689⟩,⟨(R (R Z1550 u78 78) u126 126),(R Z5978 u68 68),(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩,⟨(R u49 Z2548 49),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,(R Z7227 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z950,(R Z5227 u90 90),Z950,Z950⟩,⟨(R Z1920 u102 102),(R Z6182 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2765 38),(R Z6878 u68 68),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3719,Z7394,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3773,(R (R Z7492 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z984,Z5288,Z984,Z984⟩,⟨(R u104 Z2004 104),(R (R Z6238 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2847 127),(R Z6914 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z249,(R (R Z4249 u62 62) u126 126),Z7575,Z249⟩,⟨Z1238,(R (R Z5463 u62 62) u126 126),Z1238,Z1238⟩,⟨Z2181,Z6463,Z2181,Z2181⟩,⟨(R u127 Z3063 127),(R Z7030 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4788,Z7710,(R Z481 u12 12)⟩,⟨Z1427,(R (R Z5746 u62 62) u126 126),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6691,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7164 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5142 u78 78),Z7849,(R u79 Z747 79)⟩,⟨(R Z1654 u88 88),(R Z6017 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2633 113),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3566,(R Z7257 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3848,(R (R Z7510 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1051,(R (R Z5309 u62 62) u126 126),Z1051,Z1051⟩,⟨Z2095,(R (R Z6295 u24 24) u88 88),Z2095,Z2095⟩,⟨(R u104 Z2902 104),(R (R Z6953 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4367 u62 62) u126 126),Z7601,(R (R Z299 u78 78) u102 102)⟩,⟨Z1291,(R (R (R Z5531 u62 62) u90 90) u126 126),Z1291,Z1291⟩,⟨(R Z2238 u108 108),Z6559,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3112,Z7062,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z550 79),Z4877,(R Z7743 u108 108),(R u79 Z550 79)⟩,⟨Z1480,(R (R Z5851 u62 62) u126 126),Z1480,Z1480⟩,⟨(R u49 Z2511 49),(R Z6725 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3359,(R Z7191 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5180 u78 78),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1754 100),(R Z6084 u108 108),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2683 100),(R Z6817 u68 68),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3620,(R (R Z7286 u82 82) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3986,(R (R Z7528 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z1082,(R (R Z5351 u62 62) u126 126),Z1082,Z1082⟩,⟨Z2133,(R (R Z6363 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u113 Z2956 113),Z6980,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z349,(R (R Z4648 u62 62) u126 126),Z7627,Z349⟩,⟨Z1308,(R Z5574 u90 90),Z1308,Z1308⟩,⟨Z2326,Z6591,Z2326,Z2326⟩,⟨(R Z3175 u126 126),(R (R Z7093 u24 24) u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5057 u78 78),Z7768,(R u15 Z621 15)⟩,⟨Z1503,(R (R Z5872 u62 62) u126 126),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z886,Z5205,Z886,Z886⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6147,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2727 113),(R Z6854 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3680,(R (R Z7318 u24 24) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4173 u78 78),(R (R Z7553 u24 24) u88 88),(R u1 Z199 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5406,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2149,(R (R Z6392 u24 24) u88 88),Z2149,Z2149⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z7004 u108 108),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4761 u78 78),(R Z7673 u108 108),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z5652 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2352,(R Z6655 u108 108),Z2352,Z2352⟩,⟨(R u127 Z3257 127),Z7125,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,(R (R (R Z5101 u62 62) u78 78) u126 126),(R Z7811 u108 108),Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5991 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),(R Z6771 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3506,(R Z7237 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z960,(R Z5231 u90 90),Z960,Z960⟩,⟨(R u38 Z1930 38),(R Z6195 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2792,(R Z6882 u68 68),Z2792,Z2792⟩,⟨Z3732,(R (R Z7400 u24 24) u88 88),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3797,(R (R Z7497 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R Z992 u24 24),Z5293,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u104 Z2010 104),Z6256,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2855,(R (R Z6918 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z261,Z4262,Z7580,Z261⟩,⟨Z1260,Z5496,Z1260,Z1260⟩,⟨(R Z2185 u108 108),Z6518,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3085,Z7034,Z3085,Z3085⟩⟩,⟨⟨(R Z485 u12 12),Z4797,(R Z7724 u108 108),(R Z485 u12 12)⟩,⟨(R u76 Z1437 76),(R (R Z5752 u62 62) u126 126),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6706,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,Z7171,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),(R Z5165 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6023 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,(R (R (R Z6803 u24 24) u68 68) u88 88),Z2645,Z2645⟩,⟨Z3582,(R Z7264 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R (R Z7514 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1058,(R (R Z5326 u62 62) u126 126),Z1058,Z1058⟩,⟨Z2107,Z6315,Z2107,Z2107⟩,⟨(R u49 Z2917 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4418 u62 62) u90 90) u126 126),Z7606,(R u15 Z308 15)⟩,⟨Z1295,(R Z5537 u90 90),Z1295,Z1295⟩,⟨Z2245,Z6571,Z2245,Z2245⟩,⟨(R Z3120 u108 108),Z7069,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4885,Z7755,(R u79 Z557 79)⟩,⟨Z1490,(R (R Z5856 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u49 Z2522 49),(R Z6729 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3397,(R Z7200 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z794 79),(R Z5187 u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1787 u36 36),Z6100,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2688,(R Z6835 u68 68),Z2688,Z2688⟩,⟨Z3639,(R Z7290 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4022,(R (R Z7533 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1086,Z5367,Z1086,Z1086⟩,⟨Z2137,(R (R Z6368 u24 24) u88 88),Z2137,Z2137⟩,⟨Z2975,(R Z6987 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4692 u62 62) u126 126),Z7633,(R (R Z376 u24 24) u40 40)⟩,⟨Z1364,(R Z5581 u90 90),Z1364,Z1364⟩,⟨Z2330,Z6600,Z2330,Z2330⟩,⟨(R u63 Z3238 63),Z7097,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z5065 u78 78),(R Z7787 u108 108),(R u79 Z656 79)⟩,⟨Z1511,(R (R Z5962 u68 68) u82 82),Z1511,Z1511⟩,⟨(R u113 Z2540 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,(R Z7217 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z917,Z5211,Z917,Z917⟩,⟨(R u38 Z1873 38),Z6159,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2738 113),(R Z6860 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7343,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z4188 u62 62) u78 78) u126 126),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z5413,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2153,(R (R Z6398 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u63 Z3024 63),Z7008,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4767 u62 62) u78 78) u126 126),Z7687,(R u65 Z440 65)⟩,⟨Z1396,(R (R Z5692 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u38 Z2359 38),Z6660,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3261 127),(R Z7132 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,(R (R Z5109 u78 78) u90 90),(R Z7833 u108 108),Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5996 u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6778 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3519,(R Z7244 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z964,Z5245,Z964,Z964⟩,⟨(R u38 Z1934 38),(R Z6204 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z6901 u82 82),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,⟨Z3756,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,Z7419,(R u1 Z5 1)⟩,⟨Z970,Z5260,Z970,Z970⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z6215 u82 82) u108 108),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u63 Z2815 63),(R Z6906 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4206,(R (R Z7562 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1174,(R Z5425 u90 90),Z1174,Z1174⟩,⟨Z2168,Z6426,Z2168,Z2168⟩,⟨(R u127 Z3049 127),Z7015,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4778,Z7694,(R u65 Z450 65)⟩,⟨Z1405,(R (R Z5731 u62 62) u126 126),Z1405,Z1405⟩,⟨(R (R Z2395 u102 102) u126 126),Z6672,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3271 63),Z7148,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5127 u78 78),Z7841,(R u15 Z735 15)⟩,⟨(R Z1628 u24 24),(R Z6008 u68 68),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),(R Z6790 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,(R Z7249 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R (R Z7502 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z5299,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6276 u108 108),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6944,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z276,(R (R Z4309 u62 62) u126 126),Z7588,Z276⟩,⟨(R Z1282 u90 90),(R (R Z5507 u62 62) u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2198,Z6540,Z2198,Z2198⟩,⟨Z3094,(R Z7043 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z524 15),(R Z4820 u90 90),Z7730,(R u15 Z524 15)⟩,⟨Z1447,Z5828,Z1447,Z1447⟩,⟨Z2477,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2477,Z2477⟩,⟨Z3324,(R Z7178 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),(R Z5173 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6047 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u36 36),(R Z6809 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3602,(R Z7271 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3872,(R (R Z7520 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1070,(R Z5334 u90 90),Z1070,Z1070⟩,⟨Z2113,Z6348,Z2113,Z2113⟩,⟨(R u113 Z2940 113),Z6965,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4510 u62 62) u126 126),(R Z7618 u108 108),(R u79 Z334 79)⟩,⟨Z1301,(R (R (R Z5565 u62 62) u90 90) u126 126),Z1301,Z1301⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6582 u108 108),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3140 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4893 u62 62) u126 126),(R Z7761 u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1495,Z5863,Z1495,Z1495⟩,⟨(R u113 Z2528 113),(R Z6738 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3417,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5194 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1798 100),Z6117,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2693 100),(R Z6840 u68 68),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3647,(R (R Z7309 u24 24) u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z153,(R (R Z4045 u62 62) u126 126),(R (R Z7538 u24 24) u88 88),Z153⟩,⟨(R Z1102 u24 24),Z5393,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2142,(R (R Z6380 u24 24) u88 88),Z2142,Z2142⟩,⟨Z2989,Z6993,Z2989,Z2989⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4720 u62 62) u126 126),Z7644,(R u104 Z394 104)⟩,⟨Z1375,Z5606,Z1375,Z1375⟩,⟨Z2342,Z6615,Z2342,Z2342⟩,⟨(R u127 Z3250 127),Z7103,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z669 u78 78),(R (R (R Z5072 u62 62) u78 78) u126 126),Z7794,(R Z669 u78 78)⟩,⟨Z1528,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1528,Z1528⟩,⟨(R u49 Z2545 49),(R (R Z6761 u68 68) u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,(R Z7223 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z941,(R (R Z5221 u62 62) u126 126),Z941,Z941⟩,⟨Z1912,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1912,Z1912⟩,⟨Z2750,(R (R Z6874 u68 68) u108 108),Z2750,Z2750⟩,⟨Z3703,Z7387,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R (R Z7489 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z978,Z5266,Z978,Z978⟩,⟨(R Z1999 u40 40),(R Z6230 u82 82),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2840 127),(R Z6911 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4242,(R (R Z7566 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),(R (R Z5442 u62 62) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2172,Z6443,Z2172,Z2172⟩,⟨(R u127 Z3057 127),Z7026,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z465,(R (R Z4783 u62 62) u126 126),(R Z7707 u108 108),Z465⟩,⟨(R Z1418 u12 12),(R (R Z5737 u62 62) u126 126),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z6679 u108 108),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3295 127),Z7160,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5137 u62 62) u78 78) u126 126),(R Z7846 u108 108),(R u79 Z744 79)⟩,⟨Z1644,(R Z6014 u68 68),Z1644,Z1644⟩,⟨(R u113 Z2623 113),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,(R Z7254 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3832,(R (R (R Z7507 u24 24) u88 88) u108 108),Z35⟩,⟨Z1045,(R (R Z5306 u62 62) u126 126),Z1045,Z1045⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6288,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2896,(R (R Z6949 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R Z296 u102 102),Z4364,Z7597,(R Z296 u102 102)⟩,⟨Z1287,(R Z5521 u90 90),Z1287,Z1287⟩,⟨Z2235,Z6555,Z2235,Z2235⟩,⟨Z3106,(R Z7052 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4848 u62 62) u126 126),Z7739,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,(R (R Z5842 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u104 Z2495 104),(R Z6721 u68 68),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3351,(R Z7186 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5177 u62 62) u78 78) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1736 u36 36),Z6068,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2679 100),(R Z6814 u68 68),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3617,(R (R Z7283 u82 82) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R (R Z7525 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1075,Z5341,Z1075,Z1075⟩,⟨Z2125,(R (R Z6359 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u113 Z2952 113),Z6972,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4634,(R Z7623 u108 108),(R u79 Z343 79)⟩,⟨Z1305,(R (R (R Z5571 u62 62) u90 90) u126 126),Z1305,Z1305⟩,⟨Z2314,Z6588,Z2314,Z2314⟩,⟨(R u127 Z3164 127),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,(R (R Z4900 u62 62) u126 126),Z7765,Z618⟩,⟨Z1500,Z5869,Z1500,Z1500⟩,⟨(R u113 Z2532 113),(R Z6746 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z878,Z5201,Z878,Z878⟩,⟨Z1817,Z6136,Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z6846 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3665,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4126 u78 78),(R (R Z7544 u24 24) u88 88),(R (R Z166 u12 12) u36 36)⟩,⟨Z1122,Z5401,Z1122,Z1122⟩,⟨Z2146,(R (R Z6388 u24 24) u88 88),Z2146,Z2146⟩,⟨Z3005,Z6998,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4732 u62 62) u126 126),Z7650,(R u1 Z414 1)⟩,⟨Z1388,(R (R Z5649 u62 62) u126 126),Z1388,Z1388⟩,⟨Z2347,Z6623,Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z7118,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z5086 u78 78),Z7807,Z690⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5982 u68 68),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u49 Z2549 49),(R Z6767 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,(R Z7228 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z951,(R Z5228 u90 90),Z951,Z951⟩,⟨(R Z1922 u102 102),(R Z6186 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2769 38),(R Z6879 u68 68),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3725,Z7395,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R (R Z7493 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z985,Z5290,Z985,Z985⟩,⟨(R u104 Z2006 104),(R (R Z6240 u24 24) u88 88),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2849 127),(R Z6915 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4250 u62 62) u126 126),Z7576,(R u38 Z251 38)⟩,⟨Z1239,Z5484,Z1239,Z1239⟩,⟨Z2182,(R Z6475 u108 108),Z2182,Z2182⟩,⟨Z3068,Z7031,Z3068,Z3068⟩⟩,⟨⟨(R Z482 u12 12),Z4791,Z7711,(R Z482 u12 12)⟩,⟨(R u76 Z1428 76),Z5747,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6695,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7166 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5144 u78 78),Z7850,(R u79 Z748 79)⟩,⟨Z1655,(R Z6018 u68 68),Z1655,Z1655⟩,⟨(R u113 Z2634 113),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R Z7261 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3849,(R (R Z7511 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1052,Z5310,Z1052,Z1052⟩,⟨Z2099,(R (R Z6296 u24 24) u88 88),Z2099,Z2099⟩,⟨(R Z2907 u88 88),(R (R (R Z6954 u24 24) u88 88) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z300,(R Z4378 u90 90),Z7602,Z300⟩,⟨Z1292,(R Z5534 u90 90),Z1292,Z1292⟩,⟨(R Z2240 u108 108),Z6563,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3115,Z7065,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z551 79),Z4879,Z7744,(R u79 Z551 79)⟩,⟨Z1481,(R (R Z5852 u62 62) u126 126),Z1481,Z1481⟩,⟨(R u49 Z2515 49),(R (R Z6726 u68 68) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,(R Z7192 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5182 u62 62) u78 78) u126 126),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1763 u102 102),Z6087,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2684,(R Z6826 u68 68),Z2684,Z2684⟩,⟨Z3632,(R Z7287 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3998,(R (R Z7529 u24 24) u88 88),(R u1 Z100 1)⟩,⟨Z1083,Z5359,Z1083,Z1083⟩,⟨Z2134,(R (R Z6364 u24 24) u88 88),Z2134,Z2134⟩,⟨(R u113 Z2958 113),Z6981,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z353,Z4656,Z7628,Z353⟩,⟨Z1311,(R (R (R Z5576 u62 62) u90 90) u126 126),Z1311,Z1311⟩,⟨Z2327,Z6595,Z2327,Z2327⟩,⟨(R u63 Z3232 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5058 u78 78),(R Z7771 u108 108),(R u15 Z622 15)⟩,⟨Z1505,(R Z5955 u68 68),Z1505,Z1505⟩,⟨(R u113 Z2536 113),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z887,Z5206,Z887,Z887⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z6151 u108 108),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2731 113),(R Z6857 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3682,(R (R Z7319 u24 24) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4174 u78 78),(R (R Z7554 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R Z1127 u82 82),(R (R Z5407 u62 62) u126 126),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2150,(R (R Z6394 u24 24) u88 88),Z2150,Z2150⟩,⟨(R Z3015 u90 90),Z7005,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z429,(R Z4764 u78 78),Z7677,Z429⟩,⟨Z1393,Z5659,Z1393,Z1393⟩,⟨(R u38 Z2353 38),(R Z6656 u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3258 127),Z7127,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,(R (R Z5103 u78 78) u90 90),Z7813,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5992 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6775 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3514,(R Z7238 u82 82),Z3514,Z3514⟩⟩,⟨⟨Z961,(R Z5232 u90 90),Z961,Z961⟩,⟨(R u38 Z1931 38),(R Z6198 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6883 u68 68),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3735,(R (R Z7401 u24 24) u88 88),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R (R Z7498 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z1005,Z5294,Z1005,Z1005⟩,⟨Z2015,Z6260,Z2015,Z2015⟩,⟨Z2859,Z6920,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z262 38),Z4282,(R Z7583 u108 108),(R u38 Z262 38)⟩,⟨Z1273,(R (R Z5502 u62 62) u126 126),Z1273,Z1273⟩,⟨(R Z2186 u108 108),Z6530,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3086,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4798 u62 62) u126 126),(R Z7726 u108 108),(R u76 Z489 76)⟩,⟨Z1438,(R (R Z5822 u62 62) u126 126),Z1438,Z1438⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6710,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R Z7173 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),(R Z5166 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6026 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2647,Z2647⟩,⟨Z3589,(R (R Z7267 u82 82) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R (R Z7516 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1059,(R Z5327 u90 90),Z1059,Z1059⟩,⟨Z2108,Z6318,Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4419 u62 62) u90 90) u126 126),(R Z7607 u108 108),(R u15 Z309 15)⟩,⟨Z1296,(R Z5538 u90 90),Z1296,Z1296⟩,⟨Z2248,Z6572,Z2248,Z2248⟩,⟨(R Z3121 u108 108),Z7079,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 Z594 76),Z4887,Z7757,(R u76 Z594 76)⟩,⟨Z1491,(R (R Z5859 u62 62) u126 126),Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z6730 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R Z7201 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5189 u62 62) u78 78) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1788 u36 36),(R Z6103 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2689 100),(R Z6836 u68 68),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3641,(R Z7291 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u65 Z128 65)⟩,⟨Z1093,Z5369,Z1093,Z1093⟩,⟨Z2138,(R (R Z6370 u24 24) u88 88),Z2138,Z2138⟩,⟨Z2981,Z6989,Z2981,Z2981⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4706 u62 62) u126 126),(R Z7638 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1366,(R (R (R Z5583 u62 62) u90 90) u126 126),Z1366,Z1366⟩,⟨Z2331,Z6607,Z2331,Z2331⟩,⟨(R u63 Z3241 63),Z7098,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5066 u78 78),(R Z7789 u108 108),(R u79 Z657 79)⟩,⟨Z1512,(R (R Z5963 u68 68) u82 82),Z1512,Z1512⟩,⟨Z2541,(R (R Z6754 u68 68) u82 82),Z2541,Z2541⟩,⟨Z3465,(R Z7218 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z922,Z5214,Z922,Z922⟩,⟨(R u38 Z1874 38),Z6163,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2739 113),(R Z6861 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3688,Z7350,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4189,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R (R Z5414 u62 62) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2154,(R (R Z6399 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u63 Z3025 63),Z7010,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4768,Z7689,(R u65 Z441 65)⟩,⟨Z1398,Z5696,Z1398,Z1398⟩,⟨Z2361,Z6662,Z2361,Z2361⟩,⟨(R u127 Z3263 127),Z7133,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5110 u78 78) u90 90),(R Z7834 u108 108),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5999 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3521,(R Z7245 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z965,(R (R Z5246 u62 62) u126 126),Z965,Z965⟩,⟨(R u38 Z1941 38),(R Z6210 u82 82),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z6902 u82 82),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,⟨Z3758,(R (R Z7407 u24 24) u88 88),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z7441,(R u1 Z6 1)⟩,⟨Z972,Z5261,Z972,Z972⟩,⟨Z1977,(R Z6222 u82 82),Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R Z6907 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4230,(R (R Z7563 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),(R Z5427 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2169,(R Z6430 u108 108),Z2169,Z2169⟩,⟨(R u127 Z3050 127),(R Z7022 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4780,Z7695,(R u65 Z452 65)⟩,⟨Z1407,Z5732,Z1407,Z1407⟩,⟨(R (R Z2396 u78 78) u102 102),(R Z6675 u108 108),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3272 63),Z7150,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5134 u78 78),(R Z7843 u108 108),(R u15 Z741 15)⟩,⟨Z1629,(R (R Z6010 u68 68) u108 108),Z1629,Z1629⟩,⟨(R u49 Z2610 49),(R Z6791 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,(R Z7251 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R (R Z7503 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z1023,Z5301,Z1023,Z1023⟩,⟨(R u104 Z2064 104),Z6279,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2886,(R (R Z6946 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z285,(R (R Z4310 u62 62) u126 126),(R Z7592 u108 108),Z285⟩,⟨(R Z1283 u90 90),(R (R Z5508 u62 62) u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2215,Z6547,Z2215,Z2215⟩,⟨Z3096,(R Z7044 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z525 15),(R Z4822 u90 90),Z7731,(R u15 Z525 15)⟩,⟨Z1452,Z5833,Z1452,Z1452⟩,⟨(R Z2478 u40 40),(R Z6718 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3325,(R Z7180 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R Z5174 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6048 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2672 u36 36),(R Z6810 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3613,(R (R Z7278 u82 82) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R (R Z7521 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z1071,(R Z5336 u90 90),Z1071,Z1071⟩,⟨Z2115,(R (R Z6350 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u113 Z2943 113),(R Z6966 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4512 u62 62) u126 126),Z7619,(R u79 Z335 79)⟩,⟨Z1302,(R Z5566 u90 90),Z1302,Z1302⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6583 u108 108),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R Z3149 u62 62),(R (R Z7086 u24 24) u88 88),(R Z3149 u62 62),(R Z3149 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4894,(R Z7762 u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1496,(R (R Z5865 u62 62) u126 126),Z1496,Z1496⟩,⟨(R u113 Z2529 113),(R Z6742 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5195,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1799 100),Z6119,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2695,(R Z6842 u68 68),Z2695,Z2695⟩,⟨Z3649,(R (R Z7310 u24 24) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4046 u62 62) u126 126),(R (R (R Z7541 u24 24) u88 88) u108 108),(R (R Z163 u12 12) u36 36)⟩,⟨Z1110,(R (R Z5396 u62 62) u126 126),Z1110,Z1110⟩,⟨Z2143,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2143,Z2143⟩,⟨(R Z2990 u62 62),Z6995,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4726 u62 62) u126 126),Z7646,(R (R Z400 u68 68) u88 88)⟩,⟨Z1376,(R (R Z5607 u62 62) u126 126),Z1376,Z1376⟩,⟨Z2343,Z6616,Z2343,Z2343⟩,⟨(R u127 Z3251 127),Z7104,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z680,(R (R Z5074 u78 78) u90 90),Z7795,Z680⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R (R Z5975 u24 24) u68 68) u88 88),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u49 Z2546 49),(R (R Z6762 u68 68) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,(R Z7224 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z948,(R Z5222 u90 90),Z948,Z948⟩,⟨(R Z1918 u102 102),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,(R (R Z6875 u68 68) u108 108),Z2753,Z2753⟩,⟨Z3704,(R Z7388 u108 108),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R (R Z7490 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z979,(R (R Z5267 u62 62) u126 126),Z979,Z979⟩,⟨(R Z2001 u40 40),(R Z6232 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z6912 u82 82) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z244,Z4246,Z7567,Z244⟩,⟨Z1235,(R (R Z5453 u62 62) u126 126),Z1235,Z1235⟩,⟨Z2179,Z6446,Z2179,Z2179⟩,⟨(R u127 Z3061 127),(R Z7027 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z476,Z4784,Z7708,Z476⟩,⟨Z1425,Z5740,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6683 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),Z7162,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5140 u78 78),(R Z7847 u108 108),(R u79 Z745 79)⟩,⟨Z1645,(R Z6015 u68 68),Z1645,Z1645⟩,⟨(R u113 Z2624 113),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3557,(R Z7255 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R (R Z7508 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1046,Z5307,Z1046,Z1046⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6292,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2897 104),(R (R Z6950 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4365 u62 62) u126 126),Z7599,(R (R Z297 u78 78) u102 102)⟩,⟨Z1289,(R Z5526 u90 90),Z1289,Z1289⟩,⟨(R Z2236 u108 108),Z6556,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3108,(R (R Z7054 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4855,Z7740,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,Z5843,Z1478,Z1478⟩,⟨(R Z2503 u108 108),(R Z6722 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3352,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z767 15),(R Z5178 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1752 100),Z6080,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u100 Z2681 100),(R Z6815 u68 68),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3618,(R (R Z7284 u82 82) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3978 u78 78),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u1 Z90 1)⟩,⟨Z1076,Z5348,Z1076,Z1076⟩,⟨Z2130,(R (R Z6360 u24 24) u88 88),Z2130,Z2130⟩,⟨(R u113 Z2953 113),Z6974,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4644,(R Z7624 u108 108),(R u79 Z344 79)⟩,⟨Z1306,(R Z5572 u90 90),Z1306,Z1306⟩,⟨Z2317,Z6589,Z2317,Z2317⟩,⟨(R u127 Z3165 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4902 u62 62) u126 126),Z7766,(R u15 Z619 15)⟩,⟨Z1501,(R (R Z5870 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u113 Z2533 113),(R Z6747 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3454,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z879,Z5202,Z879,Z879⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6139,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2707 49),(R Z6847 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3670,(R (R Z7316 u24 24) u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z4146 u78 78),(R (R Z7545 u24 24) u88 88),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5402 u62 62) u126 126),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2147,(R (R Z6390 u24 24) u88 88),Z2147,Z2147⟩,⟨(R Z3012 u126 126),Z6999,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4751 u78 78),Z7651,(R u1 Z415 1)⟩,⟨Z1389,Z5650,Z1389,Z1389⟩,⟨Z2348,Z6624,Z2348,Z2348⟩,⟨(R u127 Z3255 127),(R Z7123 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,(R (R (R Z5087 u62 62) u78 78) u126 126),(R Z7808 u108 108),Z691⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),(R Z5986 u68 68),(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨(R u49 Z2550 49),(R Z6768 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3501,(R (R Z7233 u82 82) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z952,(R Z5229 u90 90),Z952,Z952⟩,⟨Z1923,(R Z6190 u82 82),Z1923,Z1923⟩,⟨(R Z2775 u62 62),(R Z6880 u68 68),(R Z2775 u62 62),(R Z2775 u62 62)⟩,⟨Z3726,Z7396,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R (R Z7495 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z986,(R (R Z5291 u62 62) u126 126),Z986,Z986⟩,⟨(R u104 Z2007 104),Z6244,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2850 127),(R Z6916 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4251 u62 62) u126 126),Z7577,(R u38 Z256 38)⟩,⟨Z1256,(R (R Z5487 u62 62) u126 126),Z1256,Z1256⟩,⟨(R Z2183 u108 108),Z6479,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3071,Z7032,Z3071,Z3071⟩⟩,⟨⟨(R Z483 u12 12),Z4792,Z7722,(R Z483 u12 12)⟩,⟨Z1429,(R (R Z5749 u62 62) u126 126),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6700,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3300 127),Z7168,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5146 u78 78),Z7851,(R u79 Z749 79)⟩,⟨(R Z1656 u88 88),(R Z6019 u68 68),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2635 113),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3578,(R Z7262 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R (R Z7512 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z1053,(R (R Z5311 u62 62) u126 126),Z1053,Z1053⟩,⟨Z2104,Z6298,Z2104,Z2104⟩,⟨Z2912,(R (R Z6955 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),(R Z4394 u90 90),Z7603,(R u15 Z302 15)⟩,⟨Z1293,(R Z5535 u90 90),Z1293,Z1293⟩,⟨Z2241,Z6564,Z2241,Z2241⟩,⟨(R Z3118 u108 108),Z7067,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4882 u62 62) u126 126),Z7746,(R u79 Z555 79)⟩,⟨Z1482,Z5853,Z1482,Z1482⟩,⟨(R u49 Z2516 49),(R Z6727 u68 68),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3393,(R (R Z7197 u82 82) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5183 u78 78),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1765,Z6095,Z1765,Z1765⟩,⟨(R u100 Z2685 100),(R Z6829 u68 68),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3633,(R Z7288 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R (R Z7530 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1084,Z5361,Z1084,Z1084⟩,⟨Z2135,(R (R Z6366 u24 24) u88 88),Z2135,Z2135⟩,⟨Z2961,Z6982,Z2961,Z2961⟩⟩,⟨⟨Z354,Z4668,Z7629,Z354⟩,⟨Z1341,(R Z5577 u90 90),Z1341,Z1341⟩,⟨Z2328,Z6596,Z2328,Z2328⟩,⟨(R u63 Z3234 63),Z7095,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5059 u78 78) u90 90),Z7774,(R u15 Z630 15)⟩,⟨Z1506,(R Z5956 u68 68),Z1506,Z1506⟩,⟨(R u113 Z2537 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R Z7215 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z888,(R (R Z5207 u62 62) u126 126),Z888,Z888⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),Z6155,(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨(R u113 Z2732 113),(R (R Z6858 u68 68) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3683,Z7329,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4184 u78 78),(R (R Z7555 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5408,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2151,(R (R Z6395 u24 24) u88 88),Z2151,Z2151⟩,⟨(R (R Z3016 u90 90) u126 126),Z7006,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4765 u78 78),(R Z7681 u108 108),(R u65 Z434 65)⟩,⟨Z1394,Z5661,Z1394,Z1394⟩,⟨Z2355,Z6658,Z2355,Z2355⟩,⟨(R u127 Z3259 127),Z7129,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,(R (R Z5104 u78 78) u90 90),Z7815,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5994 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6776 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3515,(R Z7240 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z962,(R (R (R Z5234 u62 62) u90 90) u126 126),Z962,Z962⟩,⟨(R u38 Z1932 38),(R Z6199 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2801 u126 126),(R Z6884 u82 82),(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3739,(R (R Z7402 u24 24) u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R (R Z7499 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5295,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2029,Z6263,Z2029,Z2029⟩,⟨(R (R Z2882 u24 24) u40 40),Z6929,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z263 38),Z4297,Z7584,(R u38 Z263 38)⟩,⟨Z1274,Z5503,Z1274,Z1274⟩,⟨(R Z2188 u108 108),Z6535,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3087,(R Z7040 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z500 76),Z4810,Z7727,(R u76 Z500 76)⟩,⟨(R u76 Z1439 76),Z5823,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,(R Z6713 u68 68),Z2454,Z2454⟩,⟨Z3319,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z753 79),(R Z5168 u78 78),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6028 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2665,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2665,Z2665⟩,⟨Z3591,(R Z7268 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R (R (R Z7517 u24 24) u88 88) u108 108),(R u1 Z44 1)⟩,⟨Z1063,(R Z5328 u90 90),Z1063,Z1063⟩,⟨Z2109,(R Z6332 u108 108),Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z6959,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4420 u62 62) u90 90) u126 126),Z7608,(R u15 Z320 15)⟩,⟨Z1297,(R Z5539 u90 90),Z1297,Z1297⟩,⟨Z2254,Z6578,Z2254,Z2254⟩,⟨(R Z3122 u108 108),(R (R Z7082 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4888 u62 62) u126 126),Z7758,(R u76 Z603 76)⟩,⟨Z1492,Z5860,Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3403,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3403,Z3403⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5191 u62 62) u78 78) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1789 u36 36),Z6108,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2690 100),(R Z6837 u68 68),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3642,(R Z7292 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R (R Z7535 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1094,Z5370,Z1094,Z1094⟩,⟨Z2139,(R (R Z6371 u24 24) u88 88),Z2139,Z2139⟩,⟨(R Z2986 u62 62),Z6990,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4708 u62 62) u126 126),Z7640,(R (R Z378 u24 24) u40 40)⟩,⟨Z1369,(R (R (R Z5585 u62 62) u90 90) u126 126),Z1369,Z1369⟩,⟨Z2338,Z6608,Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z7099,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5067 u78 78),(R Z7790 u108 108),(R u79 Z658 79)⟩,⟨Z1514,(R Z5968 u68 68),Z1514,Z1514⟩,⟨(R u49 Z2542 49),(R (R Z6756 u68 68) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,(R Z7219 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z924,Z5215,Z924,Z924⟩,⟨(R u38 Z1875 38),(R Z6172 u82 82),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2743 113),(R Z6862 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,Z7351,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4190,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u65 Z225 65)⟩,⟨Z1167,(R (R Z5416 u62 62) u126 126),Z1167,Z1167⟩,⟨Z2155,Z6411,Z2155,Z2155⟩,⟨(R u63 Z3031 63),(R Z7011 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4770 u90 90),Z7691,(R u65 Z446 65)⟩,⟨Z1399,(R (R Z5704 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u38 Z2363 38),Z6663,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3264,Z7135,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5111 u78 78) u90 90),(R Z7836 u108 108),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6000 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2593 u82 82),(R Z6780 u68 68),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3524,(R Z7246 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z966,Z5251,Z966,Z966⟩,⟨(R u38 Z1942 38),(R Z6211 u82 82),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R (R Z6903 u24 24) u82 82) u88 88),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3759,(R (R Z7408 u24 24) u88 88),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32813 ok32813)
