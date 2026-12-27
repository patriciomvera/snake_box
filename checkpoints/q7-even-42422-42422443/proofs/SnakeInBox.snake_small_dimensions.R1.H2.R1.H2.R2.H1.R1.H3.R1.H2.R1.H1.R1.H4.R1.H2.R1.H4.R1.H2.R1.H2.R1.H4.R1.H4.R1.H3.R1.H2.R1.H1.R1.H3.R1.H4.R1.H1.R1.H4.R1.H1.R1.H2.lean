import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s26138 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954852740864573456) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 864786797241417768) (lf 15100813457) (lf 15100813457)) (node (lf 62127843434569) (lf 105014769303588) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104664576213) (lf 882786895388868628) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 756683911430455428) (lf 927848738104918074) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 963875885856505914) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 105015306289202) (lf 1761367) (lf 1761367)) (node (lf 16980353213) (lf 909818389160394790) (lf 16980353213) (lf 16980353213))) (node (node (lf 720655664502898824) (lf 7895909104260166680592) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 8265096221399022469198) (lf 1531963) (lf 1531963)) (node (lf 139103053717661) (lf 122609103142986) (lf 139103053717661) (lf 139103053717661)) (node (lf 3375389) (lf 111056043720760) (lf 3375389) (lf 3375389))) (node (node (lf 12550627467) (lf 105565330522136) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 945860934235734024) (lf 1630279) (lf 1630279)) (node (lf 16108011688) (lf 74772159791112) (lf 16108011688) (lf 16108011688)) (lf 3457359))) (node (node (node (lf 1597579) (lf 13087801368) (lf 1597579) (lf 1597579)) (node (lf 30239724199943) (lf 1008898681950765096) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438020456222141603906) (lf 14965932068) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 9002893894868871446548) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 119859855229018) (lf 11476787339) (lf 11476787339)) (node (lf 1369155862660497448) (lf 136352327729224) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16644751572) (lf 122608834625592) (lf 16644751572) (lf 16644751572)) (node (lf 2023615) (lf 990885382684344362) (lf 2023615) (lf 2023615))) (node (node (lf 14161240211) (lf 864793392700669968) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 8855446078252865290324) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 134148203995216) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 909834882237677636) (lf 3326245) (lf 3326245))) (node (node (lf 86322065875085) (lf 131948912115736) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120437257) (lf 105012756152332) (lf 44535120437257) (lf 44535120437257)) (node (lf 2072811) (lf 945830694042075144) (lf 2072811) (lf 2072811)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 981891931620196380) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 105564793798702) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929188018558074372242) (lf 909832139229970470) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615675) (lf 93461709930532) (lf 8389615675) (lf 8389615675))) (node (node (lf 702640716170477700) (lf 1008919579315667022) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133602945163411) (lf 1008926176184107098) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191345281055680184474) (lf 1098981670956818492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018081) (lf 103359462211632) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295474325) (lf 1116971880478736400) (lf 14295474325) (lf 14295474325)) (node (lf 1548445) (lf 12818571312) (lf 1548445) (lf 1548445)) (node (lf 942187) (lf 7305577260705321746440) (lf 942187) (lf 942187)) (node (lf 3326259) (lf 990907372917112912) (lf 3326259) (lf 3326259))) (node (node (lf 8117414155484147122316) (lf 864786796436111388) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6241738821) (lf 1004423672578670604) (lf 6241738821) (lf 6241738821)) (node (lf 16040714415) (lf 747674507178983436) (lf 16040714415) (lf 16040714415)) (lf 3277173))) (node (node (node (lf 11208351879) (lf 837765199141748782) (lf 11208351879) (lf 11208351879)) (node (lf 10994520702000933650442) (lf 1008911881861857334) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916741) (lf 1098971775352168490) (lf 14295916741) (lf 14295916741)) (node (lf 114852675792889672658288700) (lf 990895278289027108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13892706439) (lf 1080987068958376032) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 1080980466318344264) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389402717) (lf 1098986074036666436) (lf 8389402717) (lf 8389402717)) (node (lf 3293449) (lf 945853783786061874) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 9150566924451595370512) (lf 31337759285257) (lf 31337759285257)) (node (lf 1597507) (lf 765686709819359240) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 747672308692598792) (lf 7449927751) (lf 7449927751)) (lf 3195205)) (node (node (lf 1826971) (lf 981870486714122268) (lf 1826971) (lf 1826971)) (node (lf 100949364644900102929465358) (lf 1004410478975811604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 846753701128798220) (lf 16846332147) (lf 16846332147)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895936393117712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 837761894499958824) (lf 319523) (lf 319523)) (node (lf 6510223433) (lf 122607492284452) (lf 6510223433) (lf 6510223433)) (node (lf 16712114389) (lf 882786895388934164) (lf 16712114389) (lf 16712114389))) (node (node (lf 92368641532038) (lf 1135014320964337722) (lf 92368641532038) (lf 92368641532038)) (node (lf 91277957943850287122169870) (lf 963872580610621498) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16577650899) (lf 1004413779524010034) (lf 16577650899) (lf 16577650899)) (node (lf 1007711) (lf 882796790993584166) (lf 1007711) (lf 1007711))) (node (node (lf 87970662154376) (lf 864783497095872528) (lf 87970662154376) (lf 87970662154376)) (node (lf 94905178124558541550600218) (lf 8855401038958056620110) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 990902975072010314) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490077) (lf 134148203872312) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 113262583201816) (lf 15944730714125) (lf 15944730714125)) (node (lf 98530627489893313900199942) (lf 1098983321566609416) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 74772159856648) (lf 7181262891) (lf 7181262891)) (lf 3342675))) (node (node (node (lf 1089541) (lf 117658683621400) (lf 1089541) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 8855364989270316662824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020456222074355730) (lf 120959097602084) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1693423836756623476) (lf 945837291111841812) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13624500363) (lf 131954483134576) (lf 13624500363) (lf 13624500363)) (node (lf 32439284424723) (lf 981897981350068302) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133398278219) (lf 115461539381304) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 1098971775352045610) (lf 2105473) (lf 2105473))) (node (node (lf 15944596496389) (lf 105562780532752) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953559227) (lf 9298167937122211463254) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471084095471648) (lf 1098993770618060882) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162411) (lf 990899676335702084) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 1008919572671741976) (lf 88521223348365) (lf 88521223348365)) (node (lf 6107553867) (lf 891817738975625228) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 9003001974662858768392) (lf 7584211023) (lf 7584211023)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 1116999920441557020) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 1080969475363045422) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995625029) (lf 990896932522786854) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599003) (lf 3758489636) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 1008922875703066708) (lf 3154255887) (lf 3154255887)) (node (lf 16443220147) (lf 1117015865776078944) (lf 16443220147) (lf 16443220147)) (node (lf 1810525) (lf 909834889686761540) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 945863679390810160) (lf 17248821441) (lf 17248821441))) (node (node (lf 1677910035) (lf 8265069165716397735952) (lf 1677910035) (lf 1677910035)) (node (lf 1564735) (lf 107764958093380) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 9002677715489687502856) (lf 1892547) (lf 1892547)) (lf 3522871)) (node (node (lf 778273) (lf 8043600157037493141532) (lf 778273) (lf 778273)) (node (lf 5436383245) (lf 122605478903828) (lf 5436383245) (lf 5436383245)) (node (lf 13577380161132323012656) (lf 909804095509233676) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3375481))) (node (node (node (lf 13356032135) (lf 1080959579020197934) (lf 13356032135) (lf 13356032135)) (node (lf 12550791339) (lf 981884780365283382) (lf 12550791339) (lf 12550791339)) (node (lf 121510330785941) (lf 107764957872176) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067245789) (lf 990899676335603748) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 26939175854089) (lf 1135039060579942512) (lf 26939175854089) (lf 26939175854089)) (node (lf 135801968418983) (lf 1135024762163740744) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820701) (lf 108864469598278) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 882808885621522488) (lf 3375377) (lf 3375377))) (node (node (lf 10330428900450345598984) (lf 105563585478680) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 680003) (lf 860285394489851912) (lf 680003) (lf 680003)) (node (lf 1892551) (lf 747672310303211528) (lf 1892551) (lf 1892551)) (lf 3162439)) (node (node (lf 8191210140627507527822) (lf 7822347314543632957468) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717199) (lf 909808494965243924) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 891789697402585100) (lf 16577880243) (lf 16577880243)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 1080971122617221136) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 963875884648546344) (lf 1400995) (lf 1400995)) (node (lf 6510223377) (lf 107758515421220) (lf 6510223377) (lf 6510223377)) (node (lf 8121147447) (lf 945837291111645204) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033271307) (lf 113262583898190) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260774) (lf 8265069188806141919290) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650839) (lf 990896933328093234) (lf 16577650839) (lf 16577650839)) (node (lf 2105591) (lf 8117414160427787976742) (lf 2105591) (lf 2105591))) (node (node (lf 5570453523) (lf 9150341744470226436112) (lf 5570453523) (lf 5570453523)) (node (lf 138001260109995) (lf 9298140911126400680014) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 1099000918181838922) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 7453367414664683094076) (lf 3473695) (lf 3473695))) (node (node (lf 51131384569877) (lf 131954281152536) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035945575865442498) (lf 666609717040283660) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925291) (lf 9002857859474782650376) (lf 1925291) (lf 1925291)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 138551552344088) (lf 4630585349) (lf 4630585349)) (node (lf 100616656707719) (lf 8265123222106065813544) (lf 100616656707719) (lf 100616656707719)) (node (lf 133605361361107) (lf 134155384815652) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130805) (lf 9002956945263654748180) (lf 16712130805) (lf 16712130805))) (node (node (lf 1140957189) (lf 138551351017539) (lf 1140957189) (lf 1140957189)) (node (lf 11289920813158002606098) (lf 981901279884951636) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439179) (lf 134148203995192) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034801) (lf 107756703383600) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182981044251920580612) (lf 1008911879311720464) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091067) (lf 9298167939321234718810) (lf 16980091067) (lf 16980091067)) (node (lf 17248821409) (lf 630578717843881992) (lf 17248821409) (lf 17248821409)) (node (lf 3211569) (lf 9003002007648207601732) (lf 3211569) (lf 3211569))) (node (node (lf 103914386137229) (lf 1008926169741606936) (lf 103914386137229) (lf 103914386137229)) (node (lf 129206509461643) (lf 1004413776973873164) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 76969035464716) (lf 16175194347) (lf 16175194347)) (lf 3309923))) (node (node (node (lf 4764803079) (lf 105564391890984) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061861) (lf 1116988373153153070) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734814781461) (lf 860290894329774122) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250203) (lf 134148203610148) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 1008923977362178134) (lf 5301985295) (lf 5301985295)) (node (lf 16376103090) (lf 954876376337989704) (lf 16376103090) (lf 16376103090)) (node (lf 53332555816989) (lf 107758515519556) (lf 53332555816989) (lf 53332555816989)) (node (lf 3260675) (lf 111056043720752) (lf 3260675) (lf 3260675))) (node (node (lf 5838921751) (lf 8855391997673941401616) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 860268901815189512) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 74770549080072) (lf 1925283) (lf 1925283)) (lf 3440955)) (node (node (lf 1319067) (lf 963875883843239964) (lf 1319067) (lf 1319067)) (node (lf 12249052440094292082700) (lf 105013292957716) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1990771) (lf 846753699786588172) (lf 1990771) (lf 1990771)) (lf 3473785))) (node (node (node (lf 40133852274697) (lf 105565331415094) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772115115) (lf 8265069186607118663734) (lf 15772115115) (lf 15772115115)) (node (lf 14832803989) (lf 111063492804656) (lf 14832803989) (lf 14832803989)) (node (lf 17249050869) (lf 115454224498724) (lf 17249050869) (lf 17249050869))) (node (node (lf 44533509398537) (lf 79169669234704) (lf 44533509398537) (lf 44533509398537)) (node (lf 1107989974220062870) (lf 1080987063388209224) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 139103322218715) (lf 1004418178912763974) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178773) (lf 909834881834975288) (lf 3178773) (lf 3178773))) (node (node (lf 6107127827) (lf 105564390883352) (lf 6107127827) (lf 6107127827)) (node (lf 1728707) (lf 860290892048072712) (lf 1728707) (lf 1728707)) (node (lf 16577781959) (lf 765686708812726280) (lf 16577781959) (lf 16577781959)) (lf 3457353)) (node (node (lf 6509830173) (lf 8855364982673246896156) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998050958) (lf 122605479264276) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 990868890010124300) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878287698908119056)))) (node (node (node (node (lf 1335431) (lf 95668450738200) (lf 1335431) (lf 1335431)) (node (lf 10773348921001831055364) (lf 1116998271979421736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62127843385361) (lf 111063492804644) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130775) (lf 9002857866071852417044) (lf 16712130775) (lf 16712130775))) (node (node (lf 9597722763) (lf 116561320345684) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688745) (lf 117660629778504) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950551) (lf 107758515421240) (lf 16711950551) (lf 16711950551)) (node (lf 2056439) (lf 1098969576328790054) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 864791193677381648) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 8265105231896812109908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 120959097602128) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 8117477222917199183932) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280084) (lf 116553870278680) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 860278797688422412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 891787498379329544) (lf 16846250155) (lf 16846250155)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 878301993364799516) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 864791195690647598) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953375891) (lf 105014500982822) (lf 120410953375891) (lf 120410953375891)) (node (lf 2040053) (lf 846767993437601828) (lf 2040053) (lf 2040053))) (node (node (lf 10537246859) (lf 123156241842248) (lf 10537246859) (lf 10537246859)) (node (lf 16308953267) (lf 1135023667215827028) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139035) (lf 103360469008444) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050865) (lf 115454224302128) (lf 17249050865) (lf 17249050865))) (node (node (lf 117108525670547) (lf 927820693310603280) (lf 117108525670547) (lf 117108525670547)) (node (lf 16980123837) (lf 105012756471820) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 8117197971152999383048) (lf 942181) (lf 942181)) (node (lf 3195187) (lf 990900775847329862) (lf 3195187) (lf 3195187))) (node (node (lf 6936696433977169445004) (lf 756690504137375772) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053962173196812426) (lf 945860934504169484) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 909804095509135372) (lf 16040943823) (lf 16040943823)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 1008913530189774888) (lf 9597689991) (lf 9597689991)) (node (lf 11342766217) (lf 837769591081353270) (lf 11342766217) (lf 11342766217)) (node (lf 64327672045589) (lf 945860936517435434) (lf 64327672045589) (lf 64327672045589)) (node (lf 2072701) (lf 5369167908) (lf 2072701) (lf 2072701))) (node (node (lf 13892722831) (lf 1008926176385433690) (lf 13892722831) (lf 13892722831)) (node (lf 16376103060) (lf 1117005965339246664) (lf 16376103060) (lf 16376103060)) (node (lf 6241869853) (lf 1004418178778546244) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 134148203872304) (lf 3350935) (lf 3350935))) (node (node (lf 14429642887) (lf 8265105194513416765456) (lf 14429642887) (lf 14429642887)) (node (lf 106115624304800) (lf 122604673597448) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564549) (lf 74772159692808) (lf 7852564549) (lf 7852564549)) (lf 3326269)) (node (node (lf 1826977) (lf 1116998271174115356) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 860290892853379092) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 76971183112204) (lf 7986896947) (lf 7986896947)) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 1008913531129298998) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1548459) (lf 9298167919530025418806) (lf 1548459) (lf 1548459)) (node (lf 134705007206597) (lf 120959097602096) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249050813) (lf 8117333095634495160358) (lf 17249050813) (lf 17249050813))) (node (node (lf 82209907429036952849072136) (lf 1008885487810838544) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 66524279136281) (lf 1135039055815114824) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 1098987168514957382) (lf 139103053766813) (lf 139103053766813)) (node (lf 3408153) (lf 1098986069003108408) (lf 3408153) (lf 3408153))) (node (node (lf 12550643867) (lf 1080956277062172696) (lf 12550643867) (lf 12550643867)) (node (lf 14228693186) (lf 891817738707189768) (lf 14228693186) (lf 14228693186)) (node (lf 16175128745) (lf 846751500763267080) (lf 16175128745) (lf 16175128745)) (lf 3457357)) (node (node (lf 10805813393) (lf 8855401011470265925660) (lf 10805813393) (lf 10805813393)) (node (lf 6510223439) (lf 1004423673115541524) (lf 6510223439) (lf 6510223439)) (node (lf 13724918087124272316500) (lf 1098959680723779604) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 105564056190992))))) (node (node (node (node (node (lf 155653) (lf 954870333050617872) (lf 155653) (lf 155653)) (node (lf 15101075617) (lf 783718698971414568) (lf 15101075617) (lf 15101075617)) (node (lf 62128917192783) (lf 12818186276) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549875) (lf 81369229557780) (lf 16980549875) (lf 16980549875))) (node (node (lf 79174032212100) (lf 981891933633462330) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941189349415) (lf 1008911882130292794) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248672278) (lf 860290894866645042) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445872513900345000124) (lf 91264834207782) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 79724123619464) (lf 8264843985735028801552) (lf 79724123619464) (lf 79724123619464)) (node (lf 33539064487979) (lf 8855392031758801862734) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520916) (lf 945866978798223434) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3391773) (lf 990902974870536248) (lf 3391773) (lf 3391773))) (node (node (lf 14698111115) (lf 105565598990360) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 1004418174752014344) (lf 47834058006599) (lf 47834058006599)) (node (lf 16644882600) (lf 990866690986606600) (lf 16644882600) (lf 16644882600)) (lf 3162451))) (node (node (node (lf 1335443) (lf 10939334680) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 1080956277062434856) (lf 56628540203047) (lf 56628540203047)) (node (lf 102157552558725185994768402) (lf 115461539381284) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 9002902902068126203924) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 123158188548192) (lf 13624270987) (lf 13624270987)) (node (lf 11216124826914795094032) (lf 138551351017544) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16644833494) (lf 111063492804664) (lf 16644833494) (lf 16644833494)) (node (lf 1958111) (lf 882798990822244394) (lf 1958111) (lf 1958111))) (node (node (lf 14161436819) (lf 837748700360425488) (lf 14161436819) (lf 14161436819)) (node (lf 173726931304476) (lf 8265123247394833252438) (lf 173726931304476) (lf 173726931304476)) (node (lf 12987084341976450695248) (lf 134155384815696) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3162407) (lf 7748542345840383574084) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230805) (lf 138546787188760) (lf 121506572230805) (lf 121506572230805)) (node (lf 1477224663142154248) (lf 860290892316508172) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2072817) (lf 990866690986868744) (lf 2072817) (lf 2072817)) (lf 3440993))) (node (node (node (lf 13221568645) (lf 1008895937198424092) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 927847088032170030) (lf 1384489) (lf 1384489)) (node (lf 8929206032956583854226) (lf 105014501179430) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255135803) (lf 846770192460890148) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 1080977173353726030) (lf 1171471) (lf 1171471)) (node (lf 133603213598867) (lf 1080983770222166106) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029675162) (lf 891820491177246788) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018049) (lf 891820483057057840) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295408773) (lf 1134986279256653840) (lf 14295408773) (lf 14295408773)) (node (lf 2072765) (lf 105015306608690) (lf 2072765) (lf 2072765)) (node (lf 106994141370981130044981282) (lf 7453151213295266594824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 1098999263142838352) (lf 3359031) (lf 3359031))) (node (node (lf 8117414157133615890572) (lf 783712101901647900) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033730061) (lf 1098983321835044876) (lf 5033730061) (lf 5033730061)) (node (lf 8855513644349823500462) (lf 747674507715854348) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309941))) (node (node (node (lf 13355835527) (lf 105564794544174) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380318601250) (lf 1080969475899916342) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16443416787) (lf 105015306240048) (lf 16443416787) (lf 16443416787)) (node (lf 14020102025499227422780) (lf 891820483057057828) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 13892968591) (lf 1135030262339436640) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 981902372551442504) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 1098986069003329604) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 882803388868755506) (lf 3326217) (lf 3326217))) (node (node (lf 84626873552489231146975240) (lf 8855446040869469945872) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 565315) (lf 105012487651336) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 6936723444023752441864) (lf 6912794663) (lf 6912794663)) (lf 3260741)) (node (node (lf 1237135) (lf 1008892084880998428) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929432590) (lf 891817739512496148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 7453367388276404027404) (lf 16443662547) (lf 16443662547)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 1008885487811190800) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 105564391145512) (lf 352291) (lf 352291)) (node (lf 7583965257) (lf 12818251812) (lf 7583965257) (lf 7583965257)) (node (lf 16980549845) (lf 891794094777892884) (lf 16980549845) (lf 16980549845))) (node (node (lf 92368641532036) (lf 12886237256) (lf 92368641532036) (lf 92368641532036)) (node (lf 96218744414351) (lf 1008908577555415098) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134423) (lf 105015306485810) (lf 14430134423) (lf 14430134423)) (node (lf 974943) (lf 91264834273318) (lf 974943) (lf 974943))) (node (node (lf 1204243) (lf 756683907067609104) (lf 1204243) (lf 1204243)) (node (lf 103916399648939) (lf 9150548944137946316878) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 1004423676739420234) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3522845) (lf 990907372917112888) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 116561118134296) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 1098953083654496264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958123) (lf 990866690986672136) (lf 1958123) (lf 1958123)) (lf 3490133))) (node (node (node (lf 872488965) (lf 117660831105048) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 8043735271623384268840) (lf 100617059377319) (lf 100617059377319)) (node (lf 120410953392339) (lf 120952655151140) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259515448) (lf 990873288056635412) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1155085) (lf 136352328081528) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 1008919579114340430) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357961290) (lf 122609640030264) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8658067577) (lf 97860293378096) (lf 8658067577) (lf 8658067577))) (node (node (lf 46731190542357) (lf 927847086018904080) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559227) (lf 9298239994716249522262) (lf 12953559227) (lf 12953559227)) (node (lf 12987084341976450596896) (lf 1098993765584724050) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3195179) (lf 1098986069003206724) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682645) (lf 1008922871206674456) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233317385788735498) (lf 891789698409218060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 666609714423037964) (lf 7584210991) (lf 7584210991)) (lf 3539297))) (node (node (node (lf 882786900221427845) (lf 1135014318951071772) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 31339370061863) (lf 1135012670891589678) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327672045651) (lf 990883183862710310) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980598971) (lf 107756703318052) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 1008922877850550356) (lf 5301739535) (lf 5301739535)) (node (lf 16443138197) (lf 1135030264285593696) (lf 16443138197) (lf 16443138197)) (node (lf 53332555817045) (lf 909834883244310596) (lf 53332555817045) (lf 53332555817045)) (node (lf 3162371) (lf 990899676335603760) (lf 3162371) (lf 3162371))) (node (node (lf 1677910023) (lf 7896161305839299887120) (lf 1677910023) (lf 1677910023)) (node (lf 516155) (lf 115461539487826) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 747672307484622856) (lf 1892515) (lf 1892515)) (lf 3211577)) (node (node (lf 778267) (lf 105563585839132) (lf 778267) (lf 778267)) (node (lf 6241787917) (lf 860278798225293332) (lf 6241787917) (lf 6241787917)) (node (lf 13577380161132323012656) (lf 76971183046668) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3408249))) (node (node (node (lf 1122313) (lf 1116988376039227438) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 1008906378532159542) (lf 11745452171) (lf 11745452171)) (node (lf 134704470319253) (lf 107758515421232) (lf 134704470319253) (lf 134704470319253)) (node (lf 139105067245757) (lf 108857020432420) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 26939175837705) (lf 702640708586242064) (lf 26939175837705) (lf 26939175837705)) (node (lf 855784546461073558) (lf 1008926169741606984) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718556701) (lf 108858027147334) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408145) (lf 909830483788398648) (lf 3408145) (lf 3408145))) (node (node (lf 1269787) (lf 85766739034136) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 801715506838388744) (lf 1614019) (lf 1614019)) (node (lf 1892519) (lf 9002758780282980319240) (lf 1892519) (lf 1892519)) (lf 3211591)) (node (node (lf 1318945) (lf 7896134290838605381660) (lf 1318945) (lf 1318945)) (node (lf 131405532684431) (lf 1004413777510744084) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 909804095912099852) (lf 16846315731) (lf 16846315731)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 1116999919636250640) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 981890283158061096) (lf 1466531) (lf 1466531)) (node (lf 7583965201) (lf 122608700391460) (lf 7583965201) (lf 7583965201)) (node (lf 7986667575) (lf 990873288056438804) (lf 7986667575) (lf 7986667575))) (node (node (lf 2885804043) (lf 113262785462350) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260750) (lf 8265096210403906191418) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 1098976173398679602) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105583) (lf 882796791798988838) (lf 2105583) (lf 2105583))) (node (node (lf 10134659219) (lf 9297915697060171284496) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109979) (lf 8855446074954330406990) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 115461539381328) (lf 778331) (lf 778331)) (node (lf 3490079) (lf 882808886426894396) (lf 3490079) (lf 3490079))) (node (node (lf 51131384569869) (lf 136352327729176) (lf 51131384569869) (lf 51131384569869)) (node (lf 963883583311200390) (lf 105012755988492) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943819) (lf 882780299124572168) (lf 16040943819) (lf 16040943819)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 756694358065217564) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 9298140890235679752232) (lf 127005875314855) (lf 127005875314855)) (node (lf 120410819158163) (lf 860280998456541222) (lf 120410819158163) (lf 120410819158163)) (node (lf 2040055) (lf 9003001981259928535060) (lf 2040055) (lf 2040055))) (node (node (lf 1946296333) (lf 138551552901244) (lf 1946296333) (lf 1946296333)) (node (lf 11289920815357025861650) (lf 1008922877649223764) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139091) (lf 134155384815672) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658034785) (lf 108856349229104) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182981046450943836164) (lf 1080969473349779472) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139100906021021) (lf 9150666044325327929434) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564941984) (lf 630578718380752904) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244337) (lf 909835981749305414) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 1080983764853276696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173398212802) (lf 105012756348940) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 76969572335628) (lf 16175194343) (lf 16175194343)) (lf 3342691))) (node (node (node (lf 2617368583) (lf 107215269986344) (lf 2617368583) (lf 2617368583)) (node (lf 26940786647049) (lf 1135002771931070510) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327135158293) (lf 882810541734133802) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250171) (lf 107756703383588) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 1080981571400237142) (lf 9731956875) (lf 9731956875)) (node (lf 134153036513428) (lf 963883575726948424) (lf 134153036513428) (lf 134153036513428)) (node (lf 6241869909) (lf 122608700489796) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 990902974870536240) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 9150539902853831098384) (lf 12282159251) (lf 12282159251)) (node (lf 1564859) (lf 666607518017028104) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 882780298319003656) (lf 1990851) (lf 1990851)) (lf 3506491)) (node (node (lf 1319063) (lf 981890282352754716) (lf 1319063) (lf 1319063)) (node (lf 1495245659191197708) (lf 860285395295158292) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 8255348851) (lf 882782497342423052) (lf 8255348851) (lf 8255348851)) (lf 3506553))) (node (node (node (lf 40134926016521) (lf 107215270101046) (lf 40134926016521) (lf 40134926016521)) (node (lf 102816082649227) (lf 8265096208204882935862) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443416773) (lf 12818448432) (lf 16443416773) (lf 16443416773)) (node (lf 141304224719069) (lf 120952453726244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 82208726765350394861289480) (lf 954842291477086224) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 9076653868811560468630) (lf 1117015860944044104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709890977949) (lf 990900782491205702) (lf 123709890977949) (lf 123709890977949)) (node (lf 3277077) (lf 107757508788280) (lf 3277077) (lf 3277077))) (node (node (lf 6107389979) (lf 954855485616750616) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 882810539452432392) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 9002776794681489833992) (lf 16577781927) (lf 16577781927)) (lf 3162443)) (node (node (lf 2214797329) (lf 8043735265026314502172) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998018190) (lf 945860935041040404) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 1098955282677628940) (lf 2007157) (lf 2007157)) (lf 783715955024183312)))) (node (node (node (node (lf 1597575) (lf 107214597963800) (lf 1597575) (lf 1597575)) (node (lf 1315106069256880132) (lf 1135012670488936488) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62128917192721) (lf 122609103093796) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712130743) (lf 882786896194338836) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403029131) (lf 117660630409302) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 119859653066824) (lf 62125695688721) (lf 62125695688721)) (node (lf 16711950549) (lf 122608700391480) (lf 16711950549) (lf 16711950549)) (node (lf 2056431) (lf 8117369126630537445418) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 819734301850910736) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 8855401042256591503444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 120952655151184) (lf 1827035) (lf 1827035)) (node (lf 3227941) (lf 990895278289190972) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663781805736280076) (lf 117653516124184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453701) (lf 860280996711710732) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772246187) (lf 8117459179931387346952) (lf 15772246187) (lf 15772246187)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 105564056289308) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 819750794525327406) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092909203) (lf 860290894061338662) (lf 133605092909203) (lf 133605092909203)) (node (lf 2105593) (lf 882796790993436708) (lf 2105593) (lf 2105593))) (node (node (lf 9731940485) (lf 136350381572168) (lf 9731940485) (lf 9731940485)) (node (lf 12550824083) (lf 981902379396579414) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855819) (lf 945860937725395004) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050849) (lf 120952453529648) (lf 17249050849) (lf 17249050849))) (node (node (lf 14295408787) (lf 954842291477479440) (lf 14295408787) (lf 14295408787)) (node (lf 12953559197) (lf 105013293342740) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 9002641686692668473352) (lf 827459) (lf 827459)) (node (lf 3227955) (lf 1098987168514834502) (lf 3227955) (lf 3227955))) (node (node (lf 8117288054694580748428) (lf 8043537106642709839900) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5436432453) (lf 945832893937762316) (lf 5436432453) (lf 5436432453)) (node (lf 16040943791) (lf 76971182948364) (lf 16040943791) (lf 16040943791)) (lf 3506545))) (node (node (node (lf 10134560903) (lf 1080971124227833896) (lf 10134560903) (lf 10134560903)) (node (lf 11342758024) (lf 105565330669622) (lf 11342758024) (lf 11342758024)) (node (lf 64327135043605) (lf 990896932791222314) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329235005) (lf 115454224302116) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11745222795) (lf 1080983768276009050) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 963886874261880904) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 990899682979577924) (lf 68725718605853) (lf 68725718605853)) (node (lf 3211529) (lf 990907372917112880) (lf 3211529) (lf 3211529))) (node (node (lf 14429905047) (lf 9150548910053085855760) (lf 14429905047) (lf 14429905047)) (node (lf 140750441922748) (lf 860278797419986952) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 990866690986508296) (lf 7852564517) (lf 7852564517)) (lf 3350935)) (node (node (lf 1269911) (lf 1135012669683630108) (lf 1269911) (lf 1269911)) (node (lf 44535523139655) (lf 846758100181942292) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332403) (lf 945832893065134092) (lf 8255332403) (lf 8255332403)) (lf 3391869))) (node (node (node (lf 79791760605869319544422404) (lf 1135014320695902262) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400973) (lf 105565599105082) (lf 1400973) (lf 1400973)) (node (lf 121510330671253) (lf 120952655151152) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549853) (lf 801731996492890150) (lf 16980549853) (lf 16980549853))) (node (node (lf 79724190736521) (lf 864776900026007568) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279021593) (lf 1135043453861691464) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218709) (lf 1099000917913403462) (lf 139103322218709) (lf 139103322218709)) (node (lf 3424537) (lf 108857020432440) (lf 3424537) (lf 3424537))) (node (node (lf 14698127515) (lf 1134999473395925016) (lf 14698127515) (lf 14698127515)) (node (lf 13222035588) (lf 891787499385962504) (lf 13222035588) (lf 13222035588)) (node (lf 16711999657) (lf 882780298319101960) (lf 16711999657) (lf 16711999657)) (lf 3359055)) (node (node (lf 12953329821) (lf 8265123215508996046876) (lf 12953329821) (lf 12953329821)) (node (lf 7583965263) (lf 1098983322371915796) (lf 7583965263) (lf 7583965263)) (node (lf 13724936101522781798484) (lf 9002758786880050085908) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 107215269789712))))) (node (node (node (node (node (lf 155655) (lf 963877532305375248) (lf 155655) (lf 155655)) (node (lf 1008911880453062800) (lf 864791195287994408) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 53331750412305) (lf 105015306240036) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662549) (lf 990873288056373268) (lf 16443662549) (lf 16443662549))) (node (node (lf 756683911430455428) (lf 1008913531397734458) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189349391) (lf 1080969476168351802) (lf 26941189349391) (lf 26941189349391)) (node (lf 12618104422856248573974) (lf 882810542271004722) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056879) (lf 990883183661023270) (lf 1056879) (lf 1056879))) (node (node (lf 87970662170764) (lf 6420223621556246741008) (lf 87970662170764) (lf 87970662170764)) (node (lf 94905178124558541550665770) (lf 8043744299713359953998) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008927827197329564) (lf 1004418179181199434) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3440925) (lf 115454224498744) (lf 3440925) (lf 3440925))) (node (node (lf 14698373275) (lf 102259413696536) (lf 14698373275) (lf 14698373275)) (node (lf 43435608825863) (lf 990866690986729480) (lf 43435608825863) (lf 43435608825863)) (node (lf 16644964520) (lf 801715504221143048) (lf 16644964520) (lf 16644964520)) (lf 3195219))) (node (node (node (lf 1597587) (lf 113262784528408) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 1134999473396187176) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102158438002440724053245970) (lf 115455096930340) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 909808493958610964) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 123158390112352) (lf 11476885643) (lf 11476885643)) (node (lf 1369155862660448272) (lf 954876383585796174) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16644833492) (lf 12818448440) (lf 16644833492) (lf 16644833492)) (node (lf 1958079) (lf 8117477213021594533930) (lf 1958079) (lf 1958079))) (node (node (lf 7748434236364146507923) (lf 7822257235954015617040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 173731159187514) (lf 8855419057754612645974) (lf 173731159187514) (lf 173731159187514)) (node (lf 12986944728738600452128) (lf 990907379560972370) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211559) (lf 8117477227315245695044) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 963883575726948376) (lf 121506572230797) (lf 121506572230797)) (node (lf 1477224663142137864) (lf 882810539720867852) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16913400042) (lf 1098953083654373384) (lf 16913400042) (lf 16913400042)) (lf 3473761))) (node (node (node (lf 10000375941) (lf 1008913529384468508) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 954868685796442158) (lf 26940786663461) (lf 26940786663461)) (node (lf 8929206034056095482002) (lf 91265841102886) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 93463857414180) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973579) (lf 1117005970372755534) (lf 1140973579) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 1135026965750710362) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 891820484734795844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 909834881834975280) (lf 17248952545) (lf 17248952545))) (node (node (lf 954848892909928580) (lf 7822347307946563190800) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091037) (lf 12818571320) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 666607517010395144) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 9003002015344788996178) (lf 3424567) (lf 3424567))) (node (node (lf 270363) (lf 864791194482688028) (lf 270363) (lf 270363)) (node (lf 6241738765) (lf 1098955282677751820) (lf 6241738765) (lf 6241738765)) (node (lf 1974385) (lf 76969572433932) (lf 1974385) (lf 1974385)) (lf 3342709))) (node (node (node (lf 11208417415) (lf 107215270035502) (lf 11208417415) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 1116998272918945846) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916693) (lf 12818251824) (lf 14295916693) (lf 14295916693)) (node (lf 14020088513050675216444) (lf 909834881834975268) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1187857) (lf 1135030264486920288) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1008923970718318664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 1099000917779185732) (lf 68725987057693) (lf 68725987057693)) (node (lf 3244301) (lf 945853783786258482) (lf 3244301) (lf 3244301))) (node (node (lf 10330320810210796666888) (lf 9150593946049359642640) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 581699) (lf 74773166424072) (lf 581699) (lf 581699)) (node (lf 1958119) (lf 7231871349203642138632) (lf 1958119) (lf 1958119)) (lf 3293509)) (node (node (lf 1564823) (lf 1080949679992668188) (lf 1564823) (lf 1564823)) (node (lf 131405532717255) (lf 1004411578487455764) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 882782498147827724) (lf 16443662515) (lf 16443662515)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 1008913528579162128) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 927847087629516840) (lf 417827) (lf 417827)) (node (lf 5436416017) (lf 105015977410596) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982863572) (lf 909808493555810324) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1138699) (lf 12885491779) (lf 1138699) (lf 1138699)) (node (lf 131403384971431) (lf 1080966172667084858) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650887) (lf 97862910869554) (lf 16577650887) (lf 16577650887)) (node (lf 115457138689183988937637950) (lf 7305757421183091310630) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3422724115) (lf 8264898028930557345808) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 9298122896727891165262) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232471708) (lf 1098989372571549770) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3359007) (lf 1098993765584617528) (lf 3359007) (lf 3359007))) (node (node (lf 33537050976269) (lf 119859653066776) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023109831) (lf 1099000913752653832) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056427) (lf 1098953083654176776) (lf 2056427) (lf 2056427)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 123158389325848) (lf 1409359877) (lf 1409359877)) (node (lf 96218610196615) (lf 8265096200508301541416) (lf 96218610196615) (lf 96218610196615)) (node (lf 133605092925651) (lf 134153237332004) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259515448) (lf 1098959680724140052) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140957195) (lf 136352529645688) (lf 1140957195) (lf 1140957195)) (node (lf 11289668611578869858322) (lf 1080977173152399438) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104576584825608357357961242) (lf 120959097602104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067569) (lf 909824986230177840) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182728842672787832836) (lf 954868683783176208) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548475) (lf 8855446081551400173658) (lf 1548475) (lf 1548475)) (node (lf 17248821469) (lf 1098999268176199772) (lf 17248821469) (lf 17248821469)) (node (lf 3244331) (lf 8117513256112264724548) (lf 3244331) (lf 3244331))) (node (node (lf 121506840682637) (lf 1117009263874179096) (lf 121506840682637) (lf 121506840682637)) (node (lf 129207314800843) (lf 909832137485139980) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 666609716033650700) (lf 7449960527) (lf 7449960527)) (lf 3162467))) (node (node (node (lf 1105927) (lf 837761900606865448) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 1008901980485648430) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995624981) (lf 1098983323579875366) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315739) (lf 111055640854564) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154239499) (lf 1117009266760155220) (lf 3154239499) (lf 3154239499)) (node (lf 16443220117) (lf 1135039060378615920) (lf 16443220117) (lf 16443220117)) (node (lf 6510321755) (lf 1004413780731969604) (lf 6510321755) (lf 6510321755)) (node (lf 3187075) (lf 1098986069003108400) (lf 3187075) (lf 3187075))) (node (node (lf 3691192343) (lf 8043735258429244735504) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 134153237332063) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 765686706262540296) (lf 1990891) (lf 1990891)) (lf 3277113)) (node (node (lf 778263) (lf 927847086824210460) (lf 778263) (lf 778263)) (node (lf 6241689613) (lf 747678908379611156) (lf 6241689613) (lf 6241689613)) (node (lf 1974511) (lf 945832893065068556) (lf 1974511) (lf 1974511)) (lf 3424633))) (node (node (node (lf 40133852209159) (lf 1135002774548742190) (lf 40133852209159) (lf 40133852209159)) (node (lf 15772016811) (lf 1080963973643829302) (lf 15772016811) (lf 15772016811)) (node (lf 14832804037) (lf 108864469516336) (lf 14832804037) (lf 14832804037)) (node (lf 16980599005) (lf 111056043720740) (lf 16980599005) (lf 16980599005))) (node (node (lf 44531361882121) (lf 756683904919994384) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161190) (lf 1117012562409111624) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369885) (lf 945864786217418822) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 103359462211640) (lf 3457297) (lf 3457297))) (node (node (lf 3959660571) (lf 819747494782369816) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 105012487716872) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 765686706665242632) (lf 16040911047) (lf 16040911047)) (lf 3342663)) (node (node (lf 2214830105) (lf 8043708243428550230044) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998051014) (lf 105013293219860) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 8117477196528920117260) (lf 16846315699) (lf 16846315699)) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 1135014318145765392) (lf 1138823) (lf 1138823)) (node (lf 1315073083908046852) (lf 1008911880922333224) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 62128917192777) (lf 108864469516324) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130803) (lf 1098959680723943444) (lf 16712130803) (lf 16712130803))) (node (node (lf 5033287691) (lf 116561118781524) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664227982) (lf 113262583201864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101255893) (lf 105015977410616) (lf 15101255893) (lf 15101255893)) (node (lf 2105567) (lf 8117477210822571278374) (lf 2105567) (lf 2105567))) (node (node (lf 10403094675) (lf 864786795630805008) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 9150593980134220103758) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 115455096930384) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 8117450201319434911804) (lf 3522847) (lf 3522847))) (node (node (lf 85835946946058649289785356) (lf 138551351017496) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1035941177349128326) (lf 76972189581324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943787) (lf 9002893888271801679880) (lf 16040943787) (lf 16040943787)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 878294296783290396) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 9298167911833444024360) (lf 100617059360903) (lf 100617059360903)) (node (lf 133604958691475) (lf 105014500917286) (lf 133604958691475) (lf 133604958691475)) (node (lf 17249018101) (lf 91262686642212) (lf 17249018101) (lf 17249018101))) (node (node (lf 9887580933094851559428) (lf 116559171977288) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12550856883) (lf 1080980471687282772) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139083) (lf 882810542942093372) (lf 138003542139083) (lf 138003542139083)) (node (lf 8657969249) (lf 111055640920112) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182981046451145187332) (lf 1116998270368808976) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581245) (lf 9298240000213807661152) (lf 1581245) (lf 1581245)) (node (lf 843877) (lf 7231754255613330292744) (lf 843877) (lf 843877)) (node (lf 3326257) (lf 8117477228414757322822) (lf 3326257) (lf 3326257))) (node (node (lf 121508719730837) (lf 1135030259721961496) (lf 121508719730837) (lf 121508719730837)) (node (lf 981897982089117834) (lf 76972189941772) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 882782497342259212) (lf 16175194319) (lf 16175194319)) (lf 3285391))) (node (node (node (lf 4764852231) (lf 927848736896958504) (lf 4764852231) (lf 4764852231)) (node (lf 31338833158153) (lf 8265069182209072152622) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045637) (lf 882798991828877354) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846119099) (lf 108856349229092) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 1135024766928781398) (lf 9731956871) (lf 9731956871)) (node (lf 16376021140) (lf 1008919572671742024) (lf 16376021140) (lf 16376021140)) (node (lf 68725718605909) (lf 945863686705791044) (lf 68725718605909) (lf 68725718605909)) (node (lf 3293443) (lf 115454224498736) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 9298113855443775946768) (lf 14429642899) (lf 14429642899)) (node (lf 1564855) (lf 1004384089891045384) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 891787497707962376) (lf 1990819) (lf 1990819)) (lf 3522875)) (node (node (lf 1319055) (lf 1008911880117026844) (lf 1319055) (lf 1319055)) (node (lf 1495245658788495372) (lf 105013293023252) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7852679251) (lf 891789696731381772) (lf 7852679251) (lf 7852679251)) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 927848737836482614) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913991695749628042) (lf 8265123229802647207990) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14295802005) (lf 6375997488) (lf 14295802005) (lf 14295802005)) (node (lf 141304224719037) (lf 134148203872292) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 82209907356971112272592904) (lf 963849490866044944) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772715033) (lf 1135030259721961544) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766869) (lf 990900776048754758) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293461) (lf 945863679390810168) (lf 3293461) (lf 3293461))) (node (node (lf 10537361555) (lf 963862685005709336) (lf 10537361555) (lf 10537361555)) (node (lf 5704851525) (lf 882780300131205128) (lf 5704851525) (lf 5704851525)) (node (lf 15503777959) (lf 801715503818473480) (lf 15503777959) (lf 15503777959)) (lf 3375437)) (node (node (lf 6509830169) (lf 8265096193911231774748) (lf 6509830169) (lf 6509830169)) (node (lf 8781650092016033906830) (lf 945837291984273428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867093) (lf 81367618846740) (lf 68727597867093) (lf 68727597867093)) (lf 878301992559493136)))) (node (node (node (node (lf 1204363) (lf 107214866432024) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 927833887450136616) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 12818448420) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 7748515297854340235284) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 117660831973462) (lf 11476770955) (lf 11476770955)) (node (lf 62125695639569) (lf 123158187999304) (lf 62125695639569) (lf 62125695639569)) (node (lf 136354475983060) (lf 108864469516344) (lf 136354475983060) (lf 136354475983060)) (node (lf 2056383) (lf 882798990016839722) (lf 2056383) (lf 2056383))) (node (node (lf 14161207443) (lf 7822239221555506102288) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 8265123246295321624660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 122610311200848) (lf 1827031) (lf 1827031)) (node (lf 3260709) (lf 891820483728162884) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663780156267462668) (lf 119852807815192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 40136939708425) (lf 105012756086796) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980517099) (lf 9002902895471056437256) (lf 16980517099) (lf 16980517099)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 107215269888028) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 864793394713935918) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8929206034056162730178) (lf 882810541465698342) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056315) (lf 91264834125860) (lf 2056315) (lf 2056315))) (node (node (lf 10537279629) (lf 963883583041880142) (lf 10537279629) (lf 10537279629)) (node (lf 16308986035) (lf 1008923977160851542) (lf 16308986035) (lf 16308986035)) (node (lf 138003407790235) (lf 990896933999181884) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050817) (lf 134148203675696) (lf 17249050817) (lf 17249050817))) (node (node (lf 10537312389) (lf 1008885487811231760) (lf 10537312389) (lf 10537312389)) (node (lf 16980123837) (lf 105014501302310) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 666607514057605128) (lf 876647) (lf 876647)) (node (lf 3277107) (lf 945866977925791818) (lf 3277107) (lf 3277107))) (node (node (lf 8117414157133615939732) (lf 8264898035527627112476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6241787979) (lf 990896930777956364) (lf 6241787979) (lf 6241787979)) (node (lf 16040911055) (lf 945832893064970252) (lf 16040911055) (lf 16040911055)) (lf 3539313))) (node (node (node (lf 11208302727) (lf 1134999476013858856) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 954868686333313078) (lf 1400875) (lf 1400875)) (node (lf 12544308438262509879364) (lf 990885382885965866) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 14020102025499227619420) (lf 120952453529636) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 13892706443) (lf 1080983770423492698) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 981901273039798344) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321749) (lf 990899676537126980) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 1098993765584617520) (lf 3227913) (lf 3227913))) (node (node (lf 963870385950048390) (lf 9298122862643030704144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231151776) (lf 747672311309844488) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6778560549) (lf 1098953083654012936) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 1269903) (lf 927827290380369948) (lf 1269903) (lf 1269903)) (node (lf 61028197556295) (lf 882810540257738772) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 990868890009927692) (lf 7718199347) (lf 7718199347)) (lf 3416479))) (node (node (node (lf 92918464454791) (lf 105565599850554) (lf 92918464454791) (lf 92918464454791)) (node (lf 1548429) (lf 927847088837476410) (lf 1548429) (lf 1548429)) (node (lf 134705007206549) (lf 134153237332016) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549821) (lf 91263223595046) (lf 16980549821) (lf 16980549821))) (node (node (lf 88520417976457) (lf 702640711539064848) (lf 88520417976457) (lf 88520417976457)) (node (lf 1405189058262908968) (lf 7896161339924160348238) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 123709890928797) (lf 111063492853834) (lf 123709890928797) (lf 123709890928797)) (node (lf 3473689) (lf 990900775847247928) (lf 3473689) (lf 3473689))) (node (node (lf 12550627475) (lf 105564793585688) (lf 12550627475) (lf 12550627475)) (node (lf 116561454579844) (lf 105012487913480) (lf 116561454579844) (lf 116561454579844)) (node (lf 16712081577) (lf 891787497708060680) (lf 16712081577) (lf 16712081577)) (lf 3408207)) (node (node (lf 15100813469) (lf 9298140883638609985564) (lf 15100813469) (lf 15100813469)) (node (lf 5436465169) (lf 1098959680724262932) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028083) (lf 9002776801278559600660) (lf 139104933028083) (lf 139104933028083)) (lf 107212047974416))))) (node (node (node (node (node (lf 155659) (lf 981891930814890000) (lf 155659) (lf 155659)) (node (lf 303139) (lf 864793394311282728) (lf 303139) (lf 303139)) (node (lf 62127843434513) (lf 97862910623780) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980582645) (lf 1098959680723877908) (lf 16980582645) (lf 16980582645))) (node (node (lf 92368171745412) (lf 1080971125435793466) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941189316623) (lf 1135012671696896058) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134471) (lf 1004410480989077554) (lf 14430134471) (lf 14430134471)) (node (lf 1056863) (lf 8117369124431514189862) (lf 1056863) (lf 1056863))) (node (node (lf 87970662170760) (lf 6715371526736136437776) (lf 87970662170760) (lf 87970662170760)) (node (lf 94905178124558541550665754) (lf 8265105228598277226574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811344028) (lf 990902981514461258) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3473693) (lf 120952453726264) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 12885491736) (lf 1286173) (lf 1286173)) (node (lf 56630687883271) (lf 990896930509520904) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925227) (lf 882780298319167496) (lf 1925227) (lf 1925227)) (lf 3277139))) (node (node (node (lf 7158066364012550996100) (lf 116559171977240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 8265069178910537269288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020455122562727954) (lf 122609640030244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 9002920916466635718676) (lf 2039929) (lf 2039929))) (node (node (lf 13624369291) (lf 131954281570416) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 963883582840553550) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 6375997496) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 990885382684540970) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1220629) (lf 8264979093723850162192) (lf 1220629) (lf 1220629)) (node (lf 173731159187484) (lf 8855446079352376918102) (lf 173731159187484) (lf 173731159187484)) (node (lf 12987084341976450695200) (lf 990907373118521426) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326247) (lf 945863679390908484) (lf 3326247) (lf 3326247))) (node (node (lf 121508719730843) (lf 981897974504865816) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663051) (lf 882782499154460684) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8117513223126915891208) (lf 1957999) (lf 1957999)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 1080971123422527516) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 1008911881324986414) (lf 31338833174565) (lf 31338833174565)) (node (lf 1744981) (lf 945860936248999974) (lf 1744981) (lf 1744981)) (node (lf 16980599019) (lf 97859890708516) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973575) (lf 1135020368882270286) (lf 1140973575) (lf 1140973575)) (node (lf 12685041813) (lf 1080987068757049440) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956382669815962) (lf 1004411581708681284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248952513) (lf 107757508788272) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 7896134284241535614992) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 105015977697340) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 8117233999950018412552) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 270351) (lf 819740898920677404) (lf 270351) (lf 270351)) (node (lf 6241787973) (lf 105013292859412) (lf 6241787973) (lf 6241787973)) (node (lf 1657395039200723024) (lf 882782497342357516) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 1008901984982138926) (lf 13355901063) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 1135012671428460598) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134705007206611) (lf 105015977410608) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980599029) (lf 107757508788260) (lf 16980599029) (lf 16980599029))) (node (node (lf 26939175854093) (lf 1117024662070427760) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617327796375) (lf 1117010363385823304) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369941) (lf 1004413780866187334) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 990889780731052082) (lf 3293453) (lf 3293453))) (node (node (lf 10330428900450345598996) (lf 9298167898639304491024) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 614467) (lf 122604673695752) (lf 614467) (lf 614467)) (node (lf 2023655) (lf 7305658325498614562824) (lf 2023655) (lf 2023655)) (lf 3342661)) (node (node (lf 1564815) (lf 1116978477548503068) (lf 1564815) (lf 1564815)) (node (lf 113813078204559) (lf 909832138022010900) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 8117450174931155845132) (lf 16577880275) (lf 16577880275)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 1080953530431176720) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 954868685393788968) (lf 1368227) (lf 1368227)) (node (lf 7584096337) (lf 107764957872164) (lf 7584096337) (lf 7584096337)) (node (lf 8121147479) (lf 81369229623316) (lf 8121147479) (lf 8121147479))) (node (node (lf 2885787659) (lf 13087801416) (lf 2885787659) (lf 2885787659)) (node (lf 855780147877691534) (lf 1116994970222919738) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430036119) (lf 945860937054306354) (lf 14430036119) (lf 14430036119)) (node (lf 2105595) (lf 846767994779959334) (lf 2105595) (lf 2105595))) (node (node (lf 5570207763) (lf 8855193839290336739344) (lf 5570207763) (lf 5570207763)) (node (lf 102816351084699) (lf 8265123242996786741326) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1098989367538212938) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 1098999263142838328) (lf 3440927) (lf 3440927))) (node (node (lf 51129237020685) (lf 123158187999256) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151111) (lf 860268902083624972) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925323) (lf 8117414143935113560072) (lf 1925323) (lf 1925323)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 131954482479128) (lf 2483101701) (lf 2483101701)) (node (lf 127005338443943) (lf 9298113868637915480104) (lf 127005338443943) (lf 127005338443943)) (node (lf 118211795902611) (lf 134148203995172) (lf 118211795902611) (lf 118211795902611)) (node (lf 1693423836756623416) (lf 8117513229723985657876) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1946263563) (lf 138551351337084) (lf 1946263563) (lf 1946263563)) (node (lf 11289920815357227327522) (lf 1135020368680943694) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 104576584825608357357895706) (lf 134153237332024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067553) (lf 97861903990832) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182981046451145187346) (lf 963875883037933584) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685107357) (lf 9150593986731289870426) (lf 12685107357) (lf 12685107357)) (node (lf 15101304993) (lf 1098999263142862940) (lf 15101304993) (lf 15101304993)) (node (lf 3359023) (lf 9002956971651933814852) (lf 3359023) (lf 3359023))) (node (node (lf 121508719763613) (lf 1080981565829988376) (lf 121508719763613) (lf 121508719763613)) (node (lf 120410416439435) (lf 909804096918732812) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 9002677717688710758412) (lf 7449731119) (lf 7449731119)) (lf 3260771))) (node (node (node (lf 2617319431) (lf 878304193193394216) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 1080959575597318190) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135158341) (lf 1098969576328912934) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315707) (lf 5369102372) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239495) (lf 1008923975214694486) (lf 3154239495) (lf 3154239495)) (node (lf 12617924756) (lf 1135043458425127032) (lf 12617924756) (lf 12617924756)) (node (lf 68725987057755) (lf 107764957970500) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 108857020432432) (lf 3219847) (lf 3219847))) (node (node (lf 5838675991) (lf 8265096187314162008080) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 860264503768612872) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 74770012209160) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 86441664369572614215221262) (lf 954868684588482588) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1495245659191197764) (lf 860280997248581652) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 2105585) (lf 990868890009862156) (lf 2105585) (lf 2105585)) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 878304194132918326) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550758539) (lf 1135007169977581622) (lf 12550758539) (lf 12550758539)) (node (lf 16443482325) (lf 108858027065392) (lf 16443482325) (lf 16443482325)) (node (lf 16980598973) (lf 990902974870536228) (lf 16980598973) (lf 16980598973))) (node (node (lf 44533509398541) (lf 105562780139536) (lf 44533509398541) (lf 44533509398541)) (node (lf 1107989974220161174) (lf 1135026961187029064) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890978005) (lf 945864779774967878) (lf 123709890978005) (lf 123709890978005)) (node (lf 3522833) (lf 891820483057057848) (lf 3522833) (lf 3522833))) (node (node (lf 6107144219) (lf 837761893560287256) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 122604673761288) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 765686707202113544) (lf 16040911015) (lf 16040911015)) (lf 3424585)) (node (node (lf 2214830097) (lf 8265069172313467502620) (lf 2214830097) (lf 2214830097)) (node (lf 999912930287337614) (lf 81370236452884) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 945832893065330700) (lf 16309182643) (lf 16309182643)) (lf 13087801379)))) (node (node (node (node (lf 1204359) (lf 107212852920344) (lf 1204359) (lf 1204359)) (node (lf 1315106069458231330) (lf 1080969474960392232) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 53331750363153) (lf 122608834625572) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 846758099175309332) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033517067) (lf 116561118134339) (lf 5033517067) (lf 5033517067)) (node (lf 26941189333009) (lf 116561118134344) (lf 26941189333009) (lf 26941189333009)) (node (lf 16711868629) (lf 107764957872184) (lf 16711868629) (lf 16711868629)) (node (lf 2105535) (lf 990883183661285414) (lf 2105535) (lf 2105535))) (node (node (lf 12013707411) (lf 783705504831881232) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 9298167932724164952142) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 122609640030288) (lf 778319) (lf 778319)) (node (lf 3178789) (lf 909830484191166524) (lf 3178789) (lf 3178789))) (node (node (lf 85837127537679366701088780) (lf 113254932742168) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1035945575395639430) (lf 122604942032908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 7453376393276635529224) (lf 16846250187) (lf 16846250187)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 783715955829489692) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 6863008546213539004462) (lf 127005875364007) (lf 127005875364007)) (node (lf 133605361377491) (lf 860285396503117862) (lf 133605361377491) (lf 133605361377491)) (node (lf 17249018101) (lf 91263223513124) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731940491) (lf 116561319460936) (lf 9731940491) (lf 9731940491)) (node (lf 12282388627) (lf 1117009268706312276) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 882808887433527356) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050873) (lf 5369167920) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537312403) (lf 1135012668878323728) (lf 10537312403) (lf 10537312403)) (node (lf 12953559197) (lf 105012488036360) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 630578719991365640) (lf 876645) (lf 876645)) (node (lf 3162419) (lf 945864778902536262) (lf 3162419) (lf 3162419))) (node (node (lf 121508719730829) (lf 864783497901178908) (lf 121508719730829) (lf 121508719730829)) (node (lf 1053955576127045770) (lf 122604942393356) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 891789696731217932) (lf 16175194287) (lf 16175194287)) (lf 3457393))) (node (node (node (lf 4765048839) (lf 1008898686447255592) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061833) (lf 864793395250806838) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995510293) (lf 93464864358442) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298289549712696230074) (lf 111055640920100) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11745239183) (lf 1008926174237950042) (lf 11745239183) (lf 11745239183)) (node (lf 134153036513428) (lf 1080977167783411784) (lf 134153036513428) (lf 134153036513428)) (node (lf 8389369947) (lf 945863680263340100) (lf 8389369947) (lf 8389369947)) (node (lf 3326211) (lf 120952453726256) (lf 3326211) (lf 3326211))) (node (node (lf 12282159239) (lf 8043744265628499492880) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 105012487553032) (lf 1564847) (lf 1564847)) (node (lf 1089999768120737954) (lf 909801896485879816) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3277117)) (node (node (lf 1564833) (lf 1080969474155085852) (lf 1564833) (lf 1564833)) (node (lf 1495245659191148556) (lf 122605479067668) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 7852679219) (lf 909804095509299212) (lf 7852679219) (lf 7852679219)) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 954863187500105782) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12684976269) (lf 8855419040162426601526) (lf 12684976269) (lf 12684976269)) (node (lf 16443416725) (lf 115461539381296) (lf 16443416725) (lf 16443416725)) (node (lf 17249050845) (lf 765703199339659302) (lf 17249050845) (lf 17249050845))) (node (node (lf 82209907429036952849072140) (lf 981863889643962384) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 66524279136297) (lf 1117024657037197384) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733455517) (lf 1098987173548294214) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326229) (lf 990899676335603768) (lf 3326229) (lf 3326229))) (node (node (lf 10537361547) (lf 981877083783626776) (lf 10537361547) (lf 10537361547)) (node (lf 97926681115941660810297348) (lf 1004410478170505224) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712081639) (lf 74770549178376) (lf 16712081639) (lf 16712081639)) (lf 3391821)) (node (node (lf 6509830161) (lf 8265105201110486532124) (lf 6509830161) (lf 6509830161)) (node (lf 5436465225) (lf 990873288258060308) (lf 5436465225) (lf 5436465225)) (node (lf 13724936103172250681444) (lf 81369229459476) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 878304191582781456)))) (node (node (node (node (lf 1335435) (lf 12886237208) (lf 1335435) (lf 1335435)) (node (lf 30239724216359) (lf 954855485617012776) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618231379) (lf 6375997476) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 8117450179329202356244) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 119859653664858) (lf 13624254603) (lf 13624254603)) (node (lf 1369121227842846736) (lf 131954281152584) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15034138836) (lf 108858027065400) (lf 15034138836) (lf 15034138836)) (node (lf 2023663) (lf 93463857528874) (lf 2023663) (lf 2023663))) (node (node (lf 12013756563) (lf 8043600150440423374864) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 8855419056655101018196) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 134153237332048) (lf 1827023) (lf 1827023)) (node (lf 3309861) (lf 9002902928456405270596) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736230924) (lf 123151745351704) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535120453641) (lf 860285394758287372) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974507) (lf 9002920909869565952008) (lf 1974507) (lf 1974507)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 927848736091652124) (lf 9463472261) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 837765193034842158) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8043744303020015894674) (lf 1004410480183771174) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615707) (lf 990883183660941348) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537246853) (lf 1008919577168183374) (lf 10537246853) (lf 10537246853)) (node (lf 16308920467) (lf 1135024766727454806) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029675210) (lf 990895278490615868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018097) (lf 882808885621522480) (lf 17249018097) (lf 17249018097))) (node (node (lf 117108525670533) (lf 1080943082922901520) (lf 117108525670533) (lf 117108525670533)) (node (lf 139101174472861) (lf 105014769737770) (lf 139101174472861) (lf 139101174472861)) (node (lf 942183) (lf 666607515399782408) (lf 942183) (lf 942183)) (node (lf 3309875) (lf 990902974870585418) (lf 3309875) (lf 3309875))) (node (node (lf 8117414157133615939724) (lf 9297915703657241051164) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5436432397) (lf 990868890211549196) (lf 5436432397) (lf 5436432397)) (node (lf 16040911023) (lf 1098955282677268492) (lf 16040911023) (lf 16040911023)) (lf 3178869))) (node (node (node (lf 13355786375) (lf 819750800632234030) (lf 13355786375) (lf 13355786375)) (node (lf 32438747488267) (lf 981890284097585206) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832804051) (lf 1098983323848310826) (lf 14832804051) (lf 14832804051)) (node (lf 14020102025499227619388) (lf 134148203675684) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 11745222791) (lf 1080987066810892384) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 1008922871206674504) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555767837) (lf 1004423676336767044) (lf 53332555767837) (lf 53332555767837)) (node (lf 3260681) (lf 1098999263142838320) (lf 3260681) (lf 3260681))) (node (node (lf 31337759301641) (lf 8265123208911926280208) (lf 31337759301641) (lf 31337759301641)) (node (lf 140750441922720) (lf 860280996443275272) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892455) (lf 747672308155727880) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 1564827) (lf 963856087936204828) (lf 1564827) (lf 1564827)) (node (lf 100948774286038799349235726) (lf 882786897200971796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 1098955282677432332) (lf 16577896691) (lf 16577896691)) (lf 3441021))) (node (node (node (lf 92918464454789) (lf 107215270133818) (lf 92918464454789) (lf 92918464454789)) (node (lf 12617859212) (lf 954868686601748538) (lf 12617859212) (lf 12617859212)) (node (lf 9003002017000365523092) (lf 134148203995184) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664395965) (lf 882796790993518630) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 720655664502898824) (lf 7822122127965194256400) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1405189058262794264) (lf 8043735292514105196622) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139103322218653) (lf 111057050402890) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490073) (lf 1098987168514752568) (lf 3490073) (lf 3490073))) (node (node (lf 14698111123) (lf 95662343831576) (lf 14698111123) (lf 14698111123)) (node (lf 116561454579844) (lf 74773166686216) (lf 116561454579844) (lf 116561454579844)) (node (lf 16644964582) (lf 909801896485978120) (lf 16644964582) (lf 16644964582)) (lf 3440975)) (node (node (lf 12953329809) (lf 9298167905236374257692) (lf 12953329809) (lf 12953329809)) (node (lf 53331750412361) (lf 105014500835364) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114419) (lf 81367618945044) (lf 16712114419) (lf 16712114419)) (lf 927848735286345744))))))
set_option maxRecDepth 524288 in
private def p26138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b2a3c1c7d50f051a363f6868c8f671fa434647b18fd61a323d7c7e50d19150e3d785428f5b1eb42a147158f66150a389c7b10a85073e38981ce8e231c440e7470f8e2a073a386c70f039d1b5e38681ce80131b5c00446d58daa0022368c6d100111b2e3658008a043012423d8f6c860f0d2c183430986960c22256c5130959120e28a8482890b145424243df8a2e0f7a1f1c51707c5109e1b484268a4f144429345238a22148a292c5110a49403e28d900e8c970d4c325437d86d60df2045c51b01150d7e101835e9fef083c7fb437f86d60dfa532c21114c93fbe1a98fee9ff70dc47fd4fc583ee3f127eac5891fa90ed61b783b49f7317bc7dc4fa586de3e927d7c36f1f5d3e8e28d8fa29ef70d5c7bd4f6389f23d8a80fc0491edd0a461ab829087eb147c1fa44bf8a3612fa1bcc36b06f10ece1b783b287df147c1f743ed8a3e0fb21f9c51f07e50bb61aa82ec85e30d5417842f386aa0bca21ec37108790c761a9831c862f0d4c18b431586a60c5211fc20f047d08ee107823a8483083c120444586e2111221fc371087d08e61078238872f0db41cb44938a3a124a175c35505d50bbe1aa82ee858b084c1624275842209d21cac36d07290e461b6839087270db41c943b786de0eda1dcc36f0771110e1b8844286b70d441ad435986a20d62263c51b098d130e28d84c28983146c26044c58a3613127adc36f1eb514ce28c853287330db41cc4ff586e23fd219fc1fb067d3e461aa8f90808f011c1bd501d820e018411e501b82ce40663d186fb8f9e1bea3a2c7cf0e89405e03081e88f8717e41bb87650f8528660868a18a02b1bd43e1501380c2403411e50118b3a155a807c18301150e6603485750731403606f80db004d0dde1b18376a017192427c8682a013261c52d82f5141511061b88440a00f0d5c06b8f7aa00b05b40cc4f2d88a63cb2385c75d0e15400e0b98643083e12b2325c64b062d14ae288852a86fb010c1be50018ad6160a2d8c5b30b62155a7ffc7a30f9b1f3c3e64fcf8a2207c426f85269e8b3d144b882f914093d1617d82f713013cc67198f3108a23d1250cc363007604c47e78376888317bc22049939432264a7fec177017206e2220c123088129961b7859b0aad0c661a983189433286417a8a649ff704642214ff98026006c0404ff780ba08fa7fac51b0a3a10f27f9c5730ade1a9a158c20d05613fc61b8811908813fbe32583189fdb0dc422046e18f3a1b827f5c58b0aad3fa602080869fcf0db42b483949fcb083c2b5823a86370d4c18d4fe386a6192c18d4fe182f206fa7efc1f9017a041214ac35705293f761a881fb06b13f6e14885bb8b7e16ec2ab435f8d920d7a7ecc3cb07920efc7924fd79fae35dc0768dc49faf03bc0788d329fab082c04b82668ecb1e743b24fd3821e00e42298f8b0de604c237ac79d0de93f4617d85f89f9f1d9c37bc75b0ded195e2a285470cad3d862ba8f609f9b15ac32243f18a3203641f84fcb8d92080c1ae42898b560d3c14d80c905113f2606b8104867f0cfc7e3c6bd06b93f1628886b5083614a27e1c1ff06b91de605e80b90ef201840134fc1805e086a7dfc6450d6e1a9a7dec2011f651cde04b826482131f5439b4103821207540814e898532245271dce8904aa093c71d4e899d1209247294fbb8aae17f42d24fb982461112171c34d05c51d8636d87608583009c7b282c105dd0ed604f83b48e5f1f9c3974fb783ae079c0804fb58a2214a40cb87038f42191e3ee87028c8b191c32285569f67035c0834fb19c9e3a0c1248d80847b083c11e4faf813e0eda7b0c20f1ec13eb62cb83b70766007c7d5c64d0aad3ea61a8835e9f4f05bc2574f718a3e038c7b84fa5813e0ee27d1c64d0862130a3d3c7a90f4d3e860228115004d3e7e1a986530b621a9a0e1c20306bd07060e081d103853e7622d810d02653e6e1248f9984323e5e03c8f958e321b6e3eb86da9f27061c099421b840e086a369c6d30f8217ea7c8c62502b60bba3b9c7730faa1c5a7c7c5cf0b9a1a9a7c6c453021e04ca7c5c55b04353e261b485d5021e109a7c3c1330de71c7431ac7b50de518c631886350d4d3e1632c85a10bee17442ab4f83829e183c7c0c1690c5e3dfe37f87a90fa53df60ea81d3052a1a7c1784f7b8b6e0a523e4c34d029a1844172862f0e871d0c3f387c88117192426140898116002c0444f798c663dde31d86a69eeb027c2c783b70a3e0fcc349869b0b9a1a0c2d24f7386de166c05483b6822b045408981e89ee317041f84f4786ae170414a429386ae0a4a3c3c51f0b820fd23bcc1a1035202e40f48113041e030401381a103523d1a393c51f07e11b6636c87268ed31f543b946cd8d9a1da23b5c7b90ef11ca63ea87288e7b1b4c3c347398da61cf2367c6cf0ed51c9639287d70e710a3e1ab828e8e571c943eb872a9edf11d47b6c36b06f91c8e3ea872286f70dac1bd4f6b8e761cb63e3872c9ed31e94376c7b90dd93d9e0aa8159004d3d960ab8153004d0d761a8835c9ec719240bd84c29ec301a411f4f5f80fa01fc0134f5d83a6076c0df4f5b82ee05ec1dc4f59841e006c2a482409eaf07540ee81be9eab11542248f0c8433081c10c4f5391521fec14d88649ea33d2c7a68f4f95e2104449f4f4d881210341fb89489e97102c20783fb15a93d260308f4780ca07a21bfc04706fd) (q (ReplayFast.packedGroup 6 0x40868108c3c8dcb1b9438d5123a22a0862379c03902621bcc10c5121890e3fc288fc487223b15a41cb511b88e60df27b7cf6f187944661bc8c3ca22f086c88ac5f922271ed438e511180860dea887c5d70bf144362f18ffa8473017411c47af869619043d7510b8422083c14851098876124a840c5ed2101441e3208662a14f009c80690a6a20b00e410a5103816607bc0cd51018d8a43fe1008532a1fb0a4c14a826d045e155a87dc02f04aa156c87cc07b1f2a086287bc1850caa130a87ac0d301aa009a879c16d0c820c1a7f1c3311fc542e610190b8a1e3188c17944cf8d5e133c21250ef899a0ea41fc8f3ea1db07fc87050eb89ca066a874c32120d243743a8c7450ea1439e2769044a1cb0a9c2f982d6a1c715741bb50e18d863ea286fc3350da1411619090449f431d243d542b79eca009c15b82ee94f302741088fa08c57184417c862a936b26d43e48a78a1bb0be4172c14d0c220b9286dc15b092543661908fb4a1af07d40b450d583fe0cd41ac4121824204740f450d38856128a4fec4e109c613344fe50d1828206e2867c1ff1f5143360068015010d40660fa9018a1230ce484850cb89e614ca846c5c101c60fca199c333211924e61fc8411081224e27cecf6901ed052e0bc814a8e23037c11a82948e1b1c4407b47058a22053c7ce852a82c705b41a581ef0e0a065407380eb0e1a1bec0b147058e0a1c0437d86d701d2058a85ec5c12179432631f8662a18f42bc0cc50c58082020a861c7810f493f861978fe09f6b1abc7da50c1a01a0a5285fc37106de130285ec0e30529418e831877ea17705fc0f450b98d9214ca85bc68f0d2642d626290b383ba1c9a39ccfa90d221a4c39c50b18e16066a857c7090ea541160b68641208a066a856c6fb0e1942ae3858660a1530a740378fa6a14f09ac14950a586961d3c36b8307028e0a9c17750a383ba131239cc22b052a078c178432b86561ce2850c2692047038c8115095a12a096a84fc1fd20c9420e1a99082a13b01047c580269f5b3eb4293509b83ba041a84cc17b09e606fa84bc1850631425608380d50af209042ab861f058141be0958196a0c31e4c3d0503da0c20dda7e1c6bb20791ce6837826906ba07440ea906a8da31b1c7e1417782ea05dc7af414b84d23f8a0a4c14b02920ac439c86d0a0cf05b4833509382ea05dc01350678642419a848c1ff1f8d1c463768710a11f1e4c3be508d82f23f8a845c5690aad42266e78dc707823722843c61d0d4d42161d485af07c1420e3278319210317a4353507f83f641f6363835ca0db05e4836507b80be020a83cd079079a0f1476250799d960f0c76950778ca60c6a3b7c71704350e8e3b783a2a0eb07bc838904f8642413a839c79f0a4941c627286af084941be134868f0d260c6c0ee9046a0db09a4835d0470d360c6a834c16d20cf190418450658d8a14ca831c78f09094066295901902d141863908766a0bf0dd41d48f20a0bb190c1d484aea0b701fc05d8102a0b33d94178505781a20f8a82ac655098d414e13e8102a0a302ec05b8026a09f05b427281f10f42191c059819aa09b0114060504b81aa041a824c0d7208f09a414950458cc61c2e38587e281e70924079504381ae3f7a820c05d04793ed67da8424a07f15ac11e503d83fa13fc299503b8b6a036437783f2a07305ec26250378aea0e5a080c1dd020140d631f84ae8f771d6c3f045c98f761722819c1850caa1312818c12b033140be184825d052540b606b8292a057035c81250299d960f246e7470383361c0c21247bb8a561e9c3dd502781ae09a4812c5b70525408e2e082928ddf15a42c145cb81f21bbc2e550138dda1c1a801c73d0ec53f6e31f84ac9fa70f0c7334fcd8a4e3ed63318fad8f821e827d3cf6901f10d7e1a8835e9f3b1b5c3cf4f9b83f63ea27c5c05900b607a27bec1cf0f611bbe37787bc9e8b16d41f947c38ab21f0a3d4c63f0f51392e72585591ca13a26357899389ca149a3f6c7530d5e13943d385268fd716dc14847e98eaa1eaa3bcc0450ef10b061aa82c08fcf0d5c7ed47e583e23ed23eec02f1f351f6e10790128f930be43e447d78a26400a3eacf4513251f3e14e8e888f8f083c7e647b9840e3f4a39bc5890e6d1ea62898fa68f3b075c7be41c38d8a070a3ccc0391f151d762ad821a8a530dbc7d643ab80763e72156c20d05590856103821484c7082c13142678416099a132c20b04c90d9e1b383aa884b144429442e5869a0b92114c209045108961048224844f0824113430586960c1210bc207042d098610582608567083415942af841a0aba1c4c36908490d961b2838887170d941c5442186d21082214c3690851108e1b48422895f144c25743e18a2e0f82255c51309551c3e3ae870e8eab1d743aa47498eba1d22377c75d0ddd073e3d481ce8f171ea43c547098f521c223adc7a90f311bfe3d486fe80131d6c00447598eb61d6239ac75b0e691c863ad87208dc71d6c37147418eb61d0236ac79d0da91b9e3ce86e68f6f1ee43db47818f721e023b8c7b90ee11e3e3e7878e8edf1f3c3b747c18fba1f6a3c9c7dd0f251dde3ee87768f5f1f9c3d746d78fce1b5a3c8c7e70f211dee3f3877a8e9f1f9c3a747b58f6a1f023abc7b50ead1d363da874c8e671f1c39946e58f8e1b923a5c7d70e951cc63eb87308f5b1f543d646cb8faa) (ReplayFast.packedGroup 6 0x45b60a2844706aa0d440a2846519aa17542fc82f9138933b666d8187028a111c2328cd50baa13b42fd46e799b6156c5b9802f04321c743da871f0dce31a400b800b174a03ac6769163016a061c27681450bf611942ea8cd4a2c7023c0488c53226e3322676c0170016075c0ef8447028a0d040df47598be60d541ab856b0482005c00a804d00163f941218259189a15646768759088e11542278c29170e31e46798d25007a0e7481082190e3e1b840a2807905a203ac0d88bbc8eb315648ae803122d20ddc8b1876701ca1c843ac916d043245be60180eb172545b60608187036208646068c2922d7196c1935169873a0e84674515d8ab22d5c5bc803d04321c7c3b2915706ed33b61aa83570ad6090400b804d00163f941218259189a33b48ae9165836645928b3c6270afd45962388144a2c700c48b1515d8ab2457460a8c0316ae2e4c018839d01d6458e1bb876100f145760f381d701fe15641a8803d04321c7c370876506ee456c8ac807108e224b28adcb7922af0e6c5be4ced8ab217cc223844f22ae05140da915d007a086438f86e119da456c5c0516184fe457e2c8827499db0b448108bb918ee33b4075839d00f145668ac807aa2bb308c8add02105a1456603b839d18da03ac5d45157888e2a1a64ecc9706aa0d5c7f28c6504b22db4605803d0486313464e839d0ad60904026855d04321c7c370807901e232928aac0e52189454e2a285a4a2a30d0c2d2514f85b245241684b3d807a2cf28a6c60d229715342d2514986a60d548a3c117058945167bf8166a2870a6c52251418b1e3eba50cc45b143144fe028807aa27b178c08c846b1fd944ee81e8218a273027413a513786a60d5c89ac59b015209d2899c717042d44c6167867f0c1944be07580ed18e544ae066912b06f53e567ca807aa25b145c06881cea2570d541ab800b224f15ac12051258e2e1c7c36586f5015e04ca88cc6d50e3d24e649c8f4d15aa0ff449e4f6b8d3a077c230846d098531361aa8357189315d40348240988f00541204c438b1e3e9261ec083187700540604c398e42086a61bc487093d2ffe32c850c9733140c5adc60709492cf681e821a950f06cc0a248b189623e9244bc4870e8f017c1cb43258cf61832142c71d0f6a17da067c35506ae0d4451c82f912f903361928bff024e03342ae855b187a313406782850e8e225c0eb81df008e06ea44bc35108e6273a3a3c1d703be0d448938479139e0d040dc428597fe03342ad8c4d0aba30f41928285189211e41bc4285831e06447b540cf888e2ffc066855d223103365ff83250072086c38f871d0eae2d6c6268285019a2e640678327068630ea067c0cf1876064433d8c48819f19fc2748c48819b1bd46218bff0072081c59e835306920d541ab8351026204cc0f680cf157229fc5228a5d112e181c0b6814d156e033486e40cf8dea2ffc01c8c43026604c40f68207167a0d4c1a4835506ae0d44304860b159e22c45438a67149643740b6814d019b1d1c0e780cf019a1b52142cb5b189a2ffc192803904361c7c37a8c430cb22e640998285187230dc61d819108de312261bc2c9186e17742318c4698730d4c1aa835114fe297419082ab18760b2461b4b99864a2d6c5cc8c4c986b18e4619c5e30c192e6622386390c1a178c623845122310a165ad8c4d17fe0c9401c821b0e3e1bd438b810918860d440988133224a0a145cc818d18760b2461c8c3705620be431c846f156d0a16264846f015607b459e835306920d541ab835114fe291452e832102da053461d819b04ee1c046198c35050a1b5a893c47906fd44962768c489ed730ec13e8b989887043c0868c47204230da5adc5f317fe0c940938c3905aa408462387b902c22d6c6218f6b173140861a983551fa3048c2f782c49887444461e83c918853dbe2c785a49ed717cc1928127179709f416c43259796449419282c7186e0b3462685d717fe156c10d871d0f6a3dac2fc844704fa0d047e88041028a0464623844f1edd3f4661a8c3904b6449a7b5c325059a31347b585f518720d541a88343188331045334f6b98723dac2388475189230f413e83cd17313dae1aa835120410c965ff835306aa30ec1928c370596045c61c8c4d058a156c2e88f6b224a086c38e87b51fa244ac2fc512597fe00a48924f6b86a60d5408b82c50bde311c1658f6b189944ae32d8c4906aa0d442fa84712043297417c898a9fa30d4c1aa8117058a17bc62385d117fe0b2c626855b0bf63dae227901f1879310617c8994864b0d4c1ab832504f616445cc8275015231041e283c320423122192cc3b1fa201045ff835303ce0d44619830310fa21fc13f912b06f630f42ae803d04361c5c38e872902121d5c7ea8267064a310400386590b1e3ebc15985a50ba2422c7a240018002000c1338f6b056544ae1818bff0a6e15042c385891882027c1dc912b0436449601e9124a2571c5c38e81090eae0acc1918325022213b462384b1189144a632c85a49fa330d45ff8b5b03ce075c1a882531fa22e6407f80eb04b624227e8cbff16b600bc12982150e3a1d5c38b87291876079c0eb804504f630cc18183231faa061c620809f020e030239fc5d7021a44a4158873f02121bd43df8fd1026144a617a82f7202b04c480a85f8a24f2e640f381d706a22d6c07f80eb04ae2422892c37b1879))) (q (q (ReplayFast.packedGroup 6 0x7b4355862f1f061f4c027875b039e1b2c04a84ae96d3039401c8077192e091c10c871b0e6631a45b88b6887030e045b4c76118a50e0603b8c69048a00e48108cd504321c743da871f0dea1c5c3c18729021e082435281e705061cdc6648b6908a617543dc8f8d0bf217ec1c4842702de183c0a784a70c7e136c25787950f1e0ed4242838107e52da604f836f2042084c34e835303be0d541ab835119c217941628c430b1e003c26185570182280433d857b09ee1832066c077059645242a682c7019a2e9464b8045048e085c38b871b0e521ccc5f18c5300ee2da40728c6916e30a0c14f4b6998d22f8c629807704121a5c141873717da33242e28c43013e169480580c0819b01dc01e80cd0f8a1c8410c8a87848a091c63240cd858e45242e88547022e0b2c81081e503ce1a840668bb917862e8c22785fb0cb617e45de862708e22da4020814509423f7c83d8492819b0b1c8a4854d0ba2151c08b82cb20420a9c109804516e22a1c5c3862717c603342fd8bf318a2196c8b28c5a97e7189c01e854700ee2fcc64a824704321c6c399857f0b8a2fb46334bf38ba217ec3138045007a154c2a3807704121d7432d87170e522fcc14180cf0e6e32b465185830366027c7af80c0819f01dc14180ce97e701148b28c78819b00f403b80cd18be091c10c871b0e6615fc2e28c7d17db0a0c1504be386a60d5c89c4b87a0420b2c08b8a87229215342e8869d03be17e45c384c31a5a3e941e08d0c970f01148b24a87808a111c5f18447008a2a1a5b8c0452292174408b82cb20422dc45c3844717da2a1e2278455150e34925f6cb87088e01145f1cd2908922a1c6964b87807a2de410c871f0eca0ddc2fc8b890742347a5bcc077048e09245b64b718c4e45242a38b6980ee08745b1c25b0b052d7e22785f896a3314c1418c688ec30d4c1ab859122711d663ac803100562e923accb73006e2d3a370cb9b226e2eb236ec29b12f90c8e2398f6c825b043c7c685fb09b6109a066ccaf0596320203dc35306ae458203bc0cd06aa0d5c8958fe504b2327409680770ec201ec01e803116ad01ee1aa83570ad6090400a800b1fca0964626807b182a2d5c616839d06461b7407280c103661b8236ec35506ae3f9412c856b04822d5c6268c15073a013412180790dba1ccc1aa83571fca300c2b5824317c51b861aa83571eb2083c34e81df18520f0460c8c430b1e130c2f1855686472d5c0f381d706a203fc8b7892880f715741aa83570ad6090400b804d00163f941218259189a086438f871d0dc21d943ab807b18da2d8c63e839d059601e41bb8c63088e05141668c67064602ac5a84323a25e2e7203dc55d06aa0d5c7f2824304321c6c399871d0eae1c7c3b286e106aa0d5c2b58241009a3f941218c4d0eb20c8c8b4807a86471c743ab871f0eca0d541ab8fe504b20c8a3acc35506ae3f9412c875906472e24166835506ae3f9412c82cb16d231345bc856b0482005c00a800b22ae2dc41a9835706ee111c0a2818706460c0c8af8b5e8eb30d541ab856b0482005c026800b1fca090c6268b8719ee0e7403c837701d6111c5e18145036606c469682d108921d625c3c35506ae15ac7f28243170e01c45f1c6390afe17141524b8786aa0d4431c8b8194b60be45504b51830e111c1918327060619642738b5118b606cc5cd4b5186aa0d5c2b58241002a0d4c13a854d0c7218323b0c077025a0d541ab856b0482005c00a800b1fca090c12c8353181e2dcc670802f0596321410a871d0eae11dc31c8145030e0b3465a8323064e0c0c32c8c530c1a1b6e2a6827480ef04b464e835506ae15ac120804d1fca090c12c8c4d00ee330c6078b7317ba00bc0b0916b00f61b6c38c82148dbf18e42bf41b7821e1d6203bc35506ae3f9412c856b0482005c00a804d0016090c62686df0aba00f403b8b5117c62f441ce82190e3e1b8403c80f117d901de01e855d04321c7c37a86e10eca06dc1bb8761026204d4086810f030e1d6403b8b688ec305848ad41b7888e115c2288759036e05843b08b868eb30d4c1aa9021058a179469441b7807a157410c871f0dc2115c3ac8451088e1d848ac8077036e0b3a3b0cb81059e0b5433f8c3480ef456403b80e501811d666798b87073a44fa36fc35506ae3f9412c8243189a30545ab8bc7185a0e740188161227e1b7c31a86e70262111c22b84511852308c31c90210bc644c2373c10d021e30148108c22825b32741aa83570ad6090400a804d00163f941218259189a1b9c09685590eb230545ab8bc7073a00c40b0845b227e1d841bb47598ab217cc01e82190e3e1d943ac8ced02c22f8c1ce8377089e2fcc81082d48eb3156401e82190e3e1b8437a875901ca01dc5a8845b026204340878b6920422e023acc559007a086438f86e10dea1d64676cb5108b645723acc07b22b20e740608be3030e116c09a412d981e2dcc6348bdd0ab600bc0b082190e3e1bd4370807701ca03ac5d280c1030e1ee40968cd5021a408464246e7993a0d541ab856b04820054026800b1fca090c12c8c4d0eb2330c6078b7318d2156c01782190e3e1b843738ced00f245ae1cf8cce99db03940758ba503660302373c55b16e600bc10c871d0eae1ed438f86e1002e0054026800b19b61b9c676807701ca03040c3916a99db336c2ad8ced22da45ae0d8916b1969) (ReplayFast.packedGroup 6 0x434099819108de118c69285dd05660ac4181832118b6023452543078aba00f45e98c8304361c7c37a830703220d221c0c3210bf5097e066809300a6025416a855d007a09f412f434988de3242183c4470266043c2318c8e84c71364111425f80ee2e7c5c78ba1021a0b7412382190e2e042415885dd08c62ee2066c09300a602545d2827d190a01dc5ee80cd021a00e465a825f043614dc29c876118a60c0c88282b3043e1cec396826284bf32d46428bdd021a00e4223871f0dea04cc0c88cdb08de0b5a066c0770692043401c853b19c2033465a8215021a111c38b871f02121bd415881330bba064466a846719b5033601c810d00ee0e0406640938126097c183453b8ab6175c10c82b1044b042438b40cd819a1c5c10c85390a6a0ac43928224819b1c8c08480cc870309dc5a8430784fa2e9212fc09300a609f45c78095173e097c13c8b9a84bf097c5d0807706aa0d4416e8a5c84bf04342ae803d08a2115c22d8bb9177a2f0c2f18ba100ee0b7412382190e2e1c8c084876905620ab42a0853f044a08a412f804d00ae2ea42438393087a0f6425384b106ce2eb2111c11104450aae2ae803d0435088e2ee8426844301dc10c824518cd08261818b9b021a0d8c1aa835706a206441908bbd0cf6299c52582ab011b01dc104835306ae088c11087150d96161c0468274812702541674053812a2e4c0298c05181a01dc1a9835706a21d846008c0306060e02029c27d17250026104809300a600220f2c1190289033e2b48896819b089429f82b0812b408404a8c0f1726308c0668c2d05960b245e38c0d08a21d8460080cf180601dc1a9835706a20a0c51e8a4513820c843058a4a819f1d8460081d703be06f403b835706a2300c141846f1489033604a8b93019a1d8460040cd812a408461185d5019a2e4c607844f019e45245e3835306aa0b14085801703ca17ec2fc86ab007601dc34e81df06ae0d441838c43094e130c21384c90f121bdc099813103da41146018381850628f2183cc19077630720f2c44f0baa0d8c03b82090f7e1ed439487830712109c24084a7060e3e9460c81e50e6d0c1e03b82090b0e15142a183970ac63052067d0211846113c2ea854d17c6300406783810bf61efc3c18427094e3e9460c80970b120c1a1c0d0211846113c2a68be318020afc2a98077180609f41418c0d0cb630a41c080971832310c1a9835706a228f4522832109ee27021c0c07705060d8c109820906a60d5c1a88a3d064227040d980b9017e2f1c013803b0266013436586f0819f408400386e7178e302c2a68be31802308c22785d5070217e40678c0287031f1439a87bf008a2f8c60080770d3a077c18385891832027c62184c3036603040728c03064f092c5b843078e522f8c600807704ca07961418c02836f1c8c11340cd812a03342ac8c0e819b0254810835306aa303c61685e5058a0b2c0858c23178e114401d85390a7601dc104835306aa17941628017059230345c987611802033437887830712109c24084a71886306404b86cb00ae447460a40cd826606445c38c28812b408403b80950a7215742ad8cd519c20b2416585e5192e32d45ee8247007206dc88287170e3e1e0c37a80cd088e113461a8cda819b0e2409984810322336c31c846f09410256810807706a60d540668381007a07941938bb9171e043c2288095178617941628ba1001e005c12382190e3e1bd4098816101062d3a04ac381019a07941938b8f20422ee4228810f167200f41a9835506a217542e98219012a1c7c38e86f50f6a04c409985f90bf607b418345d380ee09145ce4327864e2d8c3138b410ba640845b481b7007a0d4c1aa82190e3e1bd40988133030e1d5c54382c50bca2e240b08cae968300f4810835306aa116c5a082190e3e1c7437a87b50bf21744162810b1f261d5a5a0c03d00ee0824122824716821e625b4c4510c7234a25b1d02116c6111c228845708b634a469285e506492d8e5b485f316c62f561a082d896c701dc10e835306aa2d8a5b4c5d3007a01dc10e835306aa06dc10c871f0dea04cc0c38b638eae0b142a38b63150f00fc61e4757801e007406045d3950e01da193cbd504fa0b6403b8247007a086438e875706a60d542f282c5001e007431c8bd90182075c0ef8187037a0c9c23786590c1907961c080cd16d207945c78077048e039401e82190e361ccc5e88b710ec22f3a0f2cb69070203348108bf30ba60794223845108ae34a469285e5186b18e419241e580ee00f412382190e3e1c6c399876503ca0dda0dbc10b036d079603b824703ca039403b854d0bca2f8c68f8c7d18be102c14182a283cb30d431c835306aa0b140129021042607943508c510ad2124c6264c518aae167c2bf4c4d8d2e075c25184a108de14ca183c2f9060e0c8452b4c3584fa453a2e9c5f317950c1e2f99021054e0d4c1aa835105f2295c52e816d08fe13240cd87010e9e0c1c87985d30bf52fce0f381d702092da61c080cd16d22f5401e9021168a32a40878451012a32bc2f282c90432325438f86f5026606446568b878cf618e4237860c812b025410c4b6980ee09146324b4198ee2d0404a4381819a2e945ee8b6907010d261228c68812b1754229810f06d201dc10483490e2e1c7c38e87830dea1ed41c484271f1a04c42fc85fb0c1e053c31f84db02de)) (q (ReplayFast.packedGroup 6 0x44ca0dbc1b70e2d395600b80829b533da407a46e18ac61b826cfcef31b120e7477d41c58e621c6410c419f82de42c4864419d833a07140cf4d9b894a128c22f849286170c2c16a4d4b84ae092c6a54d9180b6124a6b9c069047935ae54f8aad07fe2b1a6abcd591aae399a6aec067091e0e5a6adc611029a3df26a6c6b303ea14aa395ce531a9a3542113c72b044d34a610281e88eff003469443a387461dfa6abc39d1cd535361ce8e549a8f406c2954d458c2218ba6a1c05f1fcd350606b828e9a7b1e943db85c69a5300540414d0d83f206e267bc5d70f8533ce02f83948ef3083c3bc42098bba0822676d10b214d33862dd90fc8e0b07d438242c18aa60b02003c095000d336e0f890ea99ab15947f54bc783ee2f1a663c035043132f601c821899770d3c8964caf81a24212654c32f20d9328e0b9905c992b1acc3e44c2d84b230b2647c6c71f512f8e0ab8be2905718944154c838c3a4422640c32121e50cc6232912082970cc40a54c6d83fa432a633c1fd2131317e0f890708e6f082c39b41c386a2070a3ccc2070f3111ae235910c98b703647a24c518a363d8a626c1d103ba041261fc89107ee222a61ec87d115e0c8441d4c3989620ee261ac05f1fd130b631c9000985315942b386a685c718441714c2389e6427a60cc42521860f8a60ac17b0985303603a82f521ad30162a4857e9803019c1c94bf98ada0e525f3c06303d1258e204840d0816258a5f1c23105e10f7e065840507bd001e0038ba497b3147c06c81e89057118c86d4829905220ac2ab4bd38b72155a5e7c53303a20754262869b0e4d2f1e14d80c908363e747e24bc38bca18325dec0a7096e0ee25dcc51b21752eb61008104975305ac0ee902e974707c40cd4b9b8bae0ac25ccc31f037103e614e80f8969f147428f8b4e971f114c2fc4b89a22608625c3c03d22751b8e371876c970b013c87c4b718366146428d8b6988e214122e9c4670ba51f762ea85f88f2b013c3ee44858abe1e542428b5188e20d8a44bc5dd05ba0ac2242c79517d602ac0ec81e1112e06e45a8846d0909225e44b8b5187862f8244bc5190a3611b428247958f2a225c23a8362912f225c1e68b5096c742b40b24b51878a33325a7cc3f0732331a5a0c05d010d225e685836308ea0f0c66f47ad8a321474251479b80923db23cacbf9078a2faa3c7c3630a32147430484a28edf146c28f83b48eb7146428e875588da127a1b1c5190313147424f40098bae1bdc2ac8363075604342fd85f903da05bc0c482b30562136c2568321029a1e543cd87450eaa1c3c86e800920d11cee17d8f828e6b147428f83868da71b4c3b1472d8a32146c5cc472588da0de238ac68508491bc631384a28dcf147428d859a8bb708cc2ab45d38bc63fd22cdc3711f71157e28d851f0a83163c1d944858a32146c3408502870f017c1c9425f8caa061418d418ba0f242220c4c5db0c820aca080c069206d01560e8810080870de42cd825f00aa010c0248d3d021e17542238029001a062c6ab83b9094e109c3c486f70311062e02186e683133e340c785d280ab00a42af859b0ab60de422383870a82081c2ea804306d21e643dc87170e3e1c743c186f50f6a109c1c48f8d0bf617e4289814f031606240c786ab0c7e183c33187df0fc21e3c3ad8485095e024436a8055039e11b45c246e180ae089a1c3c55f0b36156c12f85d506f2111c02180490052003410d87170f06109c25383b91a8612a41c3458798721e222afc3790092010c087846d1a8e0f2c6a2425f86f2010c024858f04be043c6a183c5070f11b46a3425f86f2166c2c785d5088e010c02480290016097c69e8d43040e156c048876f0a8a161c1b487830f5a1b2c1c48481070e157a12fc59b06f2010c39286f104be1bc42ad80430e4a161c2ea844700520da43c4871507121b841c391250f311b86005854509020e5c2c780431b2e0f1437046f18086163c3784725840e082c2c88d4c8de3355c373c3c50ba51b862368d9a8ba711b46ad459b8086174c6cf8d5d040e01246a4810f06f2111c0148011001a0dac1b4858f0772129c3708783084e14e42e885410aae364413c8d73011e166c36546e186f2010c0248d49021e00a437884470dc204ca2e9c04306f20f142e946e1831e174e2368da88b3715ac2b48d6b00ae36722afc3971a81150e32484be8a8306347c3821a8693163c1db43078b360ee2133c4a504ce0abe35f86a6855b05ec2634267894a186424f4263840e1e2412fc7210f3108963c486f70261088631290da8413044415982250435001e0038b9e8127091410c4007800e0b345d14007807a157410d87170e520424049800717361c8c03b8ba105ba091c10482b10a7e17442ee82291772015c8908ba88413084403b8005022208a45dc855f06e2178c2c88556800f01dc18180cd055e0ab42a0800704cd033616e8ba0812711ac23e8bb9177a177408883c105660c0c370408d80a602540498447019a00f42ae825f05ae02345cf8b8f1746043410d87170e3e1c8408486f5026606441048bbd0566119c2ee8bb8811b0c1c2ae803d088e02345ec8221021a1c5c38f87830dea04cc223846308de32ec1318cbc811b00f42ae821b0e3e1bd438b87290e420c1c0468761179e0c0c7ea8be70d3a077c231846f0986310a046c60b02120d8c223835706a2) (ReplayFast.packedGroup 6 0x33de01b8cf6a0db0f2c1e68ec69c0341b470384551c0141b622c84571d99403e8368349003a3fb480751d993ba0fec4f251d78ade08ea8eac26922d1192e15a864a9a7b1ad469e842484130c0c1044fc786723f1a81ec2ab0aba00f481e4e119c1238542278e109abf09546af506f85b241bc16851d38ade08f20f2c46503c9392e725855b0aba3b32786d1d308b6114478651d39df2114c77a4fe3808a11a40f24ec38baa17ea6becd7d1d8e3b0c6bd4d7d9fc63b0c1cd8d7c9fc73f8c6c04ec3873e0e84761497d93220a644be51d1958e0a645234b5b8c162d6a50eca2307f628728d5c4090816237a56bc3f915ad410627d85329f27084c7c947c38076116c3e145f78baa17da6dbcdb5073a36da80dc5ef23553fae37282149fc70e747674eb39d623acc1ce8d7693e3102c1fb89f09c5f129482084a297c72f8c80d4e1f9e962bc23cece2f089e387a1a2cfe3068a035c1a1827f051a3fac3ce81049fd70d147f1834304fe09ac13490dd0b7e16dc081807d00fe3fac0128553058a44248e7c60705a145c630382d89fc70d147f1827b04b235027f7c6810cf60b627f1c3450b8243742df869f1f7a426c856834320b602dc13d8fe31a8208ac11691711fd60dc4012855309260b1424f860b05a10d162d1858b239e0d147ef80bd01a6040c13f8fef04e9473e34d86932302181c1a1905b05b20b44341847120df045c0a245c98d6a172278ccf190816103c54e4f19953e10245634f1583da41ba2edd10d02b63d8c87985da9e233c541e383bd1e213c5678c83bb1e2910be252842f094547361348179065e0c6a8e5c64102da06628e4c0ab04fd06660cc86629fd70d0c34d869f004e3fac30182bf05ae04642f847e998be1fa4833443382fe10ca844d08905b1471e218850ca38b0f0c7804ddf9b1a03ac6ef51b3a36624da8e1d04f20ce05b42728c5f0ea603bc3848ba28e0707dc38147ed83e21fb483351c187f21ffa381c0b30e0546fe6ec80eb1b1146f61d48deaa377084413f422980ae08a28dcc40520e9067e276819ea14b42943cf51b788e212928dac141038140c6275903093271aac4c951b391f60c8449051b189f61a0a8ced19d1231450e8a18ab4a35f07b447d51ad8b1616928b4c32d0635405e3e0865c9f273e4c01346a38d4a1a8c8b49017048136a66d4842492570fdc49551ab8246110a79dcd8d073a3be26d2cf2b1e760e746d2519da33a298a8d4c33506b542261969088a34f0a6c4e051a58d361a7c1969165856a459418c51a3959a0a6c5254f7d80ae3df28d0c03f0105467e49a88ef05f224628cec29b1471466e3578c18a333074429951978a1614ca4d0d197153d25fe498897f158d1b764c886dd11dd25fe14d8a4691e323c44d0829b12fd465e14d8a40a32b004400f80c09877002c61d5193868209fa8c8c341026e06e286dc69b0d3e436a152c71b0e660a928c7c6ab1595449606c8fde9fdf0d0c13f9125189a463c7f74fad89ca3eb28c7c21304de0aec7af518d8c060ae41684f938d4a1a8c08d8f92a31708048c4c0d9020945de0529176a30f084c08f8f5ea24b0db4892518593aa2a0c1908acaa307118c26151818d4a1a6c351869f1f1e4422219c433098d44961b7912522ff03641f74433898a10cc286517d85061b828bdc05122f300bc7cc4f97805e3e5c10a516980ca45a25f1c1f103ea25a215bcbe3056d45de2ca8274a2eb07e405e80fea2e715b41c8517180d22fe2160cbe3058145be44783f7112542b60e990aca037263c0f689d49ad735ac207901a886b1a6c34f85530be210d401351258a9244928b4c6a50d361a8c3499168a2db164c1db409b813602640f4516b80c60e528b4cff30481426e0e8909aa2cb076c17750d3a1a62aac1fb8a9ca2bf00740a2515d954a0fdc54b515ba1a622928acd10d10e1455e1948fca9fff074c7ff514586723f2a381c4e30e0518be8a2862ea293138c3f24d4585f23512861cd6904a638f2295c3ff0706430c295513f8aca1602861d0c320ad418e06883ff20c544ee107825aa27310dc2f851338a8e15342e15131866e3f2a84bc2bd212d44be17782ed02ae08f2856c1e3020d3ffe0f181049a8b07d48568fff0d663512896c1d106b944ae09583751c3544962a785c2a2430ad418c510d841e084c17651098aca15fa5e9c5bd17a5441635585f50c5943f602281448e731ce4115879ca1f30ce41ad50f385720bba875c03f010d4376108820f1a81148e35784e10a45423e8478caea1b7131c0ed8492981b053460650d781a2418e0a8906283331c2c0cc50d387f2102454a4fad9f5a441a831c3830c26418a865c45f098d41062308492a03b410480e50bb89f240e2858d1450c5942b6359852aa0ff056c1794ea9866e41fa74ccea905063a62853c4e3016637c2241c151090542660fa81f31219422616282d49f7310547dc50858a6607442615063a0c60f8a83dc3c11bc941e62018fb983ea3ee21d2c375074941c60ed82f285c70534171506d898a12fc0bf8feca0d31f043e5505d8d6a14aa81bc4f1098905660ac8240a05f04540ae501b953a10045554ff58c220be43174fb98d6a34f42954f93823e07a27c3c0d90136027c5ec8d5d07dd3dfe86984a49efb158c1c54f6982d23dfc3164f6382b60bc2735ce6b0dc13d6635887c89e8b00f410c4e6b8e46)))) (q (q (ReplayFast.packedGroup 6 0x2cfc5a5850f104e03945324b3f8a2212346848cef073622e2532c5b510ee343c35348279696209a3b0cd2b075e08242c78267096a12c43b0845b089e2fd45a58a6515270f245dd4a658a1e14440d980450a1a168c5898a648ec3099c1b983c91a5e14441a98b390ec2025459f8b43152609f41818b469a5f0dbc2c784b50a222324684850f1f1e2c86590840b15bd34ae104858f04ce12d4258836f0a2e143c28883b71f5e007c1e48b39177634242278f8f0b4a13d42788b009a5317c42ab46d99852155a133c4b50962163c1b782090a1e1b6422387251692335c2298bdf04ce14b424c84f3240e1f241db85b50d4e3424466c011004605123e4c00d22bd099e13387c904ce12c43928b49096a163c1b7850f0a220ebc58988cd14c92c4e8d588b894cb0dbc6848f67092615a41f28f770afd23365a482090a1e00440148c110ab6169433b92071852189c8898f848f93145c2888f4b1625099e36c8447096a163c1bc87c91692143c2da82668f932d241b785170a1e144445f8d091f1d1b6625a858f06de145c28785110db21f242368b49119a22fc56a8d091f1e477a466c4b50db21f2427a858f0b4a0dbc2c784b5096e1b643e4846d0a22299445c8d09169213dc24b850f0b6a2334353887701ca343e363848f07ce34a2684c5670c3a155a532c4b50db21f2427a858f081a1694466c4b50db21f242368b490b1e0dbc413c5cf104d21de9098d9a904f16d4287851118521a9c30e848d0aae316c40447c98a2e143c2888b01094a18641bc8adf1692102c31d86a70b6a2c8236cc4b50962163c104850f092a14b424c83791692335c9038c291716160c3c482430db22d241b7850f0d0e3e3c635861d0c4a12342ab8a6510ee3314466882718aa45f43e44d03890e117c2588c390a9a10f267ccbd307da0fcc04f80e1004d2fa62c78556975f11841bc4b3d975e2cf46154baf8b1e22c459e8c2486cf116c5d78d091a063f8c5f440978a2e144c04b858906cd338e2da83f09983121c6934cb1802e0512649c3e722d531fe13e8cb68663112c22c8cd706622f7a630c4691ff530be2278b8a97fb043416e8b9a978b113c1bb90031717144c28a85d508412d363cc8bdf169a3f045ba4b4d807e11c40d98145010e090c10b426384c630d239ec09f004d08261048c6119c508261048b4d0a1e0e841cd83c9078e0eec5c58cf9178a34bc68785691a860f943a3858f1886123425a86a71f1e19dc2d2420984122ff4289851518c2338c01d83c9078e0eec5e28d2f1a1e163c4588d2b021e1144211873d0ec630bc1bb4c6186f2011c2368bc5079634ba04cc099013e1c9a617c55d185d30d62898515021e108a104c20919c630d43cd4c4f8232009a61ac20908ea338a104cc2f0aba30d45c5922d041233e402883c9078e0eec5e28d2f1a1e31fc02281b3013e094c7cc4209985e30d45c5922f189e01a41b6820f007a15741e483c707762f146978d0f008a027c6218027096209f413d81171a5633046308209192530d661a83c9178930d663f8041169a143c918839b19f230d41b6805f1a8615a46ae874704b2020c06c8d73189e3d1c65880fd1f0e29e408a81e918c23d7c8c3828310be0b746495231808230bc5a6850f078e0eec6978d0f0366163c04f8faf0182036407e8115028a111c81e522f98fe157491680f10f2948b61d0901f19c5024e2ee82b080f31574049402b805601e27ccc02f018203947cc522b8d6a1092914d1350e4d489e2cf85568e7707cc037873a860f02a4183457580d215d2912c5770aad488e36285b50a6607541f94f499e9209022bac575072942be0b69067215e440a88bc55b222d444e889821aa18f05b486390668bcf17ac2f386a6a443187435385eb0925487e1a48f7301b60a4a150cfe70ad245ac0348f7a838b0714150521d8ad608fa90dc5e10bbe1a9a90cc137027a4032905d02b04f6482a30bc6170c2a155a90bc5a10aad48563618f9aa427078c1f95211803e0ee2907c6491f492e866528ba10792325a906c1bb01560232905c0d71759480e9018a16a287450c49652098ae21a9a903cc290afd48168fd8584934326844944f3b9e763bfa901ca01053624228b9c101052a17048b95201a216009c806805d052947fe0088019010947f67638ed708ae380a8fdc25b0ad615fa8fcc5470afd38162a3916a9c0338047658edf08b638128c8c08500b2017c1f94063872e018c3934d0d83aa077405e8d0d232204f487a51f78b2e0eca8facfc3081e257a8f9c5770c8904d62ae8451021e1bca097c135000604ba8f8c5690b01446688c8214a3df159436f4a7d939a29f41908aaea3a726dc50d8321140d474614691d2a35f474450a4fe383663f8a820c6bb2081463e359918ea1f307cc8d750378c9240da879c6bd21f142ee30f90f285c70be417150978caa425a82bc5af20ad3d8e32490ba9ae718947b14c838aea35ca0aac15519053dd61b78f74829305340a44345868a47b26c8c05f1b210bde5058aa105ee296a8f6c5cd227d47ae1e683c71bb1021e0078017010d47a61e383bd1d89479e511840f144147960088019010d2fe602f8bf89d7f0eec75f51e394162a7c14c8a40a3c3102c59051df881610241fb8b12a3bb15b41f28cf2a3a701748e951db878237aa8ecc4d909c62c724f8c9f123b136e66dd83bb1b71) (q (ReplayFast.packedGroup 6 0x18bc5688add116a22dc54b84f106a210e41f6848d071a1e62317c495066214b431780a30cb60d44289840b081a1efc2da843909e22c7a3dfc4950a26143c1f683f106da12341c6894d10021e6635386d98c9a19442ab465b8a2e103486789448c5f125428b8aa501461254198879909e2103421c83f1125910e62da91ac8663125424c90b9152e028c28b840b081a1b64317853321fe07544a882638b6a1c9a051c0a30662098c24a90b9093210e43cc8a970a2e143c205840d0cb61b664a291011605196e1b78b37075a18bc29990ff03a2075c40089510db215e47d584c28c5f1a4c36289510afe0364282443981460cc41318495093242e41bc836f0412145c289850f167210e432d85f50c5e26744cb89a310460eb435d86491a1214cc8c081d70d4d18be1b785170a2618bc17d82f915362a5452d87bf141510e610480a30662098c24a837916720dbc205840d06ea33745ef844b0796335c21c84870232163c621827d008a3dd47d7843701b2488c4078cf88cb712541bc84990a2e144c5768ad9075a196c29986c50d76169232dc51709322b642898aed075a22ec28781d70a6207f436c89e70cb62c223dfc3ad15fd196e22784551a4d098e19880a30412143c2888263078e0f2c21c809f008e2d242c78c430692196c2438489097642347c785a504fa1a0c7ba8c6b0d7a03644bf465b99ae112c5c587830f7e304463f85878ab6112c32d8ec288732e9c1bd83790052111c2308b951776156c2c38b8a84c7028c1048439203e2fdc1bc844708c230ac1318d268873028c1048cdd07922efc56982090ab2028c1988d27198210e467a804507362fdc22d8b3c95a7113c5c587890e4230ac01e875c8873163c7d78c4306de14442438439086e423467c827b041e219c24ecc5d18960a0c63d43319722144428a8bc516322b4c2898b23075a233c051836f0412143c24e8ae5096e0de430b837507ca33745a4863b167e0cc25e2cad30a26144428a8b9116460eb446780a306de2b9425b840d12b2422c2a38fa30e8e426a5c8c0a30a2a42e454c8ad3014642e428a840b081a2e4487f892e9723144c28a86c50d762c945a3c3ad0b492cfe32686a6961313a466e4ad38146251e28b851515a614542888517160e102c2068b092202251a59dc5150a22145c58386c121fe2b4c20689468db30dbc25d84370db12ce622d845919b92cde2c285830ad2488a57fc6250bb518be34581c9039a1a1c3174799892a099e2898ab080eb01d4133448f81b20fca133c2fb0f31028e05185170a26145413384b7091e2c14571840b081a2c9462d8956896f145c28a8511160e2b94205840d164e316c4ac448f896e12c413380a30412145c287851509de14bc2788379091e2bf45698b0d08160dd42fa8b091692331466b8b0b073e114c2be8b7517be3e2c7f4448f8146099c2778209096a14b427883ad091e16d42d2482795b6102c58d448f8a1e14541f981e701b21a9c31982af075e103457485f515cd0ebe4ae85f512b50abe56d840d1295099e051836f0a2e14542888267096212d41d78827160e2b941f2848f055e21de2058b26855f145428888cf0a1e128c30b82ae891f08242b487250e8e123a413c4b70962028c104850f09de14bc1bc83b307ce15a46ae874703d2123e5a4882700622cda1d9c56907210ebe2a283ad0721099e05185130a2a2b8c20689570b1e14542898517160a0f9c2888b231f4a2eb2051c36f0a26143c288858f04ce0ebc43b83b30772003400f80a306f62d246848aff07e6123c2978aeb08161034596895f03f23e3c336850895ff144c28785110d261a6c2da920709322a4e5758a6588162cb243bc2670b1e141a282c56907e50ebe133858f0a0a0ebc283c0a707711416133836f0412145c289850f0a22074c0ea81d70a5e235c58785050ec20fcc246838d10ee2c7422d844f17ea06ac28348778a22099c297851303aa145c58781d30a0a1d841f98aeb07420e34246858f06de125c4d88b2f0b061e6417c85db14e91e6634581c9039a1a1c7c045078a0e3efc25247618d3e0f94249450584ce145c28985110a5e2c3c0ea848708be0fcc2da8b2d0a06141420981f923e90ebe133858f07660ebc243876103ce1a941f94761875e122c2c7850f03d2028c61c43af84ce163c10485130a1e0ebc2388fa507662a4c22783c915ba2ce41cd8bab091f123c1f381e8875f0824133858f075d124628b85130a222c3c24a8afe875f3e941dc80a315260f242ac850f17222ce401d81e9178a123c1cd8baa84cf163c25884b5096e099c69583af0ec21254297852d093213cc1b782090a1e12444668d090f3200a40208827240e16d435348278ab22d2c59b83a117891e664668d091ece051424981170ad234a2248c2090ab20dcc1b7850f07921e64413845b00760ddc206808d240e16d435384911a122f6440048278a1e2cec43b92068f331d7c3c18799185e2fd23ccc7670e421d7c3c1845b17161e6461247619a56163c13384b506de1d8423884f709ea169441388779676143c1e48b911f1e12346848c5b2329209e2c78267041234ac3b0847109ea209c2d284f70ab20dcc25a803b178a0f241cd83a110ee316c5d58a8716f521de046848d0a1e3e3a413c76109ee125c6958267096e12d4258858f06de2cfc413857f221215a443b482786de) (ReplayFast.packedGroup 6 0xe3443b489791ae0dbc5e9416980ea22dc2ff85110d0e07340e485130d121a2c03a88bb0a1e05a444b87438e86486a44bc5130b6a1bfe2058b3282d3144434381cd0392144c344868b00ea22ec2f184470be6143c0b484a50e86486c2da83e504421bfc858840b13651bfe37f82f914be29dc8678419123d1d0e2f185e50ba2144c28a807716962d0c08884290f122d143a0889682d3144434381cd0392144c344868b00ea22ec2f2854d088e12940b48fa523161d0a37fc98d219e070c47b8419136505a62238513025605a417c8f9114be3e6c4e4416980ea17cc34581c9039a1a1c31687d30dfe05a41d08379193122ee2f2854d0be62bac24c899d15da22e4858862d024e04ac3e589e10f82180c0fe8aef1f4a3d6c2738b990cc122de39385b5116d22e617c8f9114d122de8f7807490ef0dbc5f448238db21a9c393861d075a155a0bfc17f004d0f9e0ee83e7098d202690885568e87103447b4331881a2582051d111020501d605183310a2e144c2888075161e2bac3a187998bb61c9a3a1c51100ea0cc42898517161e2bac2da8a64896f0fb41f7869f0867078c249420983ba131a03ac20901460cc421987430b6a0dc42888075096e2c4c3cc4075866210cc03a8447186d1d0e28a85110e4e0fb406c8487086f25642068ae4886710cc10483310146144421b862f06da1d0c393877303ba238c400c649098d1d0e10480a3066210cc21b862f071e0db4288869b0b6a131c0c1817f0e8622e45788027082644fc82d893c8e87028c34d82ad04120d9c2da8075088e0cc4286834512c510de28a851116522b9432484c703ba102c39385b5164d10ce03a84470662127c051843706620824288862f06da10cc393877301b21efa219c33100ea08240518433086e1a6c156844717fd10de051833100ea0824223851106e2127c243843707da45fc2da843997a622e4404841911bd10ce2238367186e0ebe1f683ef0d36428a1b3c4bf09821a6c859420980ea0cc405182090a2e14542888b07117e23041d78b170bea2c5430c8367086612fc26086d903b62002219c2090a2a144428b8331160e01d41d78b170bea2c541b389a9014610dc28b851120662a4456a88c1117e10cc4f790390ca248948ef443389d61d0a1b3c5170a220cc428a8b07041201d41d78b170bea2c5421c84370966208c28883310a2e14545838ad50c32230445f80750146082428791df06ce1afc219474382561d0a411c075088e0de2407c18520a91d0e0e48687098b0c848e544398a220cc428b820900ea0ebc58b85f5162a2b5446088bf088e028c28691df055a15dc36c43af866201d405182091ec619241d78439098e1c940bf85110a2e27bc22389a906ce04ac6658bdf077e05140228ba68873145c288833100ea192428a8b07091210dc28b8511118222fc223850f15aa0de48ef83750d7210ce2d88b490d4d0ebe32484bf098a077c28a85110a2e2c1c21b84890c92230445f850f1efe18ec66a86a680eb0cc405185170a2a144403a8439075e2c1c5808b17085613d42a143af875e10e419880a30a221d0c24b84328e87232456f88cb0ee616d48f0443381460cc421c80750a2212947bf84330e4e0fb40ee836d09821dcc27a88e28867143c21944398662028c28b85130a1e14542888b23161e2c7424b8aeb0e861c9c219c6930d361a942da920680eb0cc405185170a2614441d78433161e2c74575849713622cbc03a8a310e860fbc24384388e8714442898517161e176e0ea80d912be10645968c8f158110e6288851311ae145c58788d90d0e0fbc393848d0d3616e45e985db0be229d41538ff50e860b8a219c0a306620ebc32c85170a2210e445f8ad5160223042158433098212fc0ed86990db220062b48492886714441988517092e2c544d48075144e10ac46088bf014613dc8ef8f4d0af21b64263843303063d7c84d443981460cc41d7851108721c9c1f680d906da1dcc3dfc8b9081a202221cc65908711e6621b8bd2875f145428883310146145c5838ae5075e1c9c06c840d12b10ebe28a85110a2e2c1c2da88768663028c28b851506620ebc24d879910021efc57e8adb08160abc6718b1a9003196c28b851515d22c34205840d1656338c4ae47bf8f320cc405185170a2a1efc0e881d50a5e080c262869b0e4e2a9a3dfc3310146145c28a87bf13362694205840d135e338c47a47bf81460cc41d786c10f3231b4299880f099220043df831f06b9203e28b851513be27ac205840d13f2338c48048018f32132419880a30a2e14543df831f06422a0444d8a99154e227484b840d17a60fc449747bf82561a240e581c90d0e06623ccc33101461efa32dc6bb0f310ebe19880a30a2e145432d87bf09e213bc1d78afd055e10e41f843af900208242fa83ae9003145c28a8b0b15ce10e420683f112b50ebe10485170a2a2ba4586840d08720fc41d747bf8a26145457185150a26145c582840b081a2c9467189568cb70cc428985150cb62b8c205840d164a44044ab465b8146196c85b8bce8cb7251c198c331092a0de432d479989e2466481b465b8146082432d8367878e113c1e483bb06cd196e051820919960efc1de8ba70cb633723b9c3ed0e4e121c1c681dd0db2131a32dc27b182231542ad80970ee62d32317d0db07d90cc624a80a30a2e144c28783310a5a))) (q (q (ReplayFast.packedGroup 6 0x2b44206894483070d7c0e6417f830605fa164c03f0e7907360e685150a22145c0458b0700ea121c164846f092e26a428b85130a222c3c87b857515aa230445f8d430ad21b642bf84c3097e426c150894914aa44d40388b6116ba0a0c5b242c980ea0abe31c84a4839b1444045851715aa145458380750be61a2c0e481cd0d0e26a41648b15094a11cc41588bb07de29c2133ccbf196e115c5ed408b80ea022c1f3838d06ce1a4c347851104ce118c23782af21ee130c60a836f075a077433885a50d8e0fa445b88a30aad0fa628883e701161b1c8c2851513ee10e4594426780ea022c31b836704ce1ae4306426780ea022c133838d011601d485b86711edd0f9e1c6808b0d8a1aec2968b47216d0ebe0ff8358871b144c288838d15d60e3404585130a2229943638ac0871b022c28985150d8a1e2c04586bb071a189c1b38075092a18321c6c38d011601d428985110c6e2cba1c6c08b0d82144c36286fe86cf022c1b3838d0d921b142898ac308162a6a1c6c38d06cf022c03a83670c6e12921c6c08b0d1e1a4c03a85e3055e1b1435d8f6e86cf181403a42af87da0f9c39342678c6e14b4252416988660fca045c075055e11bc03a8267011605a428883670b6a2c821b3c5e50a1e144490d835500ee2d0c53982dd1689099e1578267011605a403a851106ce0e3423788c917a61dcc1d685570c42232c45b438d86e20dbc1b6862e86cf0abc045816900ea144c288846f16390abe133808b02d201d42898511055e2c7446b83af06ce0e34302887686cf144c0b4851101160abc58e80750c0a022c15785130a22235c46c8bd306ce0fca1d7c08b055e144c0b48511163a01d4302808b055e144428988d711b22f4c28882af0116144c3cc8aea86cf176c57542af84ce0abc1b38487075d0abe133808b055e07741f488cb0d32122426142af84ce022c03a8511116e0abc2f0864910ee08441078b130f7e238c81588671fbe210c276849c855f143c03a8267085622dc04581690a2221dc15788c88857178c26181db03be1d8490d42af84ce143c21584c303b6077c3b086a7091a0fca133c08b02d201d428985150a222c8c46888cf1632099c1578b290c0219245e990b5075a155c28285110a2a022c0b48b1900ea0abc59485131646099c32481dd23050abe13381690116144428a8b190a262c8c15789f702f6050421b8341037910de288851503f210da157c2670116144428a82af087310e42768cbe8873145428883351579099e04585110a2a099c157c31f06b62af2133c075011605a428885151632144c59184f509ee099c30289f7165211e426488cf0be61a240e581c90d0e19843f087092206066c4ac83c9077e316c665856910ed099e04585150a2210e2045c075011611bc13381690a2a209c13381690a2a0abc4a580d90402316c2b48747020d0abe28a816904ce0394157426784ce103424c8075011611bc0b4851315ba13c43a14267811601d423781690a261f4c4a690cf04cd1f4e04584f109321d0e03a860d0a1e45342da8742811705a487f90b901161254496853303aa022c45b849503ae074485c81690a26143c55890bf081a22d42098ae10b6a208a045d0b90a26145455d90ff011642e428a892e811714cc0e8816921fe07f43e98515055e02cc206807503921a1c28a8463011643dc57490e715111f4e28a8901081a277a3c5cb2508162b8a314c8b9063e3f2a25bc5e10bc6305221cc439164d11760c28655063110e62058ae482d305a403a84470c7212821f5c64909e21a9c0eb8532866315a43a342c98c7201d20b4c51302d2036421c82c907d612641988aec87d7144c288895f081a2baa164c5110a2610e41648aeb087205a416485130a22176a164c44706f20fac0b481d50a661324313843901c203640f180750be61a2c34386290fa61e2c16488bb08ba0e6c5bd8c2d234235cc5d58c9f18de3ea4077919e88bb17cc22e8b75083a020c24984b70022177c310887691770e841cf8cc4859301d42f9868b0a2607240e68687133a0b24858812b13c23e6c54d43eb82d20754299862703ce111c03a850f07d6486c192443982d2079c0ea844700ea143c21c921b11b6126445d48db82d210e44658489087205a446586190d32079c28780752436077422383250985232e06c81e703c6143c35388cb06da0e3428887bf0db1232e24984bb07d910e60b480d903c601d434f83eb09260dc42f188cb093210e2465c69f02d2078c1f5849300ea178c1b883e901b207742238439206e183221cc5b50a2210e23e5c5550c190fbe17c8f6882d301d431c8447094a111c03a850f093205a43e5844707de01d245cc4eb215640c20b4c169093213c429981d10116121c46583f2912f24a42098a9e8f971d0c30643ef8b6a45320b4c8b70a2605a444b872707de16e42da836d117212643e586ff8dfe2bb23e5c4990a261f2c20588db0aad1f2e03a85130f96267245cc5b50a26144454947cb8f960b2645c8a9b04060b241ae47cb8a262bb403a85f30d161a240e481cd0d0e42c4316812b0f9627843e081fd1f8614cc57784c90cb922de2de838d07e5225e0b4889711960fcc1c688b6919716d488448b787e6123445b844702d2225c03a850f11961a9c2cb836f1011232e0eb88bb864a14ca45bc44702d2129444bc5130a22126446b889707e6) (ReplayFast.packedGroup 6 0x26341ef417192c2224c3fd80cb07fa07dc4cd84c90e2a02b4450836f06e202cc41e8f6309ee0ab445988990c7a1abc21287a10f8202c61b78371079e19742278f3c815b266c26487fb03ee14844b0889307fa052c06587ef06c2129c1d4871507a60f3c05680b10b4622cc28186af099e18fc223879f0f4218dc3bd87910f8205c41ef83e1095619742b085ad0baa156438987650daa0e141bb47158eea1dac3bd87a50e2a0f824cdc9611336224a4cec25d0fd1266e3fd83fd0042004c1b790ef1142256441e80c1214d265e15a82d08cb709a413f414b91521fec4b088930b52101c32d88a50d6a265c113896111260dc4628814b114221fc26681c6932f1ad43fd81f70b52101c065802106d6004c41e80c109c602cc6d48c191bca26361ce888e8cb71fec44988a9080e089c3fd802100260dbc7e1865b107a030445080b32379262e279895892c317044b0498990fe18fc40788a092c30db41b780e307e925761b6836f0b6a0fd24adc5b507d925660bd90be8f0f038c3c3417582ea04dc0de479b86fe1e6c0dd495783f60cdc0de494d83ea264c7d082e292970cd42f049499ec242f2185c30b05b1251e4b191e6928b19dc33686a6925f1cd404449178532245a48fc34908f1245615a82f292030ad48b043a38746415a26ec4cd09c613744f948f789ce0dd479447358e6a1bba3a3c4e503e23ed230cc5710c321d1a47ad0cd076d238e1e683c31a0d208e27084dd145d1cd639a805f06da47c435f88e30ad2350c3a380d904c6163c87590cd23ca04140eb8823077112ee25d847e91c716d45fc458b8b16163435348df92e20a7447746e584d21b9246dc5bb0aae164414948d786820702467cf111e363c4c1e68de0919342f48b688c891970754349829291933dcc14844438bc6110a1d8c0dd076122fe14e8a0e9177291414c8ab49173291414b892c8f9f1f3c5248297126522de19b8fdc916b036406983b690ef36cc1e48e58908702e43e446018c02262a1d8c3b10e4d209e2ae8b868733320c7b090231f220e623e9c67b0b491efe06b829484c7036413144ad82de12b23ccc62520fd1e362cb84b507711e2e11f8fe500c20a4a3b9c5d5222d1d860b6832103351d662da838f07e512b60f884d12456418425645bd840203641f8917f020e16f43a3849923011d0e50d829d126d1cf628e90868e07151c2c146ff89c23ed2257d0810589071e1d4864302e6328c2578797038e1e041f046e5865a09fa365c321220d1b262ea810f20290c3618682c48d8f09648c082948d870104627468b869a0534387467f80ee2d5c1268c028cc3076c18c4637899a0ea4257c42520c212ba317c6c32351180619a8601135a18a6361835a8c030cd43008fcb13551806313852109491786363835a8bb7101462f45bf88221c0a2d9c6ad220d14f612382491aed14de6af8e7c8a6b3c3470840938222024a287c50f1fa639b2287c3bf07923992282c58f077112de2bd8556800f001c5c9449da05e07a2248c3c9078633f223cc4791ba637641dd8dd688f311e477983bf1de111e61e491c488d7152c2bf4439a03611ac1684433806a086c37280b4885715442d242278a9e16920dbc5450afd015e30d82ee809f31a4027842b04f62e94634835306ae10ac89a8cc9077e333a027cc6900ee303c122804f043a0d4c1ab835100ae314c2c8827b04ea2e9400a8035044e280410a81b722aa096a113c31f03ae0d5c1a88bdd1ffa06344e041b78e361ccc14f405780ee0c7c1a9835506ae097413f80ab012a32141818a3705ba325a027cc6900ee32d413c8c530856015c5b9804f049a09f45d28759044e303a02bcc69196a09e42158c5300ee09f45d28c0f00ae00d41228cc90e6e1ca438b821480af44dc607803522c601dc63481b700ae330c2198c96836f314c03b842b048a06da219d1370856333c219807706aa0d5c1a88a39122a0b740778095190910ce6a186a503ce10cc39344378ab60a1410c443380ee079c0eb835506ae0d4489b8105085602ac51c809505ba3212215c0770506314a1f7c6390b050fae2d790d68417082c04786ca87d3147428f83b2876b0fa41da804719bd0ed628f83e90a360fac1da8d0a87d70eec68e43e99782157c68583bf1a390f9e2ad8b891d850e36207922a84cb043c22985d5084d089e04781b7836e14dc29a822704c906de10c81b70e2e14f43948264836f06dc10c436782f607f427981bc83f313543eb41cd83a63ea20dfc7930f19060e1ab85bf0d4d022e0fc80bd037d01d628a86870392072c28985170d1201d42f9808b039a060c5828491134e0d9c4f68aa9217218a47e5867f16210d9e28b81830116144c0e691311551099e6868fde830707340c18267092a0f9a133c183071a073403a82671f8612dc30642678306073404580750a1e0fa435d86490cb614cc87f836f03a2130c2f183ef06f219f480783490b1e122400f809f0aae0d9c1f582670b6627c42748bf7031a2efa1f7c7c906910fa60c1838d039a01d48a6860d0d8a17842f1908487cf022c4a3438d839a022c24c8b3a830701d431c8075039a13bc28b808b09e613c41bc852d0a1e060c4ee89e906ea2d2430691812435060e28b808b0306262403a81cd09e213bc34381c90396145c34485f3011613cc0c1860d155e457445c831f212e29f21b3c08b0a2e)) (q (ReplayFast.packedGroup 6 0x435405688a10c920dbc1b884c703a201cc06b8345205a09ec08240ad8b4622a44b08893015a456c042883d114a134403985a90d6a071c060887e815b021441e896111260dac1b6836f01f222841d484d9029e3c9479a80ad111d053e4b0889301f222841d484fb113202c61b5836f111e45bc05840f989e20f42060c34520910216821807380e6021406080f912960abc0a788b7108e258441f840706be21146a2862f1091053e45b881681f303040398085055e132419e814f0d7a0ce407c873912c2252c255835c829f25841b6837107ba088439c894b079e211c42d88d3242a0cdc7cd806f029e239c7e586a905f623841f09018879f258426583cf107e22f442a92150e7623121e7c4cb079e22dc41a43cf83e601bc1e744cb8d521ab47cd884a895707cc0fd8203107e20d44228847019601bc1f086b5095610921eec8b710710f3e06584070b520a742e5433d8182205c45b807281f30cfc41c40c180e6021415780c1067a0f74195896106da0dc41af80f9118e222443d88e501960d2c0b682211296101446a88e90d6a1c1207cc33512c2132c19080f910ea1ce44a58ff910aa230c037829d1af103e6265816d06960d7c0f78517019646e443c83cf0e72252c36b885911c21ba4037840701f1132e1af832b03de2584440886f110a032c39c894b080a213c44390a918bd12ae14e8fa687bb0cf419582af03de13244b0836f06e20d340a6833506be0f742558881110a145c065840518be1e7c36b816b02de220c263868f235112ae0f784c912c212ac46086af209e149a255c16d029a0d340f7851701961b5c0e787010ea61d8483380ab04ba09fa1eec33503de231c44488e50a2e032c0b6868b0f563f142f088e8867b0abc4b0833d0196209219ec96107ba0cac15781ef09920cf4418881b103a1904190816d066a0d7c4a5835b105a20bc34890a51f890cf64b083dd06560cf40b6881c87bb145c412433d92c20cf43d5882510620d7c2ed882c867b0d340f7870f028e05442a9854f0a920db41b8882909261a448d440c18b46061c0108013018201cc19e8084879f0db41b8814d029e21e411088d0867b1af419e835d03a20cac8a282af099225841b6836f06e20f3c0598de91bd6372c33684c707ba230c44088c1053a12ac42a43dd83de0ea41ee88dd1a7a2362157c2af06be2032157c4c9116e1fc4265881106561fdc15784cf03e2168c86c8814899f25848e044cb899618bc40944cb8d6a132445b87f103e225843ff8403084a1e9c2d4851706da0dc419587f706960abc3d886110c1e1fd41108804855f0dbc1b8863d0c82190c40a88070d7a0cf489684c6810b01cc04282af191e17840ea827920490abe6028961099e0abc10190e0855f200c40887ff0ffa100440682af09be132c3f88959100d0abe1b583711e523d0422782af1e85133e40889610ffe1ff4200836d06de0dc424b8805070648543f890b91e723ccc79b880d095213944038543102902160398085067e3aa4113408580e6008400980c1010912ae0b6832b004a154c39c82c5099e0c7c25587e5024e0b3a267c16d03de2e8c32387a1084a12ae35491a887c3101420d88c287bf1a3c1ae408592c20dac1b7814b07a20cf47e583cf010a02cc6f5907b1be10f461b783710a850f3e20883fd11810e1632087468297252c113408586de20fc42290ef108101ce03985b7029501ce4b088930ff60dbc1b883fd00e621fc40788a1075202141e780b3107a0cbc32d408592c2224c0a58085114a01cc43f838506e20dbc40788a1075200841b5801306da030482384fd239a078c44c86990926227420f8f2306ea223a1e7c36f1bd50e161b8836f101e22841d487fb07fa0e146f58021002603042d182ad11650e1605580b3107a07f47f04073829601cc1b0c5a3116501ce0398085114a1fec4b088930042004c1b78641055a20f406081ef016613b419081711bda1c041d4874f175242fc45042ad86d60db41b7898b1142223c1d484d71e4a3cd4056c3750706226424a889c80e7021445287fb12c2224c1fe836b06de02b4459807303de20f44c584fd1142226482f888e81630dd479040ad8ff600841b5801306de13fc27884fb107a03044508899111e02cc1d483751bc501ce264834b12c2224c1fe80cb0a2e0db41b783710c8202b441e80b302da0c84857817104ba1c04383874f0f221b5c3768ca3028e03d44508ba90522131c34c8493113a0544439822b10a601cc44740ad8c8213244b0889307fa032c4c584fd114222641d48ca30f2e1e443b587810fb20f8434280b0810b1fec4b0889307fa0dbc1b881f71336132405688a1101e21fc15688b30d5e190421287a10c8e1f0404288ad02e220f427b88990bea19720b8c0b30ec102160b8896111260d841ee87fb07fa052c00d801306da15f44478853010a01cc6cc4361933613243fd896111260ff40fb82ad11661abc212879f06e20dbc05688a1101e21fc065851723361ebc1b0889d0706223a1b0c361115a266c26487fb12c2224c1fe81f7055a22cc35784250f461bec0a5836d06e208844398821111e30342be885286c30db41b886110c1e21cc110889c855b168c0a54171933613243fd81f712c2224c1fe80cb02e21a141f0877b20e505c63fd896111260ff44cd84c9019607dc38a817107a210946d4879f0ef6) (ReplayFast.packedGroup 6 0x87e0e683df0426084418a817910a2149c438821f063a227c26d827f063a227c0e6820f188614dc74a8e85052e0a643fc88a704c60ea444845378a961424285849b0b0514ae00985550aa2152c40445278426083c1088317062a1a6483843df84260b4416783df0a4711dc3e5435d83a60d721efd21504260b3c1688609119907360e683df041e084486e910b051e1a4c0ea8fa90ff10f7e1ef81cd041e0844885828f0d2607542918fa910a1148e10780e50a46096a1efc1cd041e08443f5854b048616020dfc613037d07360e68862833f084413f80ab033d0cbe3248682840702ac8dd40ad8426084419780ac83f702f48dd41cd839a21b42d1886903f6149c35a820310cd07ee1ef886103f620dc0b681cd10da42443f985430a4e080c2df88668a4f07347e3886c83f714ac0e6c5430a9e20dc19d81fb20fa21a4356852707be2184320865f0fbe206429b87f303e6154c0e6885f242a13fc435454f866a153a2a9c1cd10be206417c862f10d5153e0c382110a6e465413f42e385c61d4464041cd8426083c17682eb0d2207322a1c31f07be218410982d1059e150c4368321106e48542a4c1410f95150e305833f119914de84886d1085514ae19f886c8a4f17cc19a821305a10f7e109821106520c540e883df062d0c760c2831c8a4b1a643488329225a0c62291c0110032020a133c01304cd13fe308814d0df61d143e6816705c618b409390e489f715ac12c8ff689ef121c08044df8076156439f44cf81b2041a265c4cb23d23b4c1dd8eca89973b4476b83c11d8d12ae009864f0ca64892254cde11e36063c70b431d8426084432a831c89071394331441f8f9e480a203cab5117e24b2202c8df13210ffe1a291ac87c7175488a8f4487c315641bb43378d6a0cda1eec5af20c50f6613d902a86db175401e836c87a309e416843cf8a7a14da1b8c74b0e310dbe34d868286db113c88b433d8c360bc20fcc6d70e0206520dfc33d037e07e21b5c34305b10d860f9868a867b107c241433986721a0a19bc1f51a8d0b7e27d814b8d7643fa009c14b21e6004a157c5f308fd0ab619682b5059d0a262d7852a8297052c009422989da02ac8224227864240120f0d0170f41066e3e6862a8317100c2d48d3c82a300d43b9414f87521ea207cc249048a35d207bc1e10d4d03d62ae8f44818315642eb80930e821f145af40b18c360bb2056c1790629021628a8513085101ce1a2902c804b0ad417682eb0d321982010c5630451006e115825a8027223c04288a50042004c459836b06da0dbc8bf889307fe006c41e8f6311420ea48778f210a020dd444c401b810a2294447836d00420dbc8bf889307fe01cc43280d10b5e144400988b3069e154c012801b06d615241b881f109c614943cf877b07c632bc1c188a1113a203c1e884f5015a0884162889902d6090443983750dae3a4c16f8ee2810b004c45980f911420084100836d06de45fc820889301622262010c88f0042226407b80c100e602147a9836b06ea3b2a010c021114a021407a40f7802622cc01088a501820f44450808509a6226407ac49b1809030607a80ab010a22a43fd807310ca13240608bc7114903d63fd80131166008445280f7029e13fc07a414f80e602147a9836b06de062a07bc0131166008445280f9114201cc0428f5306de0dc407b8dc90952373207bc021114a030403980851ea6373a060c013116603e4450851300e602147a988a910ca1fec064834f099213fc27d883d1132104c0f7816f01ee1c3437486eb01821cbc3c88647113a0a240cd87d702a2097418f887f0c9621ca07ac0b3107900863fd802103ee01cc4328085115216ac7a985c8815b0dbc1b88800810b004c1b040218836101407a88a88027089c45482ad002602148ad4013855a2294270822711521abc009883d015a01cc432836d0042256445083370f3e1e843bd87c1195e198c449831f18b625743fd888f01863d5c0fb80ab029e36a20e3ccaf07521df43bb83d2804319641568021094e140c0e382af066f0ab429188a4855f0ab445284e1044e22a43578013107a02b403988650f3e1e843bd87c1195e198c449831f12ba07740ea90d0838f004c41e80ab038e02f43fd41c7855a229427086af00e6219406481f7038d008615688a509c21abc009883d015a0dbc1b888a1101e0abc2128fb50f420c7c3e0865d0be600840d982d8804301cc0109160855f0ab445281f51041089e2e28226855b004c41e898b11420ab427e8899044e021444980b1875202c2113c659044d0ab6009883d0cb2089c15680f5810a224a060c36d06e20884439814d104102b61b783710c822622009c659044e03040428893015a03d43fd910109de45bc44c8187004a0dac009888f1042051489540f586e20dbc32c8227010a224c056880f10fe01cc43280d109da07bc05983fd02e21c04383877b0dda1dac82b80f5131a0f5a060c659044e13b41b688a501821abc0f88c5b12ba1fec06180b30822071e6d4888f029f01c441040c1914a07c435784ed00e621941b783711126456c212879f0f421dec3e08caf1142203c365887e815b2284276807310ca0f641d487a90f2e1e048b78cae810b0db41b7895a80e702b4113808500e602b486a883d24162294815825d116603043f4902710fd030603990d5241625848ad40ad80e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c341da87ad0e961d6c3138c1307d218e460b8c31073a1b9c3e1474b9792049c242874b172d174e38683b508b611445c685d317051d2e3868b7107691cfe5b7870d076a146428e849f08de1cfa3a2c02f04922e123a0c55914311cfe659870d076a146428e845f08e2128c6558bd708da189c2ea8c9b07d21f0c1ce8ca08e772e34672839d19f51cd6017825507cd1cbe16e80928e2b15ac2c04713806a445a373c5d50bae1b9c613459b8a3a146c644859b1a091b9e3738c088e1f05044ab470d8abe1c343878d01008e0f2c5d8470f999a0f1c680470d87820f141de8cd3008e2eda385c5d50bae33643738c86897712d425d46c98af21992292c4f121fd0d76292916505de1a3c1ae45538bfe155a133c34104cd05c686f87d481e7058436440c9821e11441c4401980021c2c0008335068220ec0008341232a1c342a98001066a0d043878019039a0a5c064820f016605c48098db101e63702387c1ef10751c360008335068622ba00cc01900020cd4428417183de13b40b8470b866a0004196887c80330064008808322751c1e847814e8e0b077c0eb920c80cf019c5f346bd830a1954196912086731af430583388e03163c2b4837b001600341ca839707720f9436a86d71f1e1a9c2bf86b71edd1bee01e82551f2a03d2213c10f084d1bb64e089c5139a0fac4e84207840e4462375c347038115b62b692088027004c46d46e980264302361c0130d8512de00984b68593004c16446d98026485a36bc0130db11b560098d0882ff004c0bf46d180264802365c01321251aa600991f28c2f004c30b46a380264862342c01320b119fe00992248ccb004c913466380263e4a0bbc01302ed0ade00982b68cc3004c8c3465f80262f4a32dc01319a9192e0098cec8c8b004c87a46438026338231bc01314f116ee00985ba8c5b004c84e462b80264142309c0132129183e00987da8bb7004c80845b1802616c22ecc0130fcd172e00987788b93004c3e345bf80263efa2dec0131f7516b600986448b13004c7b2456f80263d9a2b1c0131ebd009e00980268aaf004c2ab45618bae445a2a9c001066a1fe20a4c5d9029103de0ef80f68a97152c2c1431d83e20c720a7c4d7029d14f6122853c80f300f403c42c18aaa0b022a7cb790cfd15260708758861b047c186454388e60de21d8c5b9076101d603a8bee8a6f01d463a452b80ea3342293c07516fd148e03a8d1a89ff01d462244f980ea3232241c075194d11f603a8c1e886b01d45da441180ea33fa1efc0751a290f6e03a8d2087ab01d467543a980260a040e6900c8013144c0044361869a356a18ec6af1f5908362aa8434829308340a44303a3be387a180c1ed20610b0630f82c085c316a483c429989d2476210fc1ed1325067e2b786a2833b0f3c71a8e49049e353a0b9c0d90e4d022e27c808a800300042d18172833735340bcc2f909fe1e8a0b9c2130002473c23540ad8a961602040c4e310750006040800107be22bc8dd817310fa0c7444f84d7015a20ec1098211062e18f40558213059e0b4409385f3033a1c2c332417387be22bc0b986ab033622aa0b9c3df115e05e444f84d7043e21c40b9851321921f8c14c883b0aa6067a14cd1bb07be073405e87f901920d8440f421f8426080c167852305a1080e109820f016105e60bc8213041e0f7c438879922b20bac05882cf05a21a640ed87cb227a11f4261417982f2066e2a8857d0b4905e61ef88af0c82084c45586ab05a217cc32f87df0336207a07cc075197100061ef91bb010205e400080f883f701d462b400187be22bc0408243039a084c1088301063a149c0568c43113e21c441d84db03f600041418e9b05ba3a82000c213041e084474a8e3f1cf216247ea87290e2e085c10a853900023a1a0fdcc43039a142428591950b7a12544488c3f11160fac44d417984220f7c8dd80810486083c0bc8e351cee087c43e831d0a863f5439487170a6e03d473f4179842246ec1ef88af039a0d3c10981790ff202f42158c3d10760c7418b852709da310c44f863d10e2098c28988910b5e0ea40a78ead1da61e4c17085090a161ecc24d86ab115505e607291bb02f202b48ca417987be03e661e842b04260b3c168857d0a9102061ef81cd00320844008817903f6214443e91bb040630f405e87f9052e087c07c83031c8209240408d6c81f3084c00c80111c8e020407c421f8426083c1088e77060639ea101c3df10a20e9c0e6820f04060a6414b88a70ff2098c448821f1c72094c6b187351d1a0f6c747421f839a084414182451c85080e8dd8ec1008e3afa0fdc3df0406087c41d83df10a207340fd87f9052e083c8dd842b23fe308c29585431c9a09246bf421f84060f7c0e68851115e20ec45184e1043e0a5c8dd80bd0ff1087e1ef88af0d5e084413f81cd015602f43fc80c903ee10447ce8424840705e41ef820302da21f2101c3df02f2061c61e821f04060f543f0887d11461904357848287ab1c241ef8179030e30f410f82030422228c8e48cda8407087c0bc842b07be061c61e887d07be158410184ed10a20f542a7456187be154e0f6881e8a9f083c7488e61220209248ff8d8e87ab05b43b087010f2240d444f84ef112a1c1c3b583d506ea222a10fc3df115d05e61ef88af0426084418a817907be087c41d454398863a0229bc01106f5) (q (ReplayFast.packedGroup 6 0x1f1688887c5207611e441ed0cd06911f162cf8bf3222215dc8f28617056620a423c46ed93fa2002357c311059d0f7625186210d321f12144ca7d07ba1bb419086af03e228f41448a8087f30fe453e483b8fee3bda402c805132920e623884a0906f0aec18a4317857a0c5a25cc751097203da406c341101920d636b85f09063023416b42c384e20b0c18c44b989721422417c7af105b3cfc79483c31be1203600082668f533cc43d48f2d0bf51e065f98c4d0f01078635781e108491ebe4068fd90f5d20a686691e50dae0ee2412c22b200d176e35c85db0b5a1cf2410c2a7190120767f38d432095206e15c85b08c4318840ec4637843a01dc02e909b0c6d0c76190831c8fe30f3c7248d51049a38da29ec5b723ad0f3e1e7853d04a609446b046e798ca091460546a78dce1a9c3f8415388be11c40a947e3a312316c3f184ce903304dc09e8026902f0e7c73148159c76361a409c041010e0512408c21d04760e5603b83948fcf1f9c4c3480d9e523f646f348098972195a403c4cd09c626ea3fec4e10ff90c4e189811f0589001e003808c8ff30d542c480270312047c179450782fe141a287c50f0ff236d2402ca1b05ea299a1eecaa3155e299c55f83dd1495200e3578fcc877b0f2c1de83c71bc5200651884d913791ffe28e860c8ffb13b44de47fb879a0f2468c47f98a1e36e23fbd1eb1e0e0f246ee47f59b8a3adc1e48eb08fe7185c25547f19c9e3a0c1238eb68fdf151c30640f3805a03ca3f3c2fb15411f8e02f90ea8fbf0d542ab862309be44ba3edcb81130d1f5e2f682d08f9f0aec2b147cd8ca20f241dd8dc88f9703f436147c789be19fa3c0c4df0f011f1632b8f7f092511fe28e847e8a37146c12d47c3a38e1422359c6b30d562cd2361c0fb022a158a28dc56b0a3504d60b08134851b0a3412d41218d86023409047bb8c4a0ada329c64f0ca612da3d1c35303b207a60f487a28f6304ec01347af877637b23d6c62303b108fe030823e8f571434284845f101d115e22b85fa8f5317ec22d8f308f4b16343d1c64f0aad188639e86210aad1e766208ace8ef729843bd8ac885cb296c55082e5130d11fe28f847e8f2f194c2ab47938dae44e23c7c52f04091e0628f81248c47188c30f85568efb165c0ec449d892e127233cc5910aad19be337867903b11dee17c898e8ef334cc6e9839d1ba91dd60eb81e7020d10be5ad84a5085e04ec23f47739ade3a7c1d08e9c8edf35cc251476b9dd23bac1dd8eec8ecf029c1a44765800207740ea86a303711d8610e807709be0ba42c585568ea3142428686d721951b2e78887511e2506b611f86cb0b1206220d2c1ad034a062216bc51d09be0b5a3adc44f1b791d6602082d88ea33c443a8475586ae0a342b5874a85870b0c2ab47519e360f0478b474b8afe1d1630b83808e8319c428e473fa266196a39dc4df0a3a0b42396c117004d06ee0ef81d703751c361a283808e1722ac40f82f910e112fe36b84be8e031bdc02d80828def0cf417885670afd1bc62ad8cbc8cc3084c330856302360622373ce591d6e091474546a78496094471e44ab86a612ac0ec46958b6a44fa328cdc71d8e0efc76240a3808e028a0a9c15302490fd6247919084130eb4328820907e90d761a6814d16c50ca615a832906b909ce86487bb1fb50606139818120d518de0328061031103262ea80c88c6306840c4462d94d60be44cf45fb8bf618b471884551c3918b6224844b1c4117ee3ce8e328b9302940c440678b921692004c00900cd15b6004856c8bcf0024380458b8012162a2e5c00912891276004849c8b7f00247bc44af801212ba0c1c0090305166e00492208abf0024903409b8012026a28fc0090bcd1476004921a8a3700247a44519801230a226fc00921011216004863682430024090447b801218b21dac00921050eae0048f8a872b00247f943878012172a1c0c0090b7d0d8e0048630856700247c741e980123e7a08ac0090229076600486a6831300240f4403b8012019c1ca40098012121401d876f08f60764004836307762faa01dc36303b2146c28f854107762ec2004c55f03b200241b1878f07763442004c36303b200ec1dd855f0012166a01dc1d9070e146428e85d50de21f0a004c1d90ab20e1c01d845b06ee1d8c3da87670dee1d7c08483b5031201ac28c851d0a36175c3a0810d09be2e6c1d582b30f8617ec1a6838103da1aac0048f83063a2c8a1dac3b506c607641dd851b0a3e150460d43b5876a0e1e28f851d03120e1c1b181d90736146c1dd854119cd0ed628f851b0e1a0ed42a081d906c6209c223845b07761cb4688436388f614740ec870d076a14645f8878f0076348c22d836308be345c2ea84a30c4e445c61045d380ba096481f41d983b21c343ad83b488f71c345a883b483b3334c34a851903b2147c7d490d287d3151c2c041898f1e1c341da85190a3a1d5438683b516a206245bb86e7171a156c39f870d076a146428e8b55093e128c2e9845f0c4e2e0c2ea85f90f8a1c8407a825116cd0626373873f0e1a0ed428c851d005e09543c7818906c6111c236845f0946189c1f4873b0ab6448c38585d5073a33c20c4c51903121e3c39f86e704aa1c341da844708e211b44138be119ca058439f86e704aa111c413870d076a156c87d8745000a01443798b4f07d211ec5f246e796b2) (ReplayFast.packedGroup 6 0x1df221fc4b1087d1ba66f283c51e411b9e1c0866f0001143e84885a489fb0d5430d858a87d70cf4051429587d6284211cc4fd236901ee28786c30472433432b91510b0218ec31c807b22c209fc16883110a3108e604480d70d8647b414a902d04f208e236dc40b07ee28a2368c6570b4912f61d584bd0b7d1b2e35b86828d87143c2c246b386aa1eb20c6cf1b1be2063471546af91921942342c94921190c3e18786db0589195e2a28580810f433404386d123c51946183845d226912fe34d85f10cbd10c621884be8473021c86680891682010416782d90bfe08e215aca0f14ba0bd4300423984fe474415a823920920b1215ac27f056a004c8b0437d88ea0df2327c58b0b49190e6e28ebd1d6233dc75546139176283a0dcc1d7037116ee2dd82948bb31f9c50545d388ca36422dcc7110c9516260f6812b09d613122a5cacd063a2a12292c54522a1004e11b828b0025143e00f80888973137c17644ab8d7e12aa079c45301e5004e189801288af173439f40678b1a019a214d10b0dd10e8e1898642872b0c4c2ec43178c9e0c5a123c2470a1d0c9635886b2841307c474441818b72082206dc0db03010c6e35d8524862b00f48714313a1ba0062186c21d0729071601a81c485f70c8486342f788c630ca179c7cd0587194476883c31b950aee17d8934851305f41614263850624120e1c8b9141d034e49482971481028e16a830d05b1007e2d1801f2202034c24d85770c66028c82987750206000415980bd0dae142a051c01f0146034c3198577093615f488091e5010e070c05580bd21fa142c04686d70565070e069857d003e080486691e5010e15dc2e680a3051218e45f98c4d08f60b520b8ca11141a28041c183f70745034e00f920b0402167c0b89053020e040c00080d30176184c00f8171020609ec10084cf103a414c84d877522021b1438185830ace14640e183150cae13bc19282d08387007c08180bb0402041c0008645215a048c249801f020602ec10081070002191488084a109de0aec32b4171803e028c2e69101040217140b882430af201f40e180ab017a02dc13d827d01f6000433285630ba2042c090826300ee013c029808d0aba00f410c84710e2e1c6c250850b0f061ccc24084a7085231dc5f68c5884c705c42e6801f0af2070c05b827d0002028c14482010d860b3a0e1c01f0386416c051859f175a098c45a82f30e1611e2179c01f23162eb48b58fff17e6440436286650c8a166c41c87808513007c36282130cca137c04a80ab17e505c61448171017a09f400f910102ae0b3a0b8c583003e482c2e98fff21e2167c81d88f5014605c423c42898b06159c381801f2416174c051910104020a2405580bb016e03ec04a82b305e60c4c1d590ea85e7160c2b3854b0ff2162448a880907550a262c18567003e482c2e98bad17e63ffc02c80d305663fa41788703010e0b1419682f682af11c4409401f803e0a241798157215a43ac7ff42f385e6007c18d805685e7115c05b80bb06360a2400f859f04f609f481580010b12188c1798c8318b6128c25287990aea0884415846505b11236177910d0b110ef61de87ae88af040c1448fff0636007c22b85d321e2160a22bc2892002401a226c44d08ae3cba216cd8904a6396218dc31b003e0d542cf83dd8d7e084c2e687c686370c6c00f80b7042602ec2c4859f0b460d5415c82b50cca16c42e7856907b90f662e685cf0ad61f7a18dc01f0426167c31183550b9a173c26f8fff0cca15ac17842c190ee394a144c01f0b3e0a2405d80b704fa0b0400086650c4608cc3424289803e098e41281030b3e174c7ff82eb05e2084c3114081a21a1a1200fc5a3003e0a2418d84a50102128a0f5cef71dfa0e746c54081808e02ec05b80ab0af2167c13d827d20560004332856f0daa10b42498c4904b601f407e80fb0ac6350c1318c430a0e3e8c5dc84710119007e08182890636437c7ff8bf3010244442e785cd0af233cc251859b0d92007c385891e81032fcc14491110b9e173403e85790636437c1318c5b231244941cb81eb094a12340ec83d9003e1c2c3c688a3010220ea1ecc63d0cca1b5c30284df05a20c7c1ec877b13fa200c3ce43d98a120f641fcc7f71de50f6628483cb8fee20ec1e58dd2863715f4144c5a30512401c2b583d90b050b0e00082c306350a261ec90df0faa0a2208fc11f03110a261fc828904f609f47f283d9017a437c81d9141008e1abc12f87ab0dda3c0c77b83bb1e0d0fe67f283d921be1a9c81d90d287b30a241ec85770d7e0a242cf85cd04fa00042ab83f90eea1cea1fcd0df0512011c2cf827d000203f435f85cd0fe6185c7f28577017a1f8c8a084b907f21b2a357c76b07f3474c8c283f90d4d0a2608190df0f8a0a243ea42f784fe1abc8b0428985ee00042cf85cd0b9e1f146268bf31ffe444427d900721be15dc41486170cfe1fcc131851f1a86124c13387512012233c8c284090511091e03b82470496300a287c6e700ed0bde18f84fb21be173c8888bf30f8a20cc2c1903b05ee146441e850f101a18f450d8a15136e10243a34833a1be1f1427d91111052143c1968c4d17e60d04505831f107e215c419885d109a10241c2483f8aee44442cf861705661b5c3a886ed105d143e28786a6905315dc5f9859f107a316c41486190565143e28782510f99))) (q (q (ReplayFast.packedGroup 6 0x84433c47558032007c4534121804604820d6c20f03590c9619289b485cb1f6c172435b841e1d520c9c2130ec104fe1ad88cb06b104e609f8139004d06460c88ec0831b064c0c640ef81e203bc69c46bb9eaa3be2278cf011de60f0c6ec41f183ea07c2197c6bb09e20cba30fc5470c3e44ba3e3c711046a1a7c04041519ce63d0c6f881511e810b1616280db04810be68cf80b305f11f1635885c6849b13b412647b19a6e010c6d047af8f621ebc4ed46eba03e1baa0f3c1e70d4a1c9a3d8c4d909da2b123d7c4d713a512a635d85ad2361103e4b1840e8327064c25447438e862b323d6cd8301da373a3d5c22d0c951ea60078e5484e33644250417f82fe09c23cec26b0751175e2eb82848f33310c13f4285850a085a3c5c0190eae0b221c9d1a3126d038e8b980df01c60e4a126c4d91661091612682451ab11e1e0db85a4832706440c98dac8f03199c338855e882704f42b785c887530ea4147440f9e9e104c207893c8efb3dcc13f477b9dae37c40758da28ee73b24766844b1d951d46505875112511dbe81183070f0d056610e80770a8e05642cd44dd8b920aea181c303081e2b5a1f5c0b9017e009a186c6670ce2180c1864387843a01dc1c3415789ba0fac0ab476b81d636fa3a8c29d153d1cfe8118575072a381414746eb8a021baa374c6e920523b5a374d06d1b8e0f1c6e546a787520a4a341caa314f60c844e5406180c20fca321c3f301ba14121b7c69306dd17664038800861b0c3436c45c98356068c0c445958ace172a281c413127513f62ad82850435131e02784b99a3e113c689449d800216b434144178a3e3fc20abc4dd02ad01be4cc8a1f00de24ea1f5c4d309d227ea178cf411e86113c79442bb801632c201bc0371b750ad65108a09144a1fa44dc42718dae131a0e1c3750385092e1da827104950026004818900760374013424f83ba0fca050c0a10b91092e1da83ea837f06fc40b8d52837f0e6c1d08d5482e3273c55884db1571029e12d80a706be0aec0b8849b049e029c0b8801f00321b142e6835f057615dc2cf849b09321fcc2d185bf07ba1b5c05880e120120ad41258375037e2424038840d1b2505c615d80a706be1734362801f0faa35cc20b85670ad20bc42ec81e304963dec1f98170882f1f541aa801f0032167c3328623097103861d98397002a0384282872685771fc4053835f003e282c4b88909081a01c46c4424f86aa013c15a83752011081615d890882e324244b8807102e106fe4bd896d12de25dc0df8974833711bc3ff40a78336029c35f80b1003e006415c84fd0cfd029e0cd80a7009e153c1a8857d003e08148048a151212105c3538b7c840b0d5c1a8801f18ca2db406983a11949029e374819b0aee15f435f8627003e00642e6873f0b46167c332861707ba154c28f82b30dae1654804820505aa05040534205900a0ad4281837511ee093c36140a7840a142403d85410a0a005406e80a7093a1f222cac643097a007c2ca89088c873ac475e8643089e3ae239fc577003e00642cf827d07ba154c168424b9afa093c12b824b1ad20e6c6b346e98c5e066a321c6e90c851bbe1cd8d9c8d5f1f5c2fd419b84b6252c0cd876f0fa9066e00f86af097a1bbc37484a31ae6066c3f587730b2a096c483891111da243448282831929066e2d1801f04f21fc412d85e1122223b44869099120e463c361819a8ddf1abc25e801f0fea165412d890a8dd33ac43748d768d5f007c3f8827d0bc2096c3778a0b0d86367a2cac8150d5e0f242ca46af9a6609346e140a981521aba39dc1b320991ba61d08eb685f327144b482f913b1078627081e08d871034204890c85a7147416946b388e214320fbc1ef11f107c60fb81f111d5034e0698a0a8d4f01c44b8443d8a3e10f215dc2bb11dd16e62db85b884e309c42ab45fb85a2451c16c424f849e092c12b8d64849f35ec1278e7e870f04dc1c3459984a2095c6ac45959b120934745406380c60eca1b8c2ff06e208621fac57507e90eae10883ab0aa515c68468f508a5b48740ce44cb9a9e40f46bd43cf9c9e360412a8eb6833b06743f883cf1a9512f67eb91bf1d6d0fe628c855687eb35cc1c88c010ae20bc21f5d0770aad0f2e2b5878a85db188c17643bda25e3f921d5c5950b320d8a1c1c11521f9050e0a187b0853316ac7dc41af87960fe20d3c5ab148506864e78ab9064229fa03dc3bd105e01ec374416b8a5a17ec2854157853227d2043c6710cce1aca03dc3cd23b5017e0d781a7031100fe03d90eb00be022401f80870d4a0fd403b83550d420d5c1a8805b003e055c8f182470db633a46528a0d0706281450882dd09264084645415780f643ac02f8089007e021c35283f506aa0d4400f8c73048e31948048a1708022832043c3eb00f6022407e90eb075606844098475011243540ab83eb00f6022407e90eb07560684409803f024e05ac02f801f168202ac361808709361cec3538a15142e1ad48a489b6810f01ec01f8089003e47b4043415787d601ec04480fd21d60eac0d0801f219a1b0c32b815709960ee48f684bc87d71b0c03d808901fa43ac1d5801f07d218e403d803f168243ac02d83ea8e77477c204908d235d06c600081b111991c2e04a811a823f25f44b8411b8236047a2fdc6d703b1116630582d8889b1ea42fd845908991bb61dc85938b26) (ReplayFast.packedGroup 6 0xfa0d9c39f22f106ae2588306833f18842b641838c820c843a3408b8c7211bc122860c8103022c2d1834700023f0c2d080810cf619c4333819f081e0cfc0d5857f2302157c2b38183010e03dc0eb8077194a06f41658c7319160b748ce41ab8bfa12da0cfc0bd00a63d5c8ba4081901a02020bfc053020502061068081017e05fc04083470eb102067e185a3068e103c2d0808b00020dec04081b30c4e1adc2bd84b70c2e402c2d685d10a020b6409b918d087206ac0d181b90b96067c12d877f08f5067e2d0819f06b609fa0dcc04f1766307425c87131a3d06ce1a38fc305b205042524081868e168c05c827b066606cc2bf91f90ace15ac04085fa83670d1c045857b0b5a06cc7f7408b8b460d1c000808b017e02e42d0827b06660fa42c287150c2e020431c85fa8117022c1a385012369022e2d18585037208342d1834700023f0c35b85a10c2e022c2c083e9081e077c28c86490381077e02787f118e5022e0298fb7068e00042d086170b46022c0dc83e903830d1c0008fc30db2196c7fd85690b96127c7ae849283730d1c0dc81c10b4602b20dcc1df037108361068378848b19cc334851d07f1083602386ea839b0d5440880a68363007c80081a78112029a0c5c773085a1d120bfc13d009505de33d87fe824b1ae4333859d0b9a1d041fc4121848a3ec208ac03f020503f601f810681f7105419b40d186a20d543ea4053807e01fc1bd8052813b156c142409b863e09fa03ec55b0aba3be2029c03f04b202740bf812100a63ffc19e90ed003e01f46a080fb158e03ec04d88a314c2291c4c78aab04fe0cb41a182670b5e034428b8a8315962f8c4ea816d0d5a1a2c3de85c681f7026c07d80fd0512045413f831f065a0d0c133898312d20e144ca41159f720b840d340fd803e1d54133827f065a0d0c2a589d681f7007c13f834106862f8c5518a9f152a272c272818a8137007c6b5407d807e05fc0298bf30af6007c10886790c2a1c348a5405382fe18e40928121007e05fc04e825900a602dc0bb40538cae00fc03f81e501f603f401f807f0156014c1c184470c4e090c0d8849701f603f41c18447007e01f408a809b042618aa0d8ce4b1db2393c76383e31da9026e07e80fb022a00fc03e84850c4e090c058815d01361f2c0e6857302ae3a62029c627009e014c04a8d1f191600f40f284c70ac105de07e80fb0156023433082d482af156c10b871d0f6a17e488785d51dc9049607d8fde824305fc31c820d015605fc01f807d0242049435281e7011a123c16481b1092e0cc2092c03f00fe05fc10681210af603f47c3807d004e09f40004121841a03f405580d90e1600fc06c807d041a03f400e80ab024205fc03f80230532123c198856f092e18640b9815702ee04dc092415782fe18ec01f807d01b203f400e802301560484313809d057e1a74027808d0be212dc1d68b6902ad0afe01f807d01fa008c03f81890b26141a14cc69f0cc612fa106c03f02fe027403e807f05320074011863905be197c21d82bf041910ee011865f0d3e127c21d82bf097d0b7e01f817f17e60a64011801d02e60b7c2a685bf0c9a0ee2217c2dd0a750b7e5f98173096e165c2df4299807e05fc2bd82990ac60ec430b8bf3003e1c342d242998002154400f915085130734451881f05321d520bfd111003e11ac8fc81b7013a15fc8c085a50ace15a40bf801f0fa6172c340914e82ff00fc247801f0b4a01f48a8842f0efa18ac03d414b8b2209e424e85a4816b00d47f580b4813b00fc12c809d02fe462c0a5857b0d8218cc5f98d41003e162c2e1864e829705fc04e801f036e007c13f85a50d02052a0bfc0b7007e007c0bf8563042611ac24d863903620b520bfc02301f602ac100803f00fa01fc00f8047024202f413e817f0b420b7c0a587d320dd05fe100801f0b4a454c7b781b702fe1b043eb409d84f600fc108809d17e608047e4918b003a084400f827908ae458414485670fe6454a144c59104f208443d282888cbb41a432e47f38b96052a04ec07f0c8a158c04e8bac8c0b007c18f85e11211177e2e685cf0fe6147403b821d0bbe178c2f2857d003e096c30282cf008209c613880828fe7000436440619892018412047f186ae0d440e1c1c301a51f9e1a68a5a8087369c0218d388fc713b450d44cf8402133a3ebc49b232d036e06d80268caf007c18140ad8b0a195c05691ed0da2185c2e54245848a430a3e6c1dd22ee48a23b7d14b0bf515b62b6839682af01dc34e81df0986055c6568c911a4a34b416e80c08807100c5594225844a3e22373c20f00d2009a2e1c5c30dcd100e5528403156916b600085ad0d951b4e071876e8ae7391471e82831c9d0bae17582ef0ae640722ccc5590da5046e2ad9178814b062408d80a481ff18ac07f41f783da07da224c22b21790ede90f858f188e0eda216c45508923b721e7c3cf0b3210b23e1c4ed09890a2600e828904e91976355865c8f5b1ff43d689be849b09344fe89ff09ae27ea3becfaf0ef91eb62718a348f1714243e188348ef71dec077c0ef0f591d8677483cd1ba11d1676d844f1dbd1cee421873a8b7716843a24091811e024475241bf837e355a181d1df06050c3e61d878a849b138c126430d841e0c32052c0a5061d0ffe00f83fe8a1f007c287408b82f6022a189c3130b751cb6109872c8cf3)) (q (ReplayFast.packedGroup 6 0x3be108826f0f9d03b613d817e81c311b485c40dd953a106c54f4079927e293c14b8a2280db0b541858fd080c338b40308e2107922f2c6d7406180c20374036804700f238b4081896281bb01b46a48df901c20de41bd800b00f203740288e230ad20e5c24b857e81c301b46a480790486092438a8dfa81bb01b46a480471b5e03747cb8df881bb03b471640a989361612030c37b001a011c6d7837900f22fec392849b1c6615fc884856722a619bc197850500c10286121803e80f3381c03c806d1a92095c70a4079814236bc0238e2100f238b2050c009014201b46a48e0701d602a413c86051c3102a66fd8e07003e37f43f582628143007c00c8bfb0ad6173c2e680a90cc901e603c801f1bf2381c0368d4901e2094c004890a80f30e846a4806d9bf244447108e2d17f601b41e483c7077636bc7198e270b1e310c25a8245015901b68888e211c0e09646fd80790e2e1c8c394824300a600645fd8009014236bc13d8dfd05061b8439b8e231c4e47742b4858f00d902868888e21079238b2036c74b0b4901861e28e2680bf46042bf859522a5010e8d08a8700b2016c0d240098b9e173400480ab00861c9400f803b04fa006441886c8807711c439d4009808615f400f806d001201dc10e825b236e1a8423880410f52051413881b509e610e2004c5cd0b9e007c00c800909be1b22004c01f00321b242be804300da11c425085cd0b9e15f4021806d08e205dc2bc801f0032176c070850b003e00642bc857d008601b42e685cf0a3e18748db805f0a5e1e8c004854d034609fc01d859b03c60184135841280c3088413f854d003e09d40ac877f04b500ee6ae803b01423dc413a405f8b9e17342bc857d008601b423881770d0206d4238801f0032142c070805e801315342388177177a01843408009094101b62e685cf00da037416b820a80c309fc0a8806101c318743c940dd803e006436480430d02173403685cf09be15f40cd82d48153137c16a405f894213bc251400989be147428f861d0e7a1e4c8fb878d02d2003400e80dd1aba002402f852f0f15018605486511ee608ac030406d80861c94046835506a215f400f806d17422f5417c406d80861c9400f808d06aa0d442be85df06820be45d040438086007400a800d01c215f42bc85cd0b9e0dec325806d003e1dfc05340c1839a0232036c2410182128a021c5cd0b9e007c00c86c9008601b407b800b06f6050407740f7827203bc048c04711ad01b6070857d0949010e070857d094a173c00f80190d9217340218047209a0752021c5cf003e0064364859f0b9a168c070857d0af2090c02181d5012209341dc806d009a018c49c854902e1024607b86d50945010e2cf85cd0b9e007c00c846106f6002c02186990d42067c03682ef049e130a036c59f0b9a168c00f824d077201341f6893880870dec014911108c211cc2cf85cd0b46173c00f80190f4603dc12683b9009a010c3bd893912b6079c7b880630c42458413a863d063e07c4405890312be259447c8967124e24f40fb816f00da1aac82284c504e602441df810f040e39ba0f8c40903e2200c4a141d588fe02343fd804e82e3007c00c814281df1c1423f40e18afa173c299909f03a2074c0ea81d701c2128407785790b9a173c00f80190b3e1b2412586210b361b5c0a887271fce0a8400a8c3b22c10546183879881df17342e7853303ae03842be8579003e006425085db0ffe42e484f859f0d9209f41bc86210a3e1b5c03d83b90efe1f2422681710ef624b2070c5cd0b9e14cc85c81d1092a05441058fa3040a01340ea8579003e09f40708727044603bc888807a844724ac4944151840a013424a85cf0a66075c0e885790b9a007c00c820b0a3a3e8c26f83b509520b4c80f90b9213e173400f81508417007c00c86c8840b173c29981d12172427c00f80190b461b247d187ae82a303847888683081a46ca07bc6d701ee3e8a060cf91032635ca026cd190b9a173c00f80191e0e030412185790d92174428f851d09be39cc16a8f411e863b9c168855b042e407c1b4811104fa09e438b8f2905e237c44168ea702121e0c01e820b01261cbc1118389009a0b6c74b84a70902090436983b68183252c00f8f07018200fc0d88205008e1dea060c01f1a32167c12286990b9a173c00c86270c7212ac1ee867f0a3e0304357827d05aa054480f82f08183173468c85cf0b3e007c00c867f0a3e3d041ee8ee70c723d0c2bb8627048a1a6416d87df05da030411f8f29204a407c13c82d885df151c7d18767086108fe0f182ef047d0cfe75d8eb507823ac219ec33d0d763c3a19ec33d1e16113c77b433d9eaa112c77a433788e21f22199c9d7234e23ea170c6590d65073613e81cd203e02ac04a82d0859301dc10e803f203e029a0e6c2c90d3a1a5c1ab803f203e18e40e68584859301dc10e82df0c7211dc03b821d0d42011412d82c904e212947e18c3285bf014c12d42c9808a051402987a8824b04943c042bf8f52468425290fd00b601640fe8630853344242f185b08513035c07e4285899a135c51a42678baa2e3a0e3c4d9038d0186080908d00c1038607082558c861502122c5cf003e006415985190c2e160a106c56b033904d612a813483bf161480080a68383156c0178255043106ce07881b2837b01040f2402b80a20e7401541b984b2) (ReplayFast.packedGroup 6 0x25c20891412046002400f82d31262285414b8a4685a709f42f042c98a2e1454028839d06c90b161298218857f408c136835b217906ce02881b2851f014c00f825b0ad6019c2bf83ff040901ce3098407050201ca0fcc603074507d613e8ec0829f1ab48734073851e07e48768a45029e07d4360801f00e6097a0fac0d70d3e03b4149414f851e07e48768a45029e03b4811414f851e07e48768a45029e01ce0768072829f0a3c0fc90ed101a273c300828f03f243b400f8ab5156607d4201905d0f3e1e4455c801f08062a94559814f03062ac453f80ed015d0a3e86a86270c02007c5228ab50d622a5c15f828f14ba3fd47ac87d1043a1edc85e87bf154a169c20087c4851f035c11587bf051e014c14642bf894a080414441f9a1aa2ada092c67d000204920afc15f02c207e2003c007057d049600381248087001c021405f800e017a045c007011509160038244856f001c3a542b3800e0e0a056c00701590abe003851a855b001c3ff40a5800e0292143c0070b750a0e003841684e7001c26e4271800e1722137c0070879098e00382d684bf001c3274169800e05a2127c0070755093600386ec8497001c1ee4249800e19ba0d6c0070359091e00385e68483001c2c54233800e12ba114c0070abd0896003851e8447001c28c4221800e0e0210fc00706c5084600382b283b3001c0ec4189800e0622105c34106cd082600386b90c921462103c7030c19081600385be83d31a640f4413982720c0a0bec17d007d0076006801c8407468413f41f7840e36ca00ec01d0f3907c61a1917083df1eac21441d7866a04fa0bcc179043d073605b82b6819b0cb406641bb800e36040dd83791af60f241dd83c71a6235fc6c180090b1e310c25a82448377360457081bb0206140a0ddc37f099501e61218079053a245a0c7c3e90626107a097c54300c103de053841e81a30e748bd40cd8002186c012899722ca08cc2ff87968183441c26287d9024e1d3c41082d480c716d4031895a812b08b41d4408d8db6287203bc161031e04ba027c0f721f225a2003c04f00ee087412d9111000d013e1a88357009e01b4046800703ae00fc2a78095083e07c4023846d1ed641940dd85d90d86013204ac03f0ee902361bc8006809f3194003804f011a31f4003901f17a2189c03b8c03048e156c37887170e3a04243da826718ee40845fe8c62811b18e4003804f80ee0874068911104b5001e00380c1011a013c1a9835704fe44d42484007811a025400382d0818302ac060408d819a023402784910b1e01dc10e81ef22a103360e680cd173a07c402783cd078631e463886811edd07c600482c8819b07345f982c7009e01dc10e835506ae0d440f8841f233a096c066834106863dbc0f388e283e301dc10e81ef814e002401f40cd80ee03345cf41e7808211c43d48144800f030400341a7803e069a0eac56b0779071e10785b10b6e187c29e41a981d623ea015c6e300550696243845f087e007468141a3821e08920cfc59907c1066e8f88d7c830b061480f845906f106162d0818504f6066c03687f4833709ac1ad88c908f106160c2827f033601b40cf85470ad60e520cfc5a1000215fc2de86b7093a00ec7f7419b8102168432c80011d62392401e819b150e096c2b5857f0aae189c2de85d109fa3af20cdcc650b4216142c080ad0d6e0cfc9078518830b03b402985a1000209fc023818504b615ac2bf8617193a1c320c2c71523da1efc03680ed00a603942d0800104fe011c7588e491aee31942ae874b0f2a15ac73e417d839a1f2a0bbc28920390566101815882e30734242416f82fa20da0b5c1a9039a18c20b4c16b0a19052610783d88257005416240ef80a61c02069c55b0bad018e2b48062815f061432a916880db03bc03680af01a6007c52091e302d202f454d89cb0156007c54f812b068a052454a83fb038d05260b480b70a0a0fc2095ca9b02d202f44e5816f130e07b405b80ab0a26007c54f85ab11162a8c35690e70c7e29ec1a98171152a133c0a487cb055a04aa0b8c3fb0e0d052636082010fad04ae52d834f130e2a8430883610d1a0a1c3a482e481df034c0368201015e261c00f8a9f23c605a405580bd139607b418d8aa30d5a439c53d835304be11740c286bd01de146a036c0af01a605a4069801f00da2a8c04089cb029229ec0b68a9f153a1ad4057898701563c648a481270256116454b41498292034c05780ed04bd0526069801f00da2a8c04089cb130e2a740fa8a9f0d6a02bc54d84d102de052454b812b1f9e1e843238197015605a20a4c0d3003e01b4551808113962a6c0b78a9d09a22a7c35a80af0c1605a478c80ab0fca049c16c406d829229ec32c80d3130e007c54e81f5153e1ad4057880d02d2272c05584e51e3210943d086470eee0f5c1e98373074e01b454d850902de18fc25681971e2a078420e8127055e2a5a036c25f0d7a40cc407850d08d2119c036414981a6261c00f8a9d03ea2a7c35a80af101a05a411489ca815f0d040578343154502be4e584ed1396034c00f8a9f0d5a261c0f6831f148216ac1a7888d065a29ec2d9864102da131482287e10fb21f0409480ab015e1e9c3a7838d19022a748c58a950a2e32ec0a487b282d303b413f41598c360ada069c0d3001226820a8c209209e29ea09cc01f127103de0f681ef11dd)))) (q (q (q (ReplayFast.packedGroup 6 0x13ac37c89210c8e089a0edc1d303b6056c24c82af0ae2367a07dc2590ad6357480f812b0ef20764121820f03a6078c03281130012001c0ee855b042e1c743da8127028e087411988f312a203ec4a7835f228608ac0ae891d09323d644a942338ab6407c232847103d60f3477a916704e504ae0898065041e01140138843088e04aa078c20f03a6078c032824304b207642b58d5d203e03c46cf82328257083c0898065008a009c0e981e30486002412c81d90ad6001c6ae901f03ba11948b3812a846703c47798827088e02e425e41dd9cbe363477c8f3b1dfe01f441380d1088e377c05cc2b301722062095c1130ab6085c38e87b50bf2443c2e885d51dc20b9c163812a83b30964121856b1c92001c6ae901f1d7a3ac4759882708aa113c75d8eb91fc61fd20eac56b000d07262b585b70b01071e2a2812e8097012c6d24181840a04de111812e81c318ec31981d880670584313824300660dc202ac055026e04e4070801f03022a541fe892883031034495413780aa11b423081370b6a488c1f981dd038e06047d181dd09861a640f1801f003204dc33f8e2e838f015409b895b0b6a095202ac055038e103a02ac04708c211b409b81c7027245fc247869f0d261a6c888837b00aa0034261824c838f11b409b80e1039243fc349848f038e2a7c1fd8a948393038444b840d081624ca0e3c40b07ee2ab20d8ced51db2393c1328e02835b0a141458a328327208c51a84e7145904de09b8378827b43dc89a87cd098104de2b4837b025e002c24b911c825f00142c140bf8202096a055c16d03921d4c1844091869a0d2c52b40439c1e010c6d58091008e3822021c0ab008634fa055cdf501223824055855b025d02ae6ff8253015605fc00c80911c1206cc1df8e0b048e3832048cdff008634fc1d080bf0b8a0dcc6fa8091104e0f241dd83c71b563834709858f11621f4c29a40bf9bea00f42ae8dff008634fc0788091054a0b1200ec01d1191010e8888e0f1c12014c1e383c91c26010c6d5409184a6095c6fa404b817e0e8437740158012005404881b0802b08cc00a8009007e0244053856b026e071c09e8235032609ac02581ac83271afc30d856b00120a4c0c9823e827b186c004813d03a9071e09b8009007e0244053801f003216c415c81c68467002401f8091014e007c00c81d3026e015c40d813d8d7e15ac0c941378d7e0054004803f0122029c2b5801f003208ec29e83cb04da0d041318556802b002401f8091014e4004004803f0122029c2b586bf026e04f43078015047614f41e5824f19520d0411982d0802b002401f8091014e186c09e81370ad600241c385b9068208f40ea80151201024680f872501210ab63548204855703b4816427388961f7202dc05900b609ca09aceb71b02380c76381351da90a5e00f828f0b010a2e2708a3083b3076436b824c8137026c54340bf9e563c7c1cf8d94809702fc025426580720992141c76b1ca10996378871f0dea1c5c3c183e704ca136c7c6421f824642220fdd11b0c7200240d841b78c7247bc0db91f90115057e174825a8007000c0af41cf80060d720e5c00306c1058e00181628393000c0e741c38cea19ac0ec41bb8e5a12320dac05b218906b614581ac80df01bc0dd4105820a036432b41998b6e187c8eb80a682d705ec387402b8c72167c13e824b05a1000e001802b01f315a4003400380060f5204dc0f92189021604d867d010a000432d409b8856454c03a4085824a199c10f40758cb615fc0b58556800700ac00183df08c618e40928c328007066402380030a55001e1f78639000b00242bf40038006114400280850f0a1b3c0034005805601d416584f88007000c3af86cd0f0630d400340038056145c2898515036a30d404284230842000c00285390a7e0ddc1c5839d0eda1c8404d8b5305962daa04dc075005600fc165824301ea301a003c09b033200ac0e18639185a014c5e68477000d070e1648526836b1e1436782c90a4e1e14367809b005630b427f4199886a06d401581990cf60f0c2088f6f0cf611bc2e785cd0c720ab20ccc1b506e606620dac02b0a8614aa042c5dd022202120d2c0810f9105ae2c6821e81f3016c02c816a8137145c28a8f7c812f11c4112828318c2122425981d880570f6c015837906f6111c014847d0ab6086c38b8783171611841ef402b8a6e025c1ed809b086a14ac24183c3082200ac1ef8b8b0f121c8407c847c8057025c0bf858f090614ac21a8199187206943bf83d50056149a0d5c5a50c6618ec1204199886a148c1e6852a813714dc04b83db013614aa07cc55b04a2331a04dc09b08aa148a015c25701d600ac164409b886a113c04d81fb07be0f0c0d584108137113c22d84550ab21a240e581c90d0e023c04d80f90d0211f403a83df036a06f4081852701d610cc0cc83751285026e12e809a812f14dc13e81c304f6144414b804703f611f429582ab0e2e1da404b84110b1e4504621902305a625fc31490f30f0d0b4e13e832f0b490a5e0e1827b0a2207ec23e80530a4e094c01782150e2e1da404b84110b1e45042879023099e0a3c8d741c3852e14dc023852b04f607ec00f83db04fa167c23e8fcb007a1d7438b8769012e10448a0809f1886408c6118009048a413425d81c2852f14dc023852b04f607ec1ed851108fa00f43ae87170ed2) (ReplayFast.packedGroup 6 0x1bf43b88a7b130601c420c83a4806f00d40209204806b0104004804903be00442cf80350c46168c02080090092029c005800d1032050c02281490aee07240b480e100f500d602080090092029c005921c8067078c0c7403195f2250c14d8a52805b03441e183491e65008e20f912704b50086010803d006a3792010c0371ccd005e35687c2801f008480f800f001200c400b845f1fc60bcc7b7858f034a30e2010c0211b0200c400b845f1c06003c75b80330882121c767805102c2393c0168ec71afa1bea00bc00f0042005c76c80090045005e00b802d975e00c2011c6392409005e7638ed708aa018a007c031175e00e47638031088e003c00b8ed908aa3b5c22d8e03004618ec8f68096804700e47638031088e003c00b8ed908aa3b5c22d8e030e0616140e38ffb0966091200bc639000e081c22182090b09003e0188083091600e42238069001e042c01180170232048c0aa8e03005a071c7b68ec723fa116c76c82990115020e0188039088e1104041810b002e047408c84a1005b00846c08e03005a3abc31c80571db23adc90e8e4f079e10bc74140838072111c018844100423fb42f5870307d208145d7819880d315a4243911f0722005c7f685eb0e061a5410240398072380c80f80638062008403180cf1af9018e763802100d2393a01cc0211b0200e40b08eb6807300c40108d81005a00e431a8131021a3abc2f782130216018c04183cf12e5020e7278031004211847638d7d00d30f3c41340638ad2121c8f88557088a0ecc1d6806280731d8c0188e4f00723b6423185e300d218e419185850c1a003c0038209088501a60108ec701060c5201cce4f0e3a00841e786f0806300c401c8ed908ee11cc70180f9017100e60108d81007201a472740398e3a1ed42f980311daa393c04980391c0611c476b86e90b0e07d2049c55b00423604017871d0f6a1c7c37a87170f063b542ea8031088e11d42368e03025a3b5a018ced5004236040498ed90baa393c017855b0062380c087845301321c5c38f871d0f061bd43da842702663b0c253818709b619642858ed68133393c0498ed900423604034c1c11d6d00c60108d811c9e00bc0498ed91daa00c4757811100d23a0c090853b05ba3ada034ced501263b6480f80311d5e3b1c2278111203e3b1c0108d811c9e00bc1e788270a7635f416d80c900123d82018ced501263b6480f8ec7089e03cc2b580690426407c37482f30b1e155c2f485ed04223dbc32c8681006101a608b901f1d8e393c0108045079e209c6be80f100d215d43738009207e170404c40f39db2407c763844f1c9e008409080a704b6066c41340319daa3b642ea80211b023b1c018844f0dd2040c0cf82c31afa163c2b48d5d177a04bc6498629031209c43c740939d6e3b540108e4f079e03cc701901f1d8e0b2c75780f50e2e042404982dd03aa3a0a079c0211c9e049c1bc8134810703e46be4021a222020c0108e028107014c020808306fa016c04d86e880b711c402d40cf89ee033c053825b23e103c676380c99b0215a40038ed91c9e15748f8812f0c4e3adc12d81c109ee1c7476a87b5089e1f7205cc0211afa00e431c8ec701723b5201cc0211b023b5476c8ec70ab200e406480a11af9032676c8ed5004236047638559007202e67278451104e090c8008120814315a409740398c4e03cc75b4021804200fc121857b0071008601080a1007e3b1c76a8451024e090c00481b100be3b5a050c1fb00c900860298019024e0084003863903f6118c2b2856705ee06dc04090f303863b5c8fe8191139d00860508e4f1d8e3adc0678ecf024e03d401c87170a8e15ac3918e830172008475782db043d00e67638e4f1d6e001c76c80f50e2e1e0c0648ecf01e23b543918053024e06e401f87a91d0600e401085ef05b64222078c0f50e3a1ed42ae82670c4e04ba064c331019e12040648ed4807300e412c8e82806700e47418eaf021a090c6c081611c9e00242b580331d8e1574379845b0dbe3b62019c0391d0615ac0048e4f1b0248140038ed9008e156c0198dca8073087412d8eaf05ba04341218e4f007214ec76c911b01730b7476380f50e2e1c8c084802101263b3c0678ed4813f111c7008ffb031500ee33d868105a219b41b585a10b46020404e80010cee088c02f82b7096e0af419b803b03ce09fc1469160813b19b433b8223052d021633b866d044604bc0428681040a17343148184810b19dc33681370172027c2e6808506f219dc336822301020a5c04e849903e2258c01d82bb1b3e3f9c1f284f0813b0204042809d223a0aec0f8409d8cf61a04000809f0cb647b412185d1010a0de4313865901723cec04e872a8173020402981e71fdd027e3368204810b11c40f84065810a47e42fe914a804f078c0328005207e009c812826b00ca001481f802703c6074c81281710b6e407c2b5820f0b06038423c40278e2a001612c901f000a35440958d331b0e0f246c44005841e074c0f180650226407c0028e530582011405c802708e2027c72e83c11cad001610781d303c60194089825903b203fc121856b000e357480f81dd01e204ac002811b00a2375477783c91df5001607881d903a60194089800904b215ac0038d5d203e049c0a3812b0ef203ec00290e103b60574173822b0dba0334168834306820e4c02781a902ce)) (q (ReplayFast.packedGroup 6 0x7461d827d040500760088053013601945ea4011807e0074008803b0355004601f801d00ca15ec8888011068616b200ec063007e003c12c911100a6017c008807b00ce163c00e8081066601448c080a10492095413f877d031a06f409e4067a1e60042031c053081d0096022806700c6251c0568089004a368a033c35f142d018e50b8335075e285a02ec6ab03da05e202dc6150aaa151c35b82210686127401d91ec80b3054c25040518ace04ba024c0b3029d01160168081005a132402280490326014402d805d09ce016400a874280b325ec489817b03fa1e6c512808906ea016202ec05b0092283a02dc02d009244c40c9405980e235ea028c04900a228bc2698a3280a3139c26b8a2a809300b40249131005a0124264816b0359012602484e1142a012426b802d14260504105404980920d7c50d4049805a13240d6817b0e1e286a022c80d005b00b43d684c9009200b43d6835f0fc600b60228059142a011402880590bb213a40168a2c80b30d7c02884e9141e014426c80590c16015a02cc35f1425015e1a1832e80a301144de84c9009342e44db404589c643cc4db404188960992005c00b0f8d00f634781e88073002c04a403785120baa01ac1491fc900ce019803f0686002401a8525025d00d601f8009035500ce01984770c7204bc09287ee80670104862805d007e0024077805b0efe06d401982d1006a18ec2bd814a806b00fc00480590b221b1c0978275014a159c18882290a6212942e984a28067026c13f402d8c9213d419c402592f2243c0388a22804717fc1d1401785b20014837401380a60c3a008cf6f00f500160208013000a002c008800d1032050c00180410092077c00b80a7033a16041f48065015a1b4450f85250d96192404f401783be47b481f856b243a1c5415580070cca0a1c30d85cf00de08940b4818a800b010400280138012096c902856b007246b40338204800b002c008800d1032000c0208049008a077c37480ad0b46029c3598d7d09320402001c041008a040c0058011001a050c022803500060094002801700260fd200dc04f00e600cc3a14005808a0104005800d0022050c01a8003000a0b6c024802900460b1c19a8f91005a090c00d806d0942189c17e874d0e3a08540df402d883e00b42c04033940e26dc27582fa805b151411b82ec804700940114027a31a1b62012c329065a1b944cb8025083e0c340134005800600d40058011001a050c0208045000a09fc011859104d20ca48d28997083e021c013c0cd229900160018035058e00142c28057004e02c2002c2c71f22002c00680110286010412d800500ae1282011d1610036481438a86f70c5e00ca009c0e30e7e42f40ad90bb0025005e0018035008201140069161058e0cd47c880bf083d000e01a800b0082011401b862f00461b9400184bd0016010401a80370c5e008c00b80450dca000c008800d1032013c0a18049024e00b4264805100d200f41a186af0d9500f6031862f236600f413c8ee880d318bc0058011001a206402480450c0e0b348d9876080a3132407186390c5e121c19e892c805b002c0208035006e18bc01180450dca000c0248929005a014477c8d8d07423c22028c0110092010401a8045001600dc31780230dca000c494802d00a2005c13685690aa501460f581b71e7500b60058011001a00d401b862f008a010401186e5000624a400b8143009200b40288779211a367c7b983bf07420e6c6cb40518c5e189c071848700a2396c227892c80a30db46ed83c91e0900b62f9800b008200b40228035006e18bc01186e50006189c008800d103201240148ef71ca601f410d871d0f6a01440718499090e3bd417085f680a3361c0288eee802f002c020802d008a00d401b862f00461b9400182810022003440c8627009200a4093827f0e7e408c16382cd097a018c00b8e531dde361c03e805180a206cc6cf9178802f013c00b872b1251005e2ac821b0e2e1c6c3948733002d00b6121852c802f0a8c0168d331ade3614047826101a6005c05a402d8ab203446ea83c90059018e77c8e5f1b1a3bfc03e825301a100f622a892512a223fc00b895480730d0c0454003824e01040058011001a050c40c8035006e18bc01180390502013c0248029000624b448c88ef11f624cc17a8909053e1cc438c8215007a13a400b8e69007624da01ec3751251000e0938041001600440068143103200d401b862f004600e40278049008a000c55a8a9f1322275c531807102da0bd40e78a1701ce018c69a4003808200dc317862700520a74001898105fa296c038874d0832020a001c1270082002c008800d0286206401a80370c5e008c01c804f0092011401480030c022a5c4e78071029a05b40b281cf0df2032c0738647154a065415f81a0800718bc0118039053a00f4048857b0c5e013c0348987139605b4049800300c6073c0738d34800703a40758002812718bc18f86830117181c01d85ac80d315ec14e862700d201c407582ff0e9a1c7410a8db71b6a001c88f875b050501a620c829d0c4e01a417f874d01071c7410a8d5880d310640a681650dfa1dc41d24063829a059437c864702da073c06180e70746065c2ff84551a7500f6027921d0ea210144db90bd00e205b450680cb039d00e6317804f14f629fc4908a57150a260c0a6807102ca) (ReplayFast.packedGroup 6 0x8e454d8a970bea441426a865c8047008403687510072007401480270fb6261c5508a5b0fce24a40188023139500a613d91f9240a13ec1ca4023954605340f98243111a01b43728a7b0d060b8c01181630552031407380c7025207da013c0210ea200e400e87db00da00b4013911123f5008e190864102da053435880ab039609742d4902315290076010875100da0114117804d003a2a8c1a186070b590076010801d1396261c49481f3005229ec01886ad0642008c010801d139613ac2728043152d013601880210ea200ec55186ad003a00a434184c9139624a44c381f314f6008e2c480c10c122a5a00ec0210ea201b4022822d0032013454e81fd0682008c1f5838702ea0b6400e82ce809b00840148a7b01022a8c3208929130e07cc01c803108360132011c3410eca464c011826b10322f52026c0810dfe078418f85f30edd00a6010875100da011411780390032194c134832d0052475418b805f000a028a022c02100ca1d42021c49b153900e6010806d0ea208ac03240218062008401c890b0536280c195835f128e43cc19a8fdd027e097415a403980620a7403c832b12460d7c87988b7127a250c47e81d704ba1fb2018c93f153e0084511807906562a34018902321e62be41af88b715e23d4483a89e4806324fc54f8021144601e41958a8d04ba0d7c87988b715e22be44f28321238500b601681f90c0e037c8d091fa805b0d0c16882d9022e000c0f7803b06dd00a6134832d02de00e406d4027810a06ba010c94b008600841af8f50804300a4010802d0c5e009a014c0210e720d7c014402da2ae0cac014402780420d7c5458af3116e43cc19a862d13c62bd41908eec804318bc02185211ea200b447888b721e646a419a802700621a443478359030607440109165063201341538045053629b46a28af6805b14847a8832b005a261445b90f300a225aa016c5211ea201541958739116e43cc19a8d45005a04fc4f3899d15f50156195873914b222dc87989c7030629ba028c1831345010e45b90f306be18bc19a91a906b21a4434781d1008623c4018802700520c74010916506320a9c022804d05362bdc4a68a6c809b246c02e8940808b29444a68a3a808742f422490a1043a010c4d18afb064a32545374043a046097485e821d0892010c5798a8b13c6267c8748a6a8087408c12e8449081e00b43f489e7138e35144b5402d930a2a3c6a28a5880532bc449e829b1499009e47e89e50536270a010ca8d12460a6c51f4011804e01ac081802700d6414c007802700d60ebc008806d008e0a3c0154011808e0044013806b037e15a414b4011804e00841478027003e011402380110aba1b4404e91f10051009e013802d22220042016c103005a009e0298026805f05f416740279ab2157407280ed1b120f3c6b8800f042e1c6c3998327004e35a2016c047002100a60728e7301a23ce2006c5430019009e2b582968043094c00740118022008439f826b01c600a407c84871e4e009c342838f05b6399c795800f004200a44978d93005e094c2ad82190e2e04240168ef30082386c03787b880830014396402d9e56175477181110561009e010801100520a848f84011804200b40078041008600240088041001e00b4010804300121b740108ef3001e00b4020804304b6312411880090ad2006403780051fce01447c887bb058e0ec401385a4808724bc64180f68083008431780a0804300a401080410b3e00d40d3404180520084016800f083e43cc3684029801200440048d93048600b400c80331e56399c12d9205005e15ac313863b0c6609042ab85d1225210da010c04304860084733908d05023c74020802904b239ac74940419de6399c1408d9300821c5c394827b22823a8c39b8f20808700fc010802ba3da09ec0ef829100561c52010cde51cce0a040078ef304a2010c01085850b8a001c795855b038900867338ef30042379478e800f04a20a0402640439cce003c7798251004237941408f1d0086013601482190e2e1c6c39187330dc23a4c12c8d9301d60a7a021c62f001e399c77982511bca00b401f8d9301d62422014c55b005100b6147802c806f426c7d982ae805b4354733801f001e00fc08a8d93215a02dc05d82531de600b47de8201099e047c07e806f01aa1cb401b87d5141a12645008a0b052a2812016c00f022a02f4733803f1b26094c0168f2921aa09f4076809d1e26142405791d280830704014c0331e550036033800d2222011c1bc837b08c21ec2006c041203e011c1bc8baf0e4a0dec2238055001a00a473a8e711cb236ec6fb8e7302c20f140d18e6d094e1412020d11100820de402a83ce80832ebc1bc804d008a0154223802f203e011c00482150e3e1bd4030806900860104782406980d236b471483c50e6a389432c8f6e80d3010403b8dee80c301846f980771e11013623680551e0e3d047a185d50ab6111c39a81c10cb21c743da85f90c4e11b402a804d0f0d0196008825a800f0194003856b00d101be6c981611c3501a60fd8543014d019e02a837880c70024008405f825e17fc03a4051866202fa019c00900c9007633d846f0012084c2f28bc30af601d2008c05300660194008836b2359004600e803f0022014c00c86c10af618cc143825e803b014c0198065038e01442d2824905b10046029801104f6))) (q (q (ReplayFast.packedGroup 4 0x6425b402780321a8a011c011083d0086008877e803f00443ab401d8022243200cc0190023435400e8011003e3c6200ec17f00420804029905b016e00dc0ac82010042014c01b801d20b6041c10786452136008c348815f0c4a016487f402384020084029803702fe0074107905b0399008600e820100a605dc1068020803b007416f802180a6133c00f808d00210076029819c802b014c5434013800a4812007c40f001d0026031803e800b167c00680090b9a173c0038181007e1a6405381df006a15ac125823f07a24092000c00501da00140098001075e01b406b902d1a82408c00a82011f7a2eb4144863700fe02dc331802e802709e4002801300da035c811801504fa2eb200ac1390021004e00290cf0d260d7c0ff80110676041409c817301b2004c0834005803a252c00e8009000a00fc0ce8a0a800b0074004900100da007400285b7003215dc10282ad007a2a8c00a8929153a05444e54005803a002403685b700321b14010849909362a5c1bc8577000e081431982ad0dae09bc3698529000a0cf429a873b08f100162db80152012142c388844d000a1f240dd4021803a0024800401d804200e452d801d154224a44c38023153a03746a24023804200e400e87db14b62a84308806d004e2a8c01486e514f61904011834118ce) (ReplayFast.packedGroup 3 0xb1c165800504d609a4020800b07d217ea003c007007e011c0154007800a1c540038bd50c5e00c401f800505b20d0c016831f0dca00040ce89b7002209748f68290802318bc0028a0702da190401482a7060a1d4c38487ed060201cc00880a9003900463178005140e012401240018002001c16a4001800e006c00882d104ee0d0401f8047003e408c00180050c4e0ea40a28399088e126c0f2830300020f3c0258157037d006e303834305a10046372862f000a000c09391ed0e2a00bc214803f05220674013813b04ba006a007c011001d006e008801a80630044027402f8022063a016c0110e8500a600884048033)) (q (ReplayFast.packedGroup 2 0x8401d850500f5001e002812500ad00161a180810c0e000424d8016800718ec002863304bd0006000800500ca000a000c0010ad604ba001c001000a1612000c6330c760004002825e8003001400780010b4200cc02d801880030014000862f004500060028001000e000c08b800b227e1a9a005c001000e) (ReplayFast.packedGroup 0 0x80050012000c0094005800e00140094007801a001c7e1803f002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26138 : (runProg 6 (evenMask 217) (s26138,get4 s26138 0) p26138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h92 h100 h102 h104 h108 h116 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26138 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4022,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),(R Z5211 u32 32),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2036,(R Z6174 u82 82),Z2036,Z2036⟩,⟨Z2997,(R Z7085 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z188 u76 76),Z4484,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1129,(R Z5657 u32 32),Z1129,Z1129⟩,⟨Z2189,(R Z6402 u92 92),Z2189,Z2189⟩,⟨(R u118 Z3223 118),(R Z7312 u88 88),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R Z401 u104 104),Z4762,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1447,Z5819,Z1447,Z1447⟩,⟨Z2393,(R Z6604 u104 104),Z2393,Z2393⟩,⟨Z3451,(R (R Z7660 u92 92) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4980 u32 32) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨(R u116 (R (R Z2696 u100 100) u114 114) 116),(R (R Z6799 u88 88) u104 104),(R u116 (R (R Z2696 u100 100) u114 114) 116),(R u116 (R (R Z2696 u100 100) u114 114) 116)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4080 u32 32) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R Z5273 u100 100),Z934,Z934⟩,⟨Z2104,(R (R Z6208 u82 82) u104 104),Z2104,Z2104⟩,⟨(R u127 Z3061 127),Z7136,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4536 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1204 u22 22) u32 32),(R (R Z5715 u32 32) u100 100),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6460 u92 92),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3259 127),(R Z7430 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4838 u32 32),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,Z5847,Z1510,Z1510⟩,⟨Z2454,(R Z6651 u104 104),Z2454,Z2454⟩,⟨Z3496,(R Z7741 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z702,(R (R Z5018 u76 76) u100 100),Z702,Z702⟩,⟨Z1831,(R Z6054 u92 92),Z1831,Z1831⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6863 u104 104),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4172,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z969,(R (R Z5454 u32 32) u100 100),Z969,Z969⟩,⟨Z2133,Z6262,Z2133,Z2133⟩,⟨(R u63 Z3128 63),(R (R Z7188 u82 82) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4636,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1277,(R Z5743 u32 32),Z1277,Z1277⟩,⟨Z2343,Z6531,Z2343,Z2343⟩,⟨(R u127 Z3296 127),(R (R Z7515 u88 88) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4866 u100 100),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5899 u88 88),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2518 49),Z6739,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3561,(R Z7819 u104 104),Z3561,Z3561⟩⟩,⟨⟨Z722,(R Z5091 u32 32),Z722,Z722⟩,⟨(R u38 Z1929 38),Z6088,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2852 127),(R Z6918 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4322,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1044 u22 22),(R Z5604 u32 32),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2164 108),Z6347,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3200,(R Z7244 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z344 79),Z4712,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1356,(R Z5771 u100 100),Z1356,Z1356⟩,⟨(R u38 Z2362 38),Z6566,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3357,(R Z7572 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z579,Z4896,Z579,Z579⟩,⟨Z1659,Z5971,Z1659,Z1659⟩,⟨(R u49 Z2606 49),(R Z6767 u92 92),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3633⟩,⟨⟨(R u79 Z750 79),(R Z5152 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2001,Z6132,Z2001,Z2001⟩,⟨(R u113 Z2943 113),(R Z6985 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4034,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5248 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2041 38),(R Z6184 u82 82),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u90 Z3007 90),(R Z7108 u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4512,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1153,(R Z5666 u100 100),Z1153,Z1153⟩,⟨(R u108 Z2218 108),Z6420,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3239 63),(R Z7333 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4773 u32 32),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1471,Z5825,Z1471,Z1471⟩,⟨(R Z2398 u102 102),Z6615,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3456,(R (R Z7672 u92 92) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z676,(R (R Z5004 u32 32) u76 76),Z676,Z676⟩,⟨Z1787,Z6026,Z1787,Z1787⟩,⟨(R u49 Z2719 49),(R (R Z6822 u92 92) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3706⟩⟩,⟨⟨⟨Z35,(R Z4098 u76 76),Z35,Z35⟩,⟨Z941,Z5289,Z941,Z941⟩,⟨Z2109,(R Z6218 u82 82),Z2109,Z2109⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7152 u104 104),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4544 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1247,(R Z5727 u32 32),Z1247,Z1247⟩,⟨Z2300,(R Z6470 u92 92),Z2300,Z2300⟩,⟨Z3264,(R Z7473 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z470,(R (R Z4849 u32 32) u100 100),Z470,Z470⟩,⟨(R u90 Z1527 90),Z5859,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2478,Z6670,Z2478,Z2478⟩,⟨Z3517,(R Z7750 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z708,(R Z5032 u76 76),Z708,Z708⟩,⟨(R u38 Z1873 38),Z6066,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),Z6880,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4184,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,(R Z5461 u32 32),Z973,Z973⟩,⟨Z2141,Z6278,Z2141,Z2141⟩,⟨(R u127 Z3153 127),(R (R (R Z7203 u82 82) u88 88) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4658,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1321 90),(R Z5748 u32 32),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2348,Z6538,Z2348,Z2348⟩,⟨(R u127 Z3300 127),(R Z7525 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4879,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1553,Z5915,Z1553,Z1553⟩,⟨(R u113 Z2532 113),Z6747,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3579⟩,⟨⟨(R u15 Z730 15),Z5122,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1937 38),(R Z6104 u82 82),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2883 u54 54),(R Z6951 u88 88),(R Z2883 u54 54),(R Z2883 u54 54)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4358,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u86 Z1051 86),(R Z5612 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2169,(R Z6362 u88 88),Z2169,Z2169⟩,⟨Z3209,(R Z7253 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z359,Z4728,Z359,Z359⟩,⟨Z1382,(R Z5778 u100 100),Z1382,Z1382⟩,⟨(R u38 Z2366 38),(R Z6574 u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3392,(R Z7633 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4910 u32 32) u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5978,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6772 u104 104),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3642⟩,⟨⟨(R u79 Z757 79),Z5165,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2019,Z6139,Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z7002 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5262 u32 32),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z2045 38),(R Z6195 u82 82),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3025 63),(R Z7112 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4522 u32 32),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),Z5683,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2225 108),Z6434,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3249 127),Z7349,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4782,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1491,Z5831,Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6628,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3464,Z7689,Z3464,Z3464⟩⟩,⟨⟨Z690,(R (R Z5009 u32 32) u76 76),Z690,Z690⟩,⟨(R Z1812 u100 100),Z6031,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6838,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4120 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z951,Z5303,Z951,Z951⟩,⟨Z2115,(R Z6232 u82 82),Z2115,Z2115⟩,⟨(R u116 Z3099 116),Z7162,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4551 u32 32),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1259 u26 26),(R Z5733 u32 32),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2326,(R Z6491 u92 92),Z2326,Z2326⟩,⟨(R u63 Z3269 63),(R (R Z7502 u88 88) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4855 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u86 Z1535 86),Z5865,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u108 Z2499 108),(R Z6717 u88 88),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3546,Z7765,Z3546,Z3546⟩⟩,⟨⟨Z714,(R Z5047 u76 76),Z714,Z714⟩,⟨Z1913,Z6072,Z1913,Z1913⟩,⟨(R u127 Z2834 127),(R (R Z6903 u82 82) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4210 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z981,(R Z5471 u100 100),Z981,Z981⟩,⟨Z2145,Z6306,Z2145,Z2145⟩,⟨(R u127 Z3164 127),(R (R Z7214 u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4680,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5761 u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2352,(R Z6543 u104 104),Z2352,Z2352⟩,⟨Z3323,(R (R Z7539 u88 88) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z531 15),Z4886,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5958,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3593⟩,⟨⟨(R u79 Z742 79),(R Z5142 u32 32),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1946 38),(R Z6114 u88 88),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2912,(R Z6971 u92 92),Z2912,Z2912⟩,Z3862⟩⟩,⟨⟨⟨Z159,(R Z4426 u32 32),Z159,Z159⟩,⟨(R u86 Z1058 86),Z5628,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2175 108),(R Z6370 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u118 Z3214 118),(R (R Z7272 u82 82) u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z372,(R (R Z4741 u76 76) u100 100),Z372,Z372⟩,⟨(R Z1392 u92 92),(R Z5783 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2377,Z6580,Z2377,Z2377⟩,⟨Z3412,(R Z7644 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4926 u32 32) u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5986,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6786 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3656⟩,⟨⟨(R u15 Z762 15),Z5169,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2027 u104 104),(R Z6144 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,(R Z7018 u104 104),Z2961,Z2961⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4062 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),(R Z5266 u32 32),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2049,(R Z6202 u82 82),Z2049,Z2049⟩,⟨(R u127 Z3050 127),Z7127,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4528 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1189,(R (R Z5711 u32 32) u100 100),Z1189,Z1189⟩,⟨(R u108 Z2274 108),(R Z6455 u92 92),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3253 127),(R Z7382 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4827 u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,Z5839,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6638 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3489,Z7708,Z3489,Z3489⟩⟩,⟨⟨Z694,(R (R Z5014 u76 76) u100 100),Z694,Z694⟩,⟨Z1817,Z6038,Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z6849 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4140,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,(R Z5432 u32 32),Z964,Z964⟩,⟨Z2122,(R Z6246 u92 92),Z2122,Z2122⟩,⟨(R u116 (R u108 Z3111 108) 116),(R Z7177 u82 82),(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4574 u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1265 90),(R Z5737 u32 32),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2331,(R Z6507 u104 104),Z2331,Z2331⟩,⟨(R u127 Z3292 127),(R (R Z7506 u88 88) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z492,(R Z4860 u100 100),Z492,Z492⟩,⟨(R u90 Z1539 90),Z5879,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2511 49),Z6727,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3555,(R Z7778 u104 104),Z3555,Z3555⟩⟩,⟨⟨Z718,(R Z5063 u100 100),Z718,Z718⟩,⟨(R Z1922 u102 102),Z6078,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6909 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4240,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1006 116),(R Z5588 u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2155,Z6326,Z2155,Z2155⟩,⟨Z3177,(R (R (R Z7231 u82 82) u92 92) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z335 79),Z4696,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5766 u100 100),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u38 Z2357 38),Z6548,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3328,(R (R Z7551 u88 88) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z556 79),Z4890,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5964 u82 82),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2549 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3604⟩,⟨⟨(R u79 Z746 79),(R Z5146 u32 32),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨(R u49 Z2927 49),(R (R Z6975 u92 92) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3873⟩⟩,⟨⟨⟨Z164,Z4456,Z164,Z164⟩,⟨(R u118 (R u86 Z1111 86) 118),Z5649,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2179,(R Z6386 u88 88),Z2179,Z2179⟩,⟨(R u118 Z3218 118),Z7303,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z378,(R Z4747 u76 76),Z378,Z378⟩,⟨Z1404,(R Z5787 u100 100),Z1404,Z1404⟩,⟨Z2384,Z6599,Z2384,Z2384⟩,⟨Z3433,(R Z7651 u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z647 79),(R Z4934 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z5994,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R u116 Z2680 116),(R Z6795 u88 88),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3675⟩,⟨⟨(R u79 Z786 79),Z5180,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2032 38),Z6156,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2989 u26 26),(R Z7052 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4006 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4024,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),(R Z5212 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2038,(R (R Z6178 u82 82) u88 88),Z2038,Z2038⟩,⟨(R u90 Z2998 90),(R (R Z7088 u88 88) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4496,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1130,(R Z5659 u32 32),Z1130,Z1130⟩,⟨(R Z2212 u44 44),Z6406,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3226,(R (R Z7313 u88 88) u104 104),Z3226,Z3226⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4764,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1452,Z5820,Z1452,Z1452⟩,⟨(R Z2395 u102 102),Z6607,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3452,(R Z7663 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4991 u32 32) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,Z6008,Z1770,Z1770⟩,⟨(R u116 (R (R Z2697 u100 100) u114 114) 116),(R Z6802 u88 88),(R u116 (R (R Z2697 u100 100) u114 114) 116),(R u116 (R (R Z2697 u100 100) u114 114) 116)⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4082 u76 76) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R Z5274 u100 100),Z935,Z935⟩,⟨Z2105,(R Z6210 u82 82),Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z7144,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4538 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1205 u22 22),(R (R Z5716 u32 32) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6462 u92 92),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3260 127),(R Z7446 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4839 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),Z5853,(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R Z2475 u44 44),(R Z6652 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3498,Z7742,Z3498,Z3498⟩⟩,⟨⟨Z704,(R (R Z5020 u76 76) u100 100),Z704,Z704⟩,⟨(R (R Z1843 u44 44) u52 52),Z6058,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6865 u104 104),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4174,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,(R Z5456 u32 32),Z970,Z970⟩,⟨Z2134,(R Z6266 u104 104),Z2134,Z2134⟩,⟨(R u63 Z3140 63),(R Z7191 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,Z4640,Z300,Z300⟩,⟨Z1280,(R Z5744 u32 32),Z1280,Z1280⟩,⟨Z2344,Z6534,Z2344,Z2344⟩,⟨(R u127 Z3297 127),(R Z7522 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4867 u100 100),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5903,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2524 49),Z6740,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,(R Z7829 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z723,(R Z5092 u100 100),Z723,Z723⟩,⟨(R u38 Z1931 38),Z6098,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2855,(R Z6920 u92 92),Z2855,Z2855⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4326 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1045 u22 22),(R Z5605 u32 32),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 Z2165 108),(R Z6350 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3201 u54 54),(R Z7248 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z346 79),Z4718,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1364,(R Z5774 u100 100),Z1364,Z1364⟩,⟨(R u38 Z2363 38),Z6567,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3359,(R Z7590 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z586,Z4898,Z586,Z586⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5974 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6768,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3637⟩,⟨⟨(R u79 Z751 79),(R Z5153 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2002,Z6134,Z2002,Z2002⟩,⟨(R u113 Z2946 113),Z6993,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5258 u32 32) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2042 38),(R (R Z6186 u82 82) u92 92),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u90 Z3010 90),(R Z7109 u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4514 u32 32) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1167,(R Z5668 u100 100),Z1167,Z1167⟩,⟨(R u108 Z2219 108),(R Z6422 u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3242 63),(R (R Z7336 u92 92) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z406,(R Z4774 u100 100),Z406,Z406⟩,⟨Z1478,Z5826,Z1478,Z1478⟩,⟨(R Z2399 u102 102),Z6616,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3458,(R Z7674 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z682,(R (R Z5005 u32 32) u76 76),Z682,Z682⟩,⟨Z1791,Z6027,Z1791,Z1791⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6825 u92 92),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4100 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z948,Z5293,Z948,Z948⟩,⟨Z2110,(R Z6219 u82 82),Z2110,Z2110⟩,⟨(R Z3093 u52 52),(R Z7154 u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z247,(R Z4546 u32 32),Z247,Z247⟩,⟨Z1248,(R Z5728 u32 32),Z1248,Z1248⟩,⟨Z2316,(R Z6472 u92 92),Z2316,Z2316⟩,⟨(R u63 Z3265 63),(R (R Z7489 u88 88) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z472,(R Z4851 u32 32),Z472,Z472⟩,⟨(R u86 Z1528 86),Z5861,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2479 u44 44),Z6671,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3519,(R Z7753 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z710,(R Z5038 u76 76),Z710,Z710⟩,⟨Z1897,Z6067,Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R Z6889 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3764⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4188,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z975,(R Z5463 u32 32),Z975,Z975⟩,⟨Z2142,Z6279,Z2142,Z2142⟩,⟨(R u127 Z3154 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4660,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1324 90),(R Z5749 u32 32),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2349,Z6539,Z2349,Z2349⟩,⟨Z3317,(R Z7527 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z517 15),Z4883,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5931,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6748 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3582⟩,⟨⟨(R u15 Z734 15),(R (R Z5138 u32 32) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1939 38),Z6106,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2884 u52 52),(R (R Z6952 u88 88) u104 104),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3859⟩⟩,⟨⟨⟨Z141,Z4362,Z141,Z141⟩,⟨(R u86 Z1052 86),(R Z5613 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2172,(R Z6363 u88 88),Z2172,Z2172⟩,⟨Z3210,(R (R Z7258 u82 82) u104 104),Z3210,Z3210⟩⟩,⟨⟨Z365,(R Z4733 u76 76),Z365,Z365⟩,⟨(R Z1388 u92 92),(R Z5779 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2367,(R Z6575 u104 104),Z2367,Z2367⟩,⟨Z3393,(R Z7635 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z618,(R (R Z4911 u76 76) u100 100),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5979,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6778,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3644⟩,⟨⟨Z758,Z5166,Z758,Z758⟩,⟨Z2022,Z6140,Z2022,Z2022⟩,⟨(R u113 Z2955 113),(R Z7009 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5263 u32 32),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z2046 38),(R Z6196 u82 82),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3037 63),(R Z7114 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4524 u32 32),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1179 u88 88),Z5689,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,Z6447,Z2241,Z2241⟩,⟨(R u127 Z3250 127),(R Z7355 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4783,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,Z5832,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6630 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3465,(R Z7690 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z691,(R (R Z5010 u32 32) u76 76),Z691,Z691⟩,⟨(R Z1813 u100 100),(R Z6034 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6841 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4122,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,Z5306,Z952,Z952⟩,⟨Z2116,Z6234,Z2116,Z2116⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7169,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4552 u32 32),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1260 u26 26),(R Z5734 u32 32),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2327,(R Z6492 u92 92),Z2327,Z2327⟩,⟨(R u63 Z3270 63),(R (R Z7503 u88 88) u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4856 u32 32),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1536,Z5866,Z1536,Z1536⟩,⟨(R Z2504 u104 104),(R Z6719 u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3547,(R Z7769 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z715,(R Z5048 u76 76),Z715,Z715⟩,⟨(R Z1918 u102 102),(R Z6074 u104 104),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),(R (R Z6905 u82 82) u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4212 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z982,(R Z5472 u100 100),Z982,Z982⟩,⟨Z2146,Z6310,Z2146,Z2146⟩,⟨(R u127 Z3165 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4684,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5762 u100 100),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u38 Z2353 38),(R Z6544 u104 104),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3324,(R Z7542 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z550 79),Z4887,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5959,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6754 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3595⟩,⟨⟨(R u79 Z743 79),(R Z5143 u32 32),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u38 Z1948 38) u54 54),Z6118,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u49 Z2917 49),(R Z6972 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3863⟩⟩,⟨⟨⟨Z160,(R Z4428 u32 32),Z160,Z160⟩,⟨Z1063,Z5634,Z1063,Z1063⟩,⟨(R u108 Z2176 108),(R (R Z6374 u88 88) u104 104),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3215,(R (R Z7274 u82 82) u104 104),Z3215,Z3215⟩⟩,⟨⟨Z374,(R Z4744 u76 76),Z374,Z374⟩,⟨Z1393,(R Z5784 u100 100),Z1393,Z1393⟩,⟨Z2378,Z6586,Z2378,Z2378⟩,⟨Z3417,(R (R Z7645 u92 92) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z634 15),(R Z4930 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨(R u113 Z2635 113),Z6792,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3661⟩,⟨⟨(R u15 Z763 15),Z5173,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2028 u104 104),Z6146,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,(R Z7021 u104 104),Z2965,Z2965⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4072 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5267 u32 32),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2050,(R Z6204 u82 82),Z2050,Z2050⟩,⟨(R u127 Z3051 127),(R Z7130 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4530 u32 32),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1192,(R (R Z5712 u32 32) u100 100),Z1192,Z1192⟩,⟨(R u108 Z2280 108),(R Z6456 u92 92),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3254 127),Z7419,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4828 u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,Z5840,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6639 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3491,(R Z7714 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z695,(R (R Z5015 u76 76) u100 100),Z695,Z695⟩,⟨Z1819,Z6042,Z1819,Z1819⟩,⟨(R u113 Z2745 113),Z6852,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4146 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z965,(R Z5433 u100 100),Z965,Z965⟩,⟨Z2125,Z6250,Z2125,Z2125⟩,⟨(R u116 (R u108 Z3114 108) 116),(R Z7178 u82 82),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4582 u100 100),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1267 90),(R Z5738 u32 32),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2338,Z6510,Z2338,Z2338⟩,⟨(R u127 Z3293 127),(R (R Z7508 u88 88) u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4861 u100 100),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u86 Z1540 86),Z5883,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2512 49),Z6730,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3557,(R Z7781 u104 104),Z3557,Z3557⟩⟩,⟨⟨Z719,Z5068,Z719,Z719⟩,⟨(R u38 Z1925 38),Z6079,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2847 127),(R (R Z6910 u82 82) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4244,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R Z5598 u32 32) u100 100),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2156,Z6334,Z2156,Z2156⟩,⟨Z3196,(R (R Z7232 u82 82) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z340 79),Z4698,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R Z5768 u100 100),Z1341,Z1341⟩,⟨Z2358,Z6554,Z2358,Z2358⟩,⟨Z3352,(R Z7553 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z557 79),Z4892,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5966,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2550 49),(R Z6760 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3613⟩,⟨⟨(R u79 Z747 79),(R Z5147 u32 32),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1978,Z6127,Z1978,Z1978⟩,⟨(R u49 Z2930 49),(R Z6976 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3874⟩⟩,⟨⟨⟨Z165,Z4468,Z165,Z165⟩,⟨(R u118 (R u86 Z1112 86) 118),(R (R Z5653 u32 32) u100 100),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2180,(R Z6387 u88 88),Z2180,Z2180⟩,⟨(R u118 Z3220 118),(R Z7307 u88 88),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z380,(R Z4757 u32 32),Z380,Z380⟩,⟨Z1414,(R Z5788 u100 100),Z1414,Z1414⟩,⟨Z2386,Z6600,Z2386,Z2386⟩,⟨Z3434,(R (R Z7653 u92 92) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z648 79),(R Z4936 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5995,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R u116 Z2682 116),(R Z6796 u88 88),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3680⟩,⟨⟨(R u79 Z787 79),Z5183,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z2033 38),Z6166,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2990 u26 26),Z7067,(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4008 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4028,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z810 u76 76),(R Z5236 u32 32),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2039,(R Z6182 u82 82),Z2039,Z2039⟩,⟨(R u90 Z3001 90),(R Z7091 u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z190 u100 100),Z4500,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1132,(R Z5660 u32 32),Z1132,Z1132⟩,⟨(R Z2214 u44 44),Z6410,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3234 63),(R Z7316 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4769,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1469,Z5823,Z1469,Z1469⟩,⟨(R Z2396 u102 102),Z6608,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3454,(R (R Z7667 u92 92) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4992 u76 76) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1772,Z6013,Z1772,Z1772⟩,⟨(R u116 (R (R Z2699 u100 100) u114 114) 116),(R Z6806 u92 92),(R u116 (R (R Z2699 u100 100) u114 114) 116),(R u116 (R (R Z2699 u100 100) u114 114) 116)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,(R Z5276 u100 100),Z939,Z939⟩,⟨Z2107,(R Z6211 u82 82),Z2107,Z2107⟩,⟨(R u127 Z3063 127),(R Z7145 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4540 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5725 u32 32),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z6466 u92 92) u104 104),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3261 127),Z7464,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z455,Z4842,Z455,Z455⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z5854,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R Z2476 u44 44),Z6658,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3500,Z7744,Z3500,Z3500⟩⟩,⟨⟨Z706,(R Z5030 u76 76),Z706,Z706⟩,⟨(R (R Z1844 u44 44) u52 52),Z6062,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),(R Z6868 u104 104),(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4176,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R Z5457 u32 32),Z971,Z971⟩,⟨Z2135,(R Z6267 u104 104),Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4644,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1287,(R Z5746 u32 32),Z1287,Z1287⟩,⟨Z2345,Z6535,Z2345,Z2345⟩,⟨(R u127 Z3298 127),(R Z7523 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4876,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 Z1545 90),(R Z5907 u92 92),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2530 113),(R Z6741 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3575,Z7839,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z726 15),(R Z5116 u32 32),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1933 38),Z6099,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2859,(R (R Z6947 u88 88) u92 92),Z2859,Z2859⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4328 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),(R Z5606 u32 32),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2166 108),(R (R Z6354 u88 88) u92 92),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3202 u54 54),(R Z7249 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z353,Z4720,Z353,Z353⟩,⟨Z1366,(R Z5775 u100 100),Z1366,Z1366⟩,⟨Z2364,Z6568,Z2364,Z2364⟩,⟨Z3375,(R Z7612 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z587 u44 44),Z4899,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5975 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6769,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3639⟩,⟨⟨(R u79 Z752 79),(R Z5154 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2015,Z6136,Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R Z6994 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4036,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5260 u32 32),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z2043 38),(R Z6190 u82 82),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R Z3012 u114 114),(R Z7110 u92 92),(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z194,(R (R Z4515 u32 32) u100 100),Z194,Z194⟩,⟨Z1168,(R Z5669 u100 100),Z1168,Z1168⟩,⟨(R u108 Z2223 108),(R Z6423 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3247 63),Z7344,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4780,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1479,Z5827,Z1479,Z1479⟩,⟨(R Z2400 u102 102),Z6626,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3460,(R Z7677 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z688,(R (R Z5007 u32 32) u76 76),Z688,Z688⟩,⟨Z1808,Z6028,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6828 u92 92),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4108 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z949,Z5294,Z949,Z949⟩,⟨Z2112,(R Z6230 u82 82),Z2112,Z2112⟩,⟨(R Z3094 u44 44),(R Z7157 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4548 u32 32),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1256 u26 26),(R Z5729 u32 32),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2318,(R Z6478 u92 92),Z2318,Z2318⟩,⟨(R u63 Z3266 63),(R Z7493 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4852 u32 32),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5863,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u108 Z2492 108),Z6698,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3521,Z7755,Z3521,Z3521⟩⟩,⟨⟨Z712,(R Z5040 u76 76),Z712,Z712⟩,⟨Z1911,Z6070,Z1911,Z1911⟩,⟨(R u63 Z2820 63),(R Z6894 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3765⟩⟩,⟨⟨⟨Z88,Z4206,Z88,Z88⟩,⟨Z976,(R Z5469 u100 100),Z976,Z976⟩,⟨Z2143,Z6290,Z2143,Z2143⟩,⟨(R u127 Z3162 127),(R (R Z7207 u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4666,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1333 90),(R Z5751 u32 32),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u38 Z2350 38),Z6540,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3318,(R Z7530 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z518 15),Z4884,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5951,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6749 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3585⟩,⟨⟨(R u15 Z737 15),(R Z5140 u32 32),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1942 38),Z6107,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u118 (R u116 Z2886 116) 118),(R Z6953 u88 88),(R u118 (R u116 Z2886 116) 118),(R u118 (R u116 Z2886 116) 118)⟩,Z3860⟩⟩,⟨⟨⟨Z150,Z4366,Z150,Z150⟩,⟨(R u86 Z1053 86),(R Z5614 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2173 108),(R Z6366 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u118 Z3211 118),(R (R Z7265 u82 82) u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z366,(R Z4734 u76 76),Z366,Z366⟩,⟨(R Z1389 u92 92),(R Z5781 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u38 Z2368 38),Z6578,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3395,(R (R Z7636 u92 92) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z621 15),(R Z4924 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5982 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6779 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3651⟩,⟨⟨(R u15 Z759 15),Z5167,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2024 u104 104),(R Z6142 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z7012,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5264 u32 32),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2047,(R Z6198 u82 82),Z2047,Z2047⟩,⟨(R u127 Z3045 127),(R Z7117 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4526 u32 32),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1180 u88 88),(R (R Z5709 u32 32) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2269 108),(R Z6450 u92 92),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3251 127),Z7373,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4802 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,Z5833,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6631 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3467,Z7693,Z3467,Z3467⟩⟩,⟨⟨Z692,(R (R Z5011 u32 32) u76 76),Z692,Z692⟩,⟨(R Z1814 u100 100),(R Z6035 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2739 113),Z6847,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4124,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,Z5309,Z960,Z960⟩,⟨Z2119,(R Z6238 u88 88),Z2119,Z2119⟩,⟨(R u116 Z3108 116),(R (R Z7174 u82 82) u88 88),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4562 u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1262 90),(R Z5735 u32 32),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2329,Z6494,Z2329,Z2329⟩,⟨(R u63 Z3272 63),(R (R Z7504 u88 88) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4857 u32 32),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5870,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2509 49),Z6721,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3551,Z7772,Z3551,Z3551⟩⟩,⟨⟨Z716,(R Z5053 u76 76),Z716,Z716⟩,⟨(R Z1919 u102 102),(R Z6075 u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6907 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4224,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z984,Z5484,Z984,Z984⟩,⟨Z2153,Z6311,Z2153,Z2153⟩,⟨(R u127 Z3166 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4692,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5764 u100 100),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2354,Z6546,Z2354,Z2354⟩,⟨Z3325,(R (R Z7546 u88 88) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z551 79),Z4888,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5960,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),(R Z6755 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3596⟩,⟨⟨(R u79 Z744 79),(R Z5144 u32 32),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u38 Z1949 38) u54 54),(R Z6122 u92 92),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u49 Z2920 49),(R Z6973 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3866⟩⟩,⟨⟨⟨Z161,Z4440,Z161,Z161⟩,⟨Z1075,Z5643,Z1075,Z1075⟩,⟨(R u108 Z2177 108),(R (R Z6375 u88 88) u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3216,(R (R Z7277 u82 82) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z375,(R Z4745 u76 76),Z375,Z375⟩,⟨Z1402,(R Z5785 u100 100),Z1402,Z1402⟩,⟨Z2380,Z6587,Z2380,Z2380⟩,⟨Z3418,(R Z7646 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z645 79),(R Z4931 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1723 38),Z5991,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2636 113),(R Z6793 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3671⟩,⟨⟨(R u15 Z765 15),Z5174,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2029,Z6147,Z2029,Z2029⟩,⟨Z2977,(R (R Z7041 u82 82) u92 92),Z2977,Z2977⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4076 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,(R Z5269 u100 100),Z917,Z917⟩,⟨Z2083,(R (R Z6206 u82 82) u104 104),Z2083,Z2083⟩,⟨(R u127 Z3056 127),Z7131,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4532 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,(R (R Z5713 u32 32) u100 100),Z1201,Z1201⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6458 u92 92),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3256 127),(R Z7424 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4831,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,Z5843,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6640 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3493,(R Z7734 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z696,(R (R Z5016 u76 76) u100 100),Z696,Z696⟩,⟨Z1822,(R Z6046 u88 88),Z1822,Z1822⟩,⟨(R u118 Z2781 118),Z6855,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4148 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z966,(R Z5443 u32 32),Z966,Z966⟩,⟨Z2130,Z6254,Z2130,Z2130⟩,⟨Z3124,(R (R Z7181 u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u86 Z287 86),Z4628,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1268 90),(R Z5739 u32 32),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2341,Z6518,Z2341,Z2341⟩,⟨(R u127 Z3294 127),(R (R Z7511 u88 88) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4864 u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u86 Z1541 86),Z5891,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2514 49),(R Z6731 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3559,(R Z7797 u104 104),Z3559,Z3559⟩⟩,⟨⟨Z720,Z5069,Z720,Z720⟩,⟨(R u38 Z1926 38),Z6086,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2849 127),(R Z6911 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4250,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R Z5601 u32 32),Z1023,Z1023⟩,⟨(R Z2157 u44 44),Z6335,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3198 u54 54),(R (R Z7234 u82 82) u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z341 79),Z4700,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,(R Z5769 u100 100),Z1343,Z1343⟩,⟨(R u38 Z2359 38),Z6555,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3353,(R Z7556 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R Z562 u76 76),Z4893,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1656 u88 88),Z5967,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2551 49),(R Z6763 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3620⟩,⟨⟨(R u79 Z748 79),(R Z5149 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1989,Z6130,Z1989,Z1989⟩,⟨(R u49 Z2932 49),(R Z6978 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩⟩,⟨⟨⟨Z173,(R Z4470 u32 32),Z173,Z173⟩,⟨(R u118 (R u86 Z1122 86) 118),(R Z5655 u32 32),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2181,(R Z6398 u88 88),Z2181,Z2181⟩,⟨(R u118 Z3221 118),(R (R Z7308 u88 88) u92 92),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z390,(R Z4758 u100 100),Z390,Z390⟩,⟨(R (R Z1416 u26 26) u32 32),Z5817,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2387,(R Z6602 u104 104),Z2387,Z2387⟩,⟨Z3436,(R Z7656 u92 92),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4955 u32 32) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6002 u104 104),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u116 Z2691 116),(R Z6797 u88 88),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3682⟩,⟨⟨(R u79 Z788 79),Z5186,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z2034 38),Z6167,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2992,Z7081,Z2992,Z2992⟩,(R Z4012 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4032,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5247 u32 32),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2040,(R Z6183 u82 82),Z2040,Z2040⟩,⟨(R u90 Z3004 90),(R Z7094 u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4504,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1135,(R Z5662 u32 32),Z1135,Z1135⟩,⟨(R u108 Z2217 108),Z6412,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3235 63),Z7328,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4771,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1470,Z5824,Z1470,Z1470⟩,⟨Z2397,Z6614,Z2397,Z2397⟩,⟨Z3455,(R (R Z7669 u92 92) u104 104),Z3455,Z3455⟩⟩,⟨⟨Z671,(R (R (R Z5002 u32 32) u76 76) u100 100),Z671,Z671⟩,⟨Z1785,Z6014,Z1785,Z1785⟩,⟨Z2700,(R Z6819 u92 92),Z2700,Z2700⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4094 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,Z5288,Z940,Z940⟩,⟨Z2108,(R Z6212 u82 82),Z2108,Z2108⟩,⟨Z3071,Z7151,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z238 65),(R Z4542 u32 32),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R Z5726 u32 32),Z1235,Z1235⟩,⟨Z2295,(R (R Z6467 u92 92) u104 104),Z2295,Z2295⟩,⟨(R u127 Z3263 127),(R Z7470 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z459,Z4845,Z459,Z459⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),Z5857,(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R Z2477 u44 44),Z6659,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3506,(R Z7748 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z707,(R Z5031 u76 76),Z707,Z707⟩,⟨Z1871,Z6063,Z1871,Z1871⟩,⟨Z2806,Z6870,Z2806,Z2806⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4180,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,(R Z5460 u32 32),Z972,Z972⟩,⟨Z2136,Z6270,Z2136,Z2136⟩,⟨(R u127 Z3152 127),(R (R Z7202 u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4648,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1320 90),(R Z5747 u32 32),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2347,Z6536,Z2347,Z2347⟩,⟨(R u127 Z3299 127),(R (R Z7524 u88 88) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z512,Z4877,Z512,Z512⟩,⟨(R u86 Z1546 86),Z5911,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2531 113),Z6744,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3578⟩,⟨⟨(R u15 Z728 15),(R Z5117 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1935 38),(R Z6102 u82 82),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R (R Z2880 u52 52) u54 54),(R Z6949 u88 88),(R (R Z2880 u52 52) u54 54),(R (R Z2880 u52 52) u54 54)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4354,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),(R Z5607 u32 32),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2168,(R Z6358 u88 88),Z2168,Z2168⟩,⟨(R u118 Z3208 118),(R (R Z7250 u82 82) u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z356,Z4724,Z356,Z356⟩,⟨Z1381,(R Z5777 u100 100),Z1381,Z1381⟩,⟨(R u38 Z2365 38),Z6572,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3378,(R Z7614 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z588 u44 44),Z4900,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5976 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6770,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3641⟩,⟨⟨(R u79 Z754 79),(R Z5155 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2016,Z6138,Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z6997,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5261 u32 32),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z2044 38),(R Z6194 u82 82),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3024 63),(R (R Z7111 u92 92) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4516 u32 32) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),(R Z5670 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2224 108),Z6426,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3248 127),(R Z7346 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4781,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1490,Z5828,Z1490,Z1490⟩,⟨Z2401,Z6627,Z2401,Z2401⟩,⟨Z3463,(R Z7684 u92 92),Z3463,Z3463⟩⟩,⟨⟨Z689,(R (R Z5008 u32 32) u76 76),Z689,Z689⟩,⟨Z1809,Z6030,Z1809,Z1809⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6835,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4112 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z950,Z5297,Z950,Z950⟩,⟨Z2113,(R Z6231 u82 82),Z2113,Z2113⟩,⟨(R (R Z3096 u44 44) u52 52),Z7159,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4550 u32 32),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1257 u26 26),(R Z5731 u32 32),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2319,(R Z6490 u92 92),Z2319,Z2319⟩,⟨(R u63 Z3267 63),(R (R Z7494 u88 88) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4853 u32 32),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u86 Z1534 86),Z5864,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u108 Z2493 108),Z6699,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3536,Z7758,Z3536,Z3536⟩⟩,⟨⟨Z713,(R Z5044 u76 76),Z713,Z713⟩,⟨Z1912,Z6071,Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6900,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4208,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,(R Z5470 u100 100),Z978,Z978⟩,⟨Z2144,Z6291,Z2144,Z2144⟩,⟨(R u127 Z3163 127),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4678,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5752 u32 32),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2351,(R Z6542 u104 104),Z2351,Z2351⟩,⟨Z3320,(R (R Z7532 u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z519 15),Z4885,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5954,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3589⟩,⟨⟨(R u15 Z741 15),(R Z5141 u32 32),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u38 Z1945 38) u54 54),Z6110,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u118 (R u116 Z2896 116) 118),(R Z6955 u88 88),(R u118 (R u116 Z2896 116) 118),(R u118 (R u116 Z2896 116) 118)⟩,Z3861⟩⟩,⟨⟨⟨Z158,Z4424,Z158,Z158⟩,⟨(R u86 Z1057 86),(R Z5616 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2174 108),(R Z6367 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u118 Z3212 118),(R Z7268 u82 82),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z369,(R (R Z4740 u32 32) u76 76),Z369,Z369⟩,⟨(R Z1390 u92 92),(R Z5782 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2375,Z6579,Z2375,Z2375⟩,⟨Z3399,(R Z7643 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z622 15),(R Z4925 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5984 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6781 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3654⟩,⟨⟨(R u15 Z760 15),Z5168,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2025 u104 104),(R Z6143 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7016 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3930 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4052 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5265 u32 32),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2048,(R Z6200 u82 82),Z2048,Z2048⟩,⟨(R u127 Z3049 127),(R Z7121 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4527 u32 32),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1188,(R (R Z5710 u32 32) u100 100),Z1188,Z1188⟩,⟨(R u108 Z2271 108),(R Z6454 u92 92),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3252 127),(R Z7379 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4803 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,Z5834,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6632 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3488,(R Z7705 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z693,(R (R Z5013 u76 76) u100 100),Z693,Z693⟩,⟨(R Z1815 u100 100),(R Z6036 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),Z6848,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4130,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,Z5431,Z961,Z961⟩,⟨Z2121,Z6242,Z2121,Z2121⟩,⟨(R u108 Z3109 108),(R (R Z7176 u82 82) u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4564 u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1264 90),(R Z5736 u32 32),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2330,Z6495,Z2330,Z2330⟩,⟨(R u127 Z3291 127),(R (R (R Z7505 u88 88) u92 92) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4858 u32 32),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1538 90),Z5875,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2510 49),(R Z6724 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3553,(R Z7776 u104 104),Z3553,Z3553⟩⟩,⟨⟨Z717,(R Z5062 u32 32),Z717,Z717⟩,⟨(R Z1920 u102 102),(R Z6076 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6908 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4238,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z987,(R Z5587 u32 32),Z987,Z987⟩,⟨Z2154,(R Z6323 u104 104),Z2154,Z2154⟩,⟨Z3175,(R (R Z7230 u82 82) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z334 79),Z4694,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5765 u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u38 Z2356 38),Z6547,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3327,(R (R Z7548 u88 88) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z555 79),Z4889,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5962 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z6756 u82 82),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,Z3602⟩,⟨⟨(R u79 Z745 79),(R Z5145 u32 32),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z6124 u92 92),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u49 Z2921 49),(R Z6974 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3868⟩⟩,⟨⟨⟨Z162,Z4442,Z162,Z162⟩,⟨(R u86 Z1110 86),Z5644,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2178 108),(R Z6378 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u118 Z3217 118),(R Z7293 u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z377,(R Z4746 u76 76),Z377,Z377⟩,⟨Z1403,(R Z5786 u100 100),Z1403,Z1403⟩,⟨Z2381,Z6598,Z2381,Z2381⟩,⟨Z3420,(R Z7648 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z646 79),(R Z4932 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1736,Z5992,Z1736,Z1736⟩,⟨(R u116 Z2678 116),(R (R Z6794 u88 88) u92 92),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3672⟩,⟨⟨(R u15 Z767 15),Z5179,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z2031 38),Z6155,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z2987 u26 26),(R (R Z7046 u82 82) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4078 u32 32) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,(R Z5270 u100 100),Z922,Z922⟩,⟨Z2084,(R (R Z6207 u82 82) u104 104),Z2084,Z2084⟩,⟨(R u127 Z3057 127),Z7133,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4534 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5714 u32 32) u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6459 u92 92),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3257 127),(R (R Z7427 u92 92) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4833,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,Z5844,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6650 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3495,Z7740,Z3495,Z3495⟩⟩,⟨⟨Z697,(R (R Z5017 u76 76) u100 100),Z697,Z697⟩,⟨Z1825,Z6050,Z1825,Z1825⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6862,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4160,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z967,(R Z5444 u100 100),Z967,Z967⟩,⟨Z2131,Z6256,Z2131,Z2131⟩,⟨(R u63 Z3127 63),(R Z7184 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4634,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 Z1271 90),(R Z5742 u32 32),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2342,Z6519,Z2342,Z2342⟩,⟨(R u127 Z3295 127),(R Z7512 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z503,(R Z4865 u100 100),Z503,Z503⟩,⟨Z1542,Z5895,Z1542,Z1542⟩,⟨(R u49 Z2515 49),(R Z6736 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3560,(R Z7799 u104 104),Z3560,Z3560⟩⟩,⟨⟨Z721,Z5072,Z721,Z721⟩,⟨(R u38 Z1928 38),Z6087,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2850 127),(R Z6916 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4318,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,(R Z5603 u32 32),Z1037,Z1037⟩,⟨(R u108 Z2163 108),Z6346,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3199 u54 54),(R (R Z7237 u82 82) u92 92),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z343 79),Z4710,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1355,(R Z5770 u100 100),Z1355,Z1355⟩,⟨Z2361,Z6556,Z2361,Z2361⟩,⟨Z3355,(R Z7563 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z573,Z4894,Z573,Z573⟩,⟨(R (R Z1657 u88 88) u92 92),Z5970,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2594,(R Z6765 u88 88),Z2594,Z2594⟩,Z3632⟩,⟨⟨(R u79 Z749 79),(R Z5151 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1999,Z6131,Z1999,Z1999⟩,⟨(R u113 Z2940 113),(R Z6981 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3876⟩⟩,⟨⟨⟨Z179,(R Z4472 u32 32),Z179,Z179⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5656 u32 32),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2187,(R Z6399 u88 88),Z2187,Z2187⟩,⟨Z3222,(R Z7310 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R Z400 u88 88),Z4761,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5818,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2390,(R Z6603 u104 104),Z2390,Z2390⟩,⟨Z3437,(R Z7659 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4956 u76 76) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6003 u104 104),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),(R Z6798 u88 88),(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,Z3683⟩,⟨⟨(R u79 Z792 79),Z5189,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2035,(R Z6170 u82 82),Z2035,Z2035⟩,⟨(R u90 Z2995 90),(R (R Z7083 u88 88) u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4020⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26138 ok26138)
