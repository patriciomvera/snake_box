import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s28084 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 1135002771930857496) (lf 100617059377319) (lf 100617059377319)) (node (lf 100949364644900102929465358) (lf 909808494965243924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177963) (lf 118757188632596) (lf 16175177963) (lf 16175177963))) (node (node (lf 92368171745412) (lf 878297594512916496) (lf 92368171745412) (lf 92368171745412)) (node (lf 1071961176664260774) (lf 8855446047466539712540) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672078421) (lf 12617244732) (lf 64327672078421) (lf 64327672078421)) (node (lf 139104664576213) (lf 108856349229092) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 1008913530592428078) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 7600923345159537033262) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331803290) (lf 1062972120223285308) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224719037) (lf 118759201898546) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478164998020239958036) (lf 864770297587499024) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 11806492703664705568800) (lf 8043735292514105196622) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 1099008066416705644) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 846774592655032370) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 1008922871206674456) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843434513) (lf 1564708) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 1098959680723943444) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611119755) (lf 117658683621400) (lf 11611119755) (lf 11611119755)) (node (lf 4094107699) (lf 119858042454056) (lf 4094107699) (lf 4094107699)) (node (lf 134704738771141) (lf 15839256684) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 945870276460675108) (lf 16577880247) (lf 16577880247))) (node (node (lf 954848892909928580) (lf 963872585778118714) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738222026797) (lf 8265105215404137693238) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 936857586962661446) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 111063291478076) (lf 909407) (lf 909407))) (node (node (lf 188431) (lf 95667175669776) (lf 188431) (lf 188431)) (node (lf 1459221259480481796) (lf 9298167937122211463254) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274567) (lf 7674593206973476683784) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 114355383959608) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1220741) (lf 3260771) (lf 1220741) (lf 1220741)) (node (lf 25841543503883) (lf 7822203199355556839452) (lf 25841543503883) (lf 25841543503883)) (node (lf 1080987069898670224) (lf 122609640030244) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577380161132323242064) (lf 945837291782946836) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154255887) (lf 1008913529384468508) (lf 3154255887) (lf 3154255887)) (node (lf 7852236837) (lf 9297978762848117375020) (lf 7852236837) (lf 7852236837)) (node (lf 119311441649815) (lf 972882534818578482) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753864818904) (lf 114360350015526) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 963870385950048390) (lf 14227767331) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107757) (lf 119859653066816) (lf 8389107757) (lf 8389107757)) (node (lf 123709622460577) (lf 111057050501194) (lf 123709622460577) (lf 123709622460577)) (node (lf 9445859000902036996286) (lf 129755660517446) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564815) (lf 8265096187314162008080) (lf 1564815) (lf 1564815)) (node (lf 1035945575865442498) (lf 882810539452432392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1621357445551800360) (lf 882780298319167496) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3424567) (lf 9003074065242245660740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 116558702215196) (lf 59926403964965) (lf 59926403964965)) (node (lf 8043744303020015894674) (lf 11409285162) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7718199347) (lf 13556596772) (lf 7718199347) (lf 7718199347))) (node (node (lf 1225023081257508878) (lf 837764099630121004) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 1107989974220062870) (lf 123156845821996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 127550328922168) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072701) (lf 108863060230186) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 1080977173353726030) (lf 6107144219) (lf 6107144219)) (node (lf 9298023808194401632412) (lf 138552290541646) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876131) (lf 972892974609006674) (lf 1876131) (lf 1876131)) (node (lf 17248952513) (lf 129756868477016) (lf 17248952513) (lf 17248952513))) (node (node (lf 15100813469) (lf 927833887449874456) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 122605478903828) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726091) (lf 972858889278357524) (lf 15906726091) (lf 15906726091)) (lf 3227973)))) (node (node (node (node (lf 155655) (lf 3260753) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 12885426200) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717255) (lf 945837291984273428) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175177957) (lf 134150351650836) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033517067) (lf 927848735286345744) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 7084324435803647606824) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 13556768842) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461525) (lf 118753161838628) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161436819) (lf 13087719478) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393267) (lf 123156980039726) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 1004417079266902084) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131196) (lf 13153894456) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805813397) (lf 7084252365015470014480) (lf 10805813397) (lf 10805813397)) (node (lf 140750441922720) (lf 8265123242996786741326) (lf 140750441922720) (lf 140750441922720)) (node (lf 7852564517) (lf 666607517815701512) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 882808885621522488) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 1135026961187029016) (lf 57728185999397) (lf 57728185999397)) (node (lf 1513271052884099088) (lf 122607492284452) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194287) (lf 846758099980615700) (lf 16175194287) (lf 16175194287))) (node (node (lf 11611021445) (lf 756694358065217564) (lf 11611021445) (lf 11611021445)) (node (lf 4094058533) (lf 7822347321140702724136) (lf 4094058533) (lf 4094058533)) (node (lf 1098997070630109380) (lf 16376389748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577896681) (lf 1098992666072973348) (lf 16577896681) (lf 16577896681))) (node (node (lf 116558702747780) (lf 1008913531397734458) (lf 116558702747780) (lf 116558702747780)) (node (lf 4094124061) (lf 8265006138411358617658) (lf 4094124061) (lf 4094124061)) (node (lf 778319) (lf 108858027245638) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 129754989428796) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 105562780467216) (lf 1319067) (lf 1319067)) (node (lf 14295801989) (lf 860268901815189512) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 765686707202113544) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 1098997064119550008) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (node (lf 129204361732267) (lf 7084387479601361141788) (lf 129204361732267) (lf 129204361732267)) (node (lf 102157552558725185994768402) (lf 127550328922148) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192074449) (lf 1062930883168403476) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956871) (lf 774711505823563816) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 8043618180232095678508) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1098983324385181746) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 129753513033766) (lf 8389615675) (lf 8389615675))) (node (node (lf 48929945329673) (lf 14362894422) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557187741) (lf 7822347334334842257472) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564843680) (lf 1099000918181838922) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067521) (lf 134153975529546) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830105) (lf 774704900767711256) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 909832137216704520) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257833) (lf 1062924286098341896) (lf 15638257833) (lf 15638257833)) (lf 3473723))) (node (node (node (lf 13745036271621) (lf 3187075) (lf 13745036271621) (lf 13745036271621)) (node (lf 130304812884139) (lf 138548935098396) (lf 130304812884139) (lf 130304812884139)) (node (lf 1744981) (lf 891806191083634730) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 753700) (lf 16443662515) (lf 16443662515))) (node (node (lf 14026940559) (lf 927836092177694764) (lf 14026940559) (lf 14026940559)) (node (lf 3825655833) (lf 8265069181109560524844) (lf 3825655833) (lf 3825655833)) (node (lf 123159866687700) (lf 882810542942093372) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727329366109) (lf 118758665027626) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 1008923975214694486) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 131955623329876) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 1062964968028889170) (lf 1892515) (lf 1892515)) (node (lf 3195139) (lf 16375513180) (lf 3195139) (lf 3195139))) (node (node (lf 1008911880453062800) (lf 1080956277062172696) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1712331) (lf 14966489108) (lf 1712331) (lf 1712331)) (node (lf 16846250187) (lf 91269397528596) (lf 16846250187) (lf 16846250187)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3227987) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 13825064984) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092566125297862) (lf 81370236551188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177901) (lf 8707664924895688933396) (lf 16175177901) (lf 16175177901))) (node (node (lf 1663115) (lf 89620666875928) (lf 1663115) (lf 1663115)) (node (lf 133603213631667) (lf 95668786282536) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 14093639762) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896951) (lf 936852081955274788) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946361877) (lf 1135007172595253302) (lf 1946361877) (lf 1946361877)) (node (lf 138001260044443) (lf 105565330604086) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057749) (lf 1004421477313478724) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609204256956) (lf 14093533240) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 846764701413228692) (lf 92368640737296) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 680003) (lf 8265105231896812109908) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 74770549080072) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 103360267518008) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 11342758024) (lf 7822176177757792567324) (lf 11342758024) (lf 11342758024)) (node (lf 14027448465) (lf 107758515421220) (lf 14027448465) (lf 14027448465)) (node (lf 16040911023) (lf 882786896999645204) (lf 16040911023) (lf 16040911023))) (node (node (lf 1417361) (lf 837759151358033948) (lf 1417361) (lf 1417361)) (node (lf 7852154917) (lf 8265096200508301541416) (lf 7852154917) (lf 7852154917)) (node (lf 1098995421161226388) (lf 1004406082942500914) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248985305) (lf 134148203970596) (lf 17248985305) (lf 17248985305))) (node (node (lf 5838659603) (lf 12885426211) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860061) (lf 131953878499386) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 1098987173548294214) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 115461874925636) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 8855301925681393827856) (lf 1826977) (lf 1826977)) (node (lf 12027736550504854511682) (lf 860280996443275272) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911015) (lf 114358336749576) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 7674728343549600366652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (node (lf 129205167022219) (lf 105563585773596) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410953392339) (lf 12819152934) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011731837160) (lf 1062940778772611108) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706443) (lf 11274616867) (lf 13892706443) (lf 13892706443)) (node (lf 93694038668630720082395158) (lf 7822284272944942678060) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 107758515421240) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 91265639579686) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 16107462768) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100906021021) (lf 8265123235300205346880) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 972891875097378896) (lf 942181) (lf 942181)) (node (lf 2105597) (lf 127557308317776) (lf 2105597) (lf 2105597))) (node (node (lf 2214797329) (lf 954848888546885656) (lf 2214797329) (lf 2214797329)) (node (lf 12175256455500754599946) (lf 972852292678778888) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175145129) (lf 882780299929878536) (lf 16175145129) (lf 16175145129)) (lf 3408193))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433647) (lf 7896161312436369653788) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1062942977796333610) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315699) (lf 97860293378084) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233928) (lf 1135001675037114412) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362543145) (lf 8043744281021662281772) (lf 4362543145) (lf 4362543145)) (node (lf 51133398212635) (lf 1004413780195098684) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658419772) (lf 6936777505910978658346) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 1080983770423492698) (lf 14698111115) (lf 14698111115)) (node (lf 1564859) (lf 131955757547606) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 1044953867785855064) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 846774590507515954) (lf 3211529) (lf 3211529))) (node (node (lf 1368227) (lf 11543085080) (lf 1368227) (lf 1368227)) (node (lf 15906513093) (lf 105013293023252) (lf 15906513093) (lf 15906513093)) (node (lf 1941613) (lf 97866467393556) (lf 1941613) (lf 1941613)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 15033171992) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 1062972117538930708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 945837291111645204) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624500363) (lf 107214866432024) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620322978) (lf 7822284270745919422504) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 119311307530389) (lf 1826908) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023655) (lf 1062957271447273508) (lf 2023655) (lf 2023655))) (node (node (lf 83418980732527781374738436) (lf 13087752250) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 131953610063926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441861204) (lf 1098986074036666436) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007735) (lf 15838576696) (lf 1007735) (lf 1007735))) (node (node (lf 778273) (lf 8855193839290336739344) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 9298167936022699835476) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611204) (lf 1062924286098178056) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359007) (lf 945863679390810168) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 127554691580040) (lf 7822194192156302082076) (lf 127554691580040) (lf 127554691580040)) (node (lf 16175079633) (lf 122609103093796) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 7748542319452104507412) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1417373) (lf 963877533110681628) (lf 1417373) (lf 1417373)) (node (lf 3825508373) (lf 95669054717996) (lf 3825508373) (lf 3825508373)) (node (lf 103366625961301253300994070) (lf 891810589130145842) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140753999134952) (lf 765703199876530214) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 14429642899) (lf 1008911880586788928) (lf 14429642899) (lf 14429642899)) (node (lf 35738221912093) (lf 8265096210403906191418) (lf 35738221912093) (lf 35738221912093)) (node (lf 106389051217826615441096736) (lf 1004417079669555274) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2023647) (lf 129755526299716) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 123154966773776) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768159698950) (lf 801715506838388744) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 129751499767816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 9002983988851651575868) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11208351879) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 8265006121918684200988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410819158163) (lf 972868785353195558) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011597586640) (lf 458788) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7600842263877932630150) (lf 981877088682983464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 113261241024556) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287332377) (lf 114355585286200) (lf 53332287332377) (lf 53332287332377)) (node (lf 16846250203) (lf 8560226090190170095654) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107210760) (lf 16913031292) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 139100905906333) (lf 117661569302606) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892581) (lf 1062963868517261392) (lf 1892581) (lf 1892581)) (node (lf 2105585) (lf 14093615186) (lf 2105585) (lf 2105585))) (node (node (lf 6509830161) (lf 1134992876326060056) (lf 6509830161) (lf 6509830161)) (node (lf 14698537163) (lf 1062924286098661384) (lf 14698537163) (lf 14698537163)) (node (lf 7315742763) (lf 1098953083654471688) (lf 7315742763) (lf 7315742763)) (lf 3522881))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (node (lf 11142328850567594819598) (lf 9298113862040845713436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135158341) (lf 1564728) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566549) (lf 1044932977064558628) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 8855446056262632734764) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 105015977672764) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 11945836594) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478020867438799962132) (lf 1135030262339436640) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11806208975238779568160) (lf 138553095848026) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315726437) (lf 127550328922204) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 1062947375842525234) (lf 3408145) (lf 3408145))) (node (node (lf 88255274378863047984037892) (lf 837765192095219736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129756332376260) (lf 882786897200971796) (lf 129756332376260) (lf 129756332376260)) (node (lf 13429788193594314408036) (lf 108861583835156) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260747))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 12214255640) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 1004413777510744084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 9932865556) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 92368641532038) (lf 878301992559493136) (lf 92368641532038) (lf 92368641532038)) (node (lf 1071961176664260750) (lf 9298167905236374257692) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133264076821) (lf 13154902084) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549861) (lf 111055640920100) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 837769597188259894) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 113261375242286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 891820484734795844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 129754318340146) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10537361557) (lf 9663873040) (lf 10537361557) (lf 10537361557)) (node (lf 106115624304800) (lf 8265096221399022469198) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315693637) (lf 666607514057605128) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 9002857882564526833714) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3178845) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 1008923970718318616) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192721) (lf 778276) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 7453331363877431509012) (lf 16175194347) (lf 16175194347))) (node (node (lf 1286283) (lf 117660831105048) (lf 1286283) (lf 1286283)) (node (lf 3825623077) (lf 123156577386536) (lf 3825623077) (lf 3825623077)) (node (lf 119311307415701) (lf 15838576735) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781975) (lf 972891874627551268) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558702747794) (lf 981886984287633466) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738222026781) (lf 105565599039546) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 936857580520210502) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 114361826410556) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 516119) (lf 8855220860888101011472) (lf 516119) (lf 516119)) (node (lf 11953940565910645915652) (lf 8855446081551400173658) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 1098992666072973368) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1613957) (lf 3178857) (lf 1613957) (lf 1613957)) (node (lf 58827026571307) (lf 8855220867485170778140) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728595) (lf 118753631862820) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323209296) (lf 9002956945263654748180) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301739535) (lf 1080953531236483100) (lf 5301739535) (lf 5301739535)) (node (lf 7852236821) (lf 7084387488397454164012) (lf 7852236821) (lf 7852236821)) (node (lf 118211661586583) (lf 972875382422962226) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 118758396592166) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301641) (lf 14228414548) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107741) (lf 123158187999296) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564909264) (lf 1044946171204460618) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2105473) (lf 134153707094086) (lf 2105473) (lf 2105473))) (node (node (lf 1826959) (lf 9298113855443775946768) (lf 1826959) (lf 1826959)) (node (lf 963883583311200390) (lf 882780300131205128) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1621357445551783976) (lf 972852292208754696) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3359035) (lf 9002984000946279481426) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 119857237147676) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929188018558074372242) (lf 860285396771553322) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 13959299108) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389081661512728584) (lf 864785697394393132) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653868811560468630) (lf 131952938975276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 129757338239032) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084829) (lf 111062083518506) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6107389979) (lf 963886881576763476) (lf 6107389979) (lf 6107389979)) (node (lf 1135011022429847708) (lf 117661971955796) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925351) (lf 1004421478253002834) (lf 1925351) (lf 1925351)) (node (lf 17248821441) (lf 134154915053656) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329809) (lf 954855485616750616) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 765693306889125908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 81370034765844) (lf 15906726059) (lf 15906726059)) (lf 3260741)))) (node (node (node (node (lf 155659) (lf 3293521) (lf 155659) (lf 155659)) (node (lf 127004935774343) (lf 954868679756480536) (lf 127004935774343) (lf 127004935774343)) (node (lf 113813078204559) (lf 1004418175557320724) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823917) (lf 6936777493816350752788) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171595) (lf 963877532305375248) (lf 1171595) (lf 1171595)) (node (lf 3959873587) (lf 94569274638376) (lf 3959873587) (lf 3959873587)) (node (lf 64327672045637) (lf 13959299135) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041812513980628) (lf 6174474276) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7748434236364146507923) (lf 927848737836482614) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393259) (lf 131953073193006) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 945863680263340100) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975676) (lf 13288128568) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103914654638229) (lf 85771570872336) (lf 103914654638229) (lf 103914654638229)) (node (lf 565315) (lf 9298140911126400680014) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 9002677715489687502856) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 936852081955274808) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1080987063388209176) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716473473078771728) (lf 12818251812) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16040943823) (lf 9002857866071852417044) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187973) (lf 774708756574732316) (lf 1187973) (lf 1187973)) (node (lf 4094058517) (lf 8265069178910537269288) (lf 4094058517) (lf 4094058517)) (node (lf 972894631594852500) (lf 105015306289202) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577896665) (lf 115454895603748) (lf 16577896665) (lf 16577896665))) (node (node (lf 1237015) (lf 1080966176089964602) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 9298023806540972556346) (lf 8389107771) (lf 8389107771)) (node (lf 1843423) (lf 1044943972181205062) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 134153036005436) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 7822284257551779889168) (lf 1319063) (lf 1319063)) (node (lf 1026937276495052932) (lf 666607518017028104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 9127264264) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 127550328897592) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 129205167038635) (lf 102265050841116) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 129749620613156) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347177) (lf 9003056024455457079316) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745239183) (lf 819747502097350696) (lf 11745239183) (lf 11745239183)) (node (lf 30239992635415) (lf 8264979109117012951084) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1099000916571226162) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 134151559610406) (lf 8255135803) (lf 8255135803))) (node (node (lf 48932092846101) (lf 14631329882) (lf 48932092846101) (lf 48932092846101)) (node (lf 139101174472891) (lf 8043735284817523802176) (lf 139101174472891) (lf 139101174472891)) (node (lf 9445746397715736690848) (lf 945870283775557712) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 8657969249) (lf 115462680232016) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830097) (lf 783712100156669976) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 909801897895477256) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 1098953083654176776) (lf 16175145189) (lf 16175145189)) (lf 3506491))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906218155) (lf 7822347314543632957468) (lf 15906218155) (lf 15906218155)) (node (lf 51133264076883) (lf 1004413778987139114) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880275) (lf 15570108452) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715081) (lf 981879287706239020) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558569) (lf 8043735273822407524396) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 882808887433527356) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 11409260586) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 1008923977362178134) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 138552693194836) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1062972121699680338) (lf 1990891) (lf 1990891)) (node (lf 3219847) (lf 129757942218856) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 819749693805658136) (lf 303139) (lf 303139)) (node (lf 15906463941) (lf 860285395295158292) (lf 15906463941) (lf 15906463941)) (node (lf 16846250155) (lf 747678908178284564) (lf 16846250155) (lf 16846250155)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 14227767320) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 1044916484390510612) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484325) (lf 846758097833099284) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 94568939094040) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 100066832859176) (lf 133602945163411) (lf 133602945163411)) (node (lf 102762974726248130400518164) (lf 14497079384) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798647) (lf 972880879511109668) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190542357) (lf 1135014320695902262) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010609527555859234970) (lf 116560447045686) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555767837) (lf 107758515617860) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 14496235576) (lf 1056891) (lf 1056891))) (node (node (lf 270363) (lf 7600815242275805528080) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 8265123246295321624660) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 846751500763168776) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 1044938474622779448) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 15570641062) (lf 8855193845887406506012) (lf 15570641062) (lf 15570641062)) (node (lf 132506252353743) (lf 122608700391460) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 9002893894868871446548) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611119749) (lf 864780749122306076) (lf 11611119749) (lf 11611119749)) (node (lf 7852154901) (lf 8855392010868080934952) (lf 7852154901) (lf 7852154901)) (node (lf 1098997070629994644) (lf 882810542271004722) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16443580633) (lf 1099005860212703268) (lf 16443580633) (lf 16443580633))) (node (node (lf 5838659591) (lf 12886237248) (lf 5838659591) (lf 5838659591)) (node (lf 4362575917) (lf 138550948364346) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1099000917913403462) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 118760409858116) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 113259361976336) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 12818907144) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781959) (lf 118756383326216) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 8560226102284798001212) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 6862972516324592599178) (lf 7600923335263932383260) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605092925651) (lf 882796792805621798) (lf 133605092925651) (lf 133605092925651)) (node (lf 1085498367919587536) (lf 11408850980) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11745222791) (lf 11275624488) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 8043645201829859950636) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 108858027065400) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980598971) (lf 1062940778772758566) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054144109948558278664) (lf 16107724912) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106115557073053) (lf 9298140903429819285568) (lf 106115557073053) (lf 106115557073053)) (node (lf 942183) (lf 114362027835472) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 129756331606096) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346521) (lf 981870486713761816) (lf 4362346521) (lf 4362346521)) (node (lf 12175328513094792527882) (lf 74773166784520) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080992019110461608) (lf 8560226073697495678984) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440961))) (node (node (node (lf 9740061028098951421958) (lf 3359103) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 25841409253391) (lf 8043735265026314502172) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995625029) (lf 1099000916034355242) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 846774590507466788) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 878301994572759086) (lf 1204243) (lf 1204243)) (node (lf 4362543129) (lf 8265105209906579554348) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608357357961242) (lf 1004417078730031164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 846770192461004842) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 1135026963804553306) (lf 14698373275) (lf 14698373275)) (node (lf 1564855) (lf 138552827412566) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 1062968266563772504) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 882803388063350834) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 954857684640038936) (lf 1400995) (lf 1400995)) (node (lf 1712325) (lf 81370236256276) (lf 1712325) (lf 1712325)) (node (lf 68727060930667) (lf 9932570644) (lf 68727060930667) (lf 68727060930667)) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 16107044888) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 1099000914557960212) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 972858889278521364) (lf 1957999) (lf 1957999))) (node (node (lf 10537279627) (lf 105564055535640) (lf 10537279627) (lf 10537279627)) (node (lf 1089971177395601554) (lf 113260972589096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319301) (lf 15570821224) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023639) (lf 1098986069003108388) (lf 2023639) (lf 2023639))) (node (node (lf 117108525670547) (lf 927843788759089210) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227823600260169882) (lf 138550679928886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839366271999406669852) (lf 1099000917779185732) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007727) (lf 16375513144) (lf 1007727) (lf 1007727))) (node (node (lf 221207) (lf 94567664025616) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 8265123247394833252438) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1098953083654012936) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 972885277557686328) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122437) (lf 3162467) (lf 1122437) (lf 1122437)) (node (lf 15570641032) (lf 9297933718055750565916) (lf 15570641032) (lf 15570641032)) (node (lf 15101206673) (lf 114355585286180) (lf 15101206673) (lf 15101206673)) (node (lf 111225898279995991999184976) (lf 7748569341049868779540) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 774704907479498884) (lf 981874339434151964) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 7852204069) (lf 6863008545114027376684) (lf 7852204069) (lf 7852204069)) (node (lf 119311441748167) (lf 1004413779524010034) (lf 119311441748167) (lf 119311441748167)) (node (lf 140753999134936) (lf 6936741474914936373286) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 12282159239) (lf 1080969474624847936) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311917) (lf 113262583201856) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471084095537184) (lf 1004418179181199434) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 134153572876356) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 131951059927056) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 105012487716872) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 134149546344456) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 7969939303522319876164) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 8855301932278463594524) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133604958691475) (lf 1044926379995160614) (lf 133604958691475) (lf 133604958691475)) (node (lf 7852679251) (lf 12616957988) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 1134999476013858856) (lf 1187857) (lf 1187857)) (node (lf 855784546461073558) (lf 116559775957036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549291054346977364) (lf 122609640030264) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16846250171) (lf 11408965674) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252200188107194376) (lf 963883583041880142) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 864795044787617948) (lf 119860592590926) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1925349) (lf 1062972121565462608) (lf 1925349) (lf 1925349)) (node (lf 2105569) (lf 129756465823826) (lf 2105569) (lf 2105569))) (node (node (lf 6510092321) (lf 774711497837576216) (lf 6510092321) (lf 6510092321)) (node (lf 15772278987) (lf 1098983321566609416) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 9932406804) (lf 7181262891) (lf 7181262891)) (lf 3547567))) (node (node (node (lf 756683911430455428) (lf 878287698908119056) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218744414351) (lf 8265105201110486532124) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 778296) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 1062947375842476068) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10403094675) (lf 11677491246) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 9298167914032467279916) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126021967331868874) (lf 103360469106748) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139105067245757) (lf 103366038880306) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736280084) (lf 1135030264486920288) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 131956428636256) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 129749620613212) (lf 7852597349) (lf 7852597349)) (node (lf 3440913) (lf 1098976173398360114) (lf 3440913) (lf 3440913))) (node (node (lf 1368103) (lf 11677319192) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1004410478975811604) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144620) (lf 111060607123476) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 954863182198259736) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912858300615) (lf 936830092729516052) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484331) (lf 127553281785876) (lf 16980484331) (lf 16980484331))) (node (node (lf 92368641532036) (lf 837759150552727568) (lf 92368641532036) (lf 92368641532036)) (node (lf 1071961176664227982) (lf 6715389554328785485864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610181) (lf 13154115652) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980549845) (lf 114354578456612) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013756563) (lf 878304194132918326) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648939) (lf 116559910174766) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817045) (lf 909834883244310596) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527037) (lf 134152364916786) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186389) (lf 954842291477086224) (lf 103914386186389) (lf 103914386186389)) (node (lf 140750441922748) (lf 9298113889528636407886) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 81372987424776) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 9002947954557074407474) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3195229) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 1135024762163740696) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271053890756686) (lf 1826852) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194343) (lf 7674692292762348781588) (lf 16175194343) (lf 16175194343))) (node (node (lf 1417355) (lf 123158389325848) (lf 1417355) (lf 1417355)) (node (lf 3825623061) (lf 131952670539816) (lf 3825623061) (lf 3825623061)) (node (lf 134704738771093) (lf 16376127604) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 114355383959588) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 981891933633462330) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723839311931) (lf 7822284280641524072506) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 945864779774967878) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 12617220156) (lf 2105595) (lf 2105595))) (node (node (lf 778255) (lf 100065222246416) (lf 778255) (lf 778255)) (node (lf 11953940565910645915652) (lf 9298167939321234718810) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6912794663) (lf 8707610875103090622472) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 972892974139195448) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 9297942725255005323292) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 122610042732580) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132188991568) (lf 9002983966861419020308) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5301985295) (lf 1134996726765027356) (lf 5301985295) (lf 5301985295)) (node (lf 7852040213) (lf 102266124582956) (lf 7852040213) (lf 7852040213)) (node (lf 135804116164759) (lf 1044940128856637490) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615731) (lf 11140825126) (lf 8389615731) (lf 8389615731))) (node (node (lf 48929945346057) (lf 14227767363) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723570745373) (lf 131954281152576) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013431976446263456) (lf 1062960569982378058) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 8658067569) (lf 118760812511306) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 9298140877041540218896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035941177349128326) (lf 891817738707189768) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145191) (lf 74772965163016) (lf 16175145191) (lf 16175145191)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 59927477723173) (lf 123155772080156) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206032956583854226) (lf 846770194809847850) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846332147) (lf 14093533220) (lf 16846332147) (lf 16846332147))) (node (node (lf 1225023081257508872) (lf 11544059948) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 4362543159) (lf 138550008840236) (lf 4362543159) (lf 4362543159)) (node (lf 15101272279) (lf 134153237332024) (lf 15101272279) (lf 15101272279)) (node (lf 68727732019261) (lf 114360618450986) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537361555) (lf 1008922877850550356) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898615964) (lf 119860995244116) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990887) (lf 115455097012306) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 15570108508) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 963862685005709336) (lf 15100813457) (lf 15100813457)) (node (lf 14027415749) (lf 12819005460) (lf 14027415749) (lf 14027415749)) (node (lf 16040943819) (lf 1044916484390027284) (lf 16040943819) (lf 16040943819)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 981890277923356696) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532717199) (lf 972858889748545556) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980517101) (lf 7674647256766074994708) (lf 16980517101) (lf 16980517101))) (node (node (lf 1269899) (lf 981891930814890000) (lf 1269899) (lf 1269899)) (node (lf 3691405331) (lf 8264916056523206393896) (lf 3691405331) (lf 3691405331)) (node (lf 51132995510293) (lf 13959422032) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 129749620293668) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 981884785264377910) (lf 1220629) (lf 1220629)) (node (lf 138001394393243) (lf 138550143057966) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398294557) (lf 1004418178778546244) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606910140) (lf 13556596792) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 12684894365) (lf 7822122127965194256400) (lf 12684894365) (lf 12684894365)) (node (lf 581699) (lf 9298167932724164952142) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 9127100424) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 945859281344233528) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 1135030259721961496) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206735) (lf 6375800868) (lf 15101206735) (lf 15101206735)) (node (lf 16040943791) (lf 7748515297854340235284) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611119761) (lf 819744752848519196) (lf 11611119761) (lf 11611119761)) (node (lf 7852236851) (lf 8855364989270316662824) (lf 7852236851) (lf 7852236851)) (node (lf 1098997070630109332) (lf 122607492333618) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577798361) (lf 1044953867785797668) (lf 16577798361) (lf 16577798361))) (node (node (lf 3691192343) (lf 1135009371618508858) (lf 3691192343) (lf 3691192343)) (node (lf 33539064438813) (lf 116560715481146) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827035) (lf 1062958376529264710) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 108864805060676) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 8043645186436697161744) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 105012487553032) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 103363220307976) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 129749620588600) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 7822257242551085383708) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020455122562727954) (lf 129757338239012) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507057856721) (lf 11140382756) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892722831) (lf 837761900606865448) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258023) (lf 9297996777246626889772) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061472918) (lf 105015977410616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 846767993437749286) (lf 16980599027) (lf 16980599027))) (node (node (lf 31338296188937) (lf 15033720928) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399599773) (lf 8265096213702441074752) (lf 103916399599773) (lf 103916399599773)) (node (lf 843877) (lf 945870277333106768) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 118761215164496) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346525) (lf 864776894657298456) (lf 4362346525) (lf 4362346525)) (node (lf 50033081278475) (lf 936853734980976648) (lf 50033081278475) (lf 50033081278475)) (node (lf 132506789388457) (lf 7674692286165279014920) (lf 132506789388457) (lf 132506789388457)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3391869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906349229) (lf 8043708243428550230044) (lf 15906349229) (lf 15906349229)) (node (lf 48933972369477) (lf 93464864456746) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880243) (lf 15838576676) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026940553) (lf 1008900885470511148) (lf 14026940553) (lf 14026940553)) (node (lf 35737953558553) (lf 8265096202707324796972) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 1004410481660166204) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 127554758180906) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 1008926174237950042) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 119861129461846) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1099000918718709842) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 134155988795496) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 837764092583575576) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 801722103908155412) (lf 1663173) (lf 1663173)) (node (lf 15772246187) (lf 93468420816916) (lf 15772246187) (lf 15772246187)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 14362001432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297806) (lf 1062954525352886292) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906676909) (lf 882786895388934164) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476885643) (lf 107213926793240) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 102265856147496) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311307530437) (lf 14496292952) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 1044938474622779428) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704458261) (lf 864793393975787578) (lf 5704458261) (lf 5704458261)) (node (lf 9224227824150620029098) (lf 117659958689846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725987057693) (lf 1044942872669577284) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 753720) (lf 1056879) (lf 1056879))) (node (node (lf 270359) (lf 7822176171160722800656) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 8855419056655101018196) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 936823494652755976) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 1098981670956531768) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 127554691580040) (lf 7084324429206577840156) (lf 127554691580040) (lf 127554691580040)) (node (lf 123709085573265) (lf 108858027065380) (lf 123709085573265) (lf 123709085573265)) (node (lf 8855513644349823500462) (lf 7748524305053594992660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1286277) (lf 10940022812) (lf 1286277) (lf 1286277)) (node (lf 4094107685) (lf 8265105207707556298792) (lf 4094107685) (lf 4094107685)) (node (lf 1761367) (lf 882803389875388466) (lf 1761367) (lf 1761367)) (node (lf 17248887001) (lf 1099008059235991588) (lf 17248887001) (lf 17248887001))) (node (node (lf 5838921751) (lf 13087801408) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 7822347331036307374138) (lf 4362575901) (lf 4362575901)) (node (lf 53332555800657) (lf 936859785985917002) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056383) (lf 13154091076) (lf 2056383) (lf 2056383))) (node (node (lf 1269903) (lf 116557896908816) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 9127583752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 9127559176) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 9002947960054632546364) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3375473) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695816810658) (lf 7822284264148849655836) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 118211795902611) (lf 909818390569893926) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153054011731837136) (lf 936842186350477348) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13892706439) (lf 11274838056) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 8265006130714777223212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603545) (lf 122608834625592) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315739) (lf 7674692302657953431590) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210772) (lf 16912449571) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139101174472877) (lf 9298239982621621616704) (lf 139101174472877) (lf 139101174472877)) (node (lf 942187) (lf 114355585384528) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 134154378182736) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830169) (lf 1008892084880637976) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519691862294538) (lf 1044909887320743944) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1925227) (lf 945830694713180168) (lf 1925227) (lf 1925227)) (lf 3473729))) (node (node (node (lf 9740061028098951421956) (lf 3383707) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 61026049810471) (lf 8265096193911231774748) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045651) (lf 12819251250) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 936846584397053988) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 878304193596047406) (lf 5570207763) (lf 5570207763)) (node (lf 3825541145) (lf 8265123224305089069100) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608357357895706) (lf 1004418178241675324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 846770194608521258) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 1135026965952036954) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564847) (lf 123159932829786) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 1062972122102333528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 936846584397103154) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 1008900880973791256) (lf 1466531) (lf 1466531)) (node (lf 1941713) (lf 122605479067668) (lf 1941713) (lf 1941713)) (node (lf 68727060930661) (lf 103364025614356) (lf 68727060930661) (lf 68727060930661)) (lf 3195211)))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 16912449560) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 91265840758820) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 81370034929684) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611021451) (lf 1335320) (lf 11611021451) (lf 11611021451)) (node (lf 1089973376418857106) (lf 116559507521576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 117112149942421) (lf 15570108511) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023607) (lf 936857579513495588) (lf 2023607) (lf 2023607))) (node (node (lf 117108525670533) (lf 927848738104918074) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548349) (lf 7896161326730020814902) (lf 1548349) (lf 1548349)) (node (lf 12839492374438441861148) (lf 909835989198389318) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007711) (lf 107764756545596) (lf 1007711) (lf 1007711))) (node (node (lf 221199) (lf 7822194185559232315408) (lf 221199) (lf 221199)) (node (lf 1459221260487139394) (lf 9298140915524447191126) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449944167) (lf 91268592222216) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 107758314094648) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 7084333436405832597532) (lf 1400875) (lf 1400875)) (node (lf 16174948497) (lf 122609505796132) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161132323242088) (lf 9002947938064399990804) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 981891931620196380) (lf 1171471) (lf 1171471)) (node (lf 7852204053) (lf 8043600165833586163756) (lf 7852204053) (lf 7852204053)) (node (lf 135804250415315) (lf 936853737799548978) (lf 135804250415315) (lf 135804250415315)) (node (lf 135256306680024) (lf 11140530214) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 14429642887) (lf 1135012670153392192) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 116561118134336) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095471648) (lf 972888576562495562) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 114362497499206) (lf 1958111) (lf 1958111))) (node (node (lf 1564823) (lf 138548129792016) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 74773166489608) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282160193960349040680) (lf 9002812823478508863496) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3457327) (lf 9002956971651933814852) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 9298023790048298139676) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 1062940778773078054) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 13153894436) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 1135014319756378152) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1107989974220161190) (lf 117659287601196) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691792317210438565912) (lf 118753631862840) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16846119099) (lf 103365502009386) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 1008919577168183374) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730668) (lf 123159127523406) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1990885) (lf 1098992671106433104) (lf 1990885) (lf 1990885)) (node (lf 2105537) (lf 134154512400466) (lf 2105537) (lf 2105537))) (node (node (lf 10805813393) (lf 864783491727163416) (lf 10805813393) (lf 10805813393)) (node (lf 14698504331) (lf 105013292859412) (lf 14698504331) (lf 14698504331)) (node (lf 16040960235) (lf 81367618846740) (lf 16040960235) (lf 16040960235)) (lf 3178821))) (node (node (node (lf 79174032212100) (lf 756694357259911184) (lf 79174032212100) (lf 79174032212100)) (node (lf 131403384971431) (lf 8265123215508996046876) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 1826872) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549875) (lf 1098976173398310948) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013707411) (lf 13087653934) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 102266258800686) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 1062954528037240892) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067180221) (lf 107764085456946) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10478164998020239958042) (lf 702640708586242064) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 96718788228421268288241696) (lf 138553498501216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258181) (lf 1062977062656868447) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 7231970451485188653106) (lf 3457297) (lf 3457297))) (node (node (lf 30239724216359) (lf 1008901980485435416) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535523139655) (lf 891794096455729172) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788191944845590572) (lf 114359142055956) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3342667))))) (node (node (node (node (node (lf 90119) (lf 3244369) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 954865381221548056) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858267791) (lf 1004417076045676564) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726061) (lf 129752305074196) (lf 15906726061) (lf 15906726061))) (node (node (lf 1138699) (lf 13087408144) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 6862963506918730334248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 13288333382) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547861) (lf 115454224302116) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161240211) (lf 864791194952532022) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648923) (lf 119858445107246) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 936856481008582724) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975724) (lf 12616958008) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12684861595) (lf 1008885487810838544) (lf 12684861595) (lf 12684861595)) (node (lf 1153027620231151776) (lf 8265105228598277226574) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564549) (lf 6567707497755597504520) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 9003056040948131495986) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3244381) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 1008926169741606936) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513262256791076880) (lf 105015306240036) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194319) (lf 7748479269057321205780) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537279621) (lf 138551552344088) (lf 10537279621) (lf 10537279621)) (node (lf 7852204083) (lf 138549740404776) (lf 7852204083) (lf 7852204083)) (node (lf 134704470204565) (lf 16375513183) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 1044949469739221028) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 1008908582051905594) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4094124077) (lf 8043645209526441345082) (lf 4094124077) (lf 4094124077)) (node (lf 778327) (lf 972886377539240006) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 127555966140476) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 7822257235954015617040) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369674949) (lf 127556167467103) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 93467615510536) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 1098993765584617528) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 7822239228152575868956) (lf 102816082665643) (lf 102816082665643)) (node (lf 102158438020456222141603906) (lf 6376095780) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 1044916484390486036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 1135014318951071772) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 7822257251347178405932) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1044932977064927282) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 127554489745446) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759285257) (lf 14228676692) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557187757) (lf 138551351017536) (lf 106115557187757) (lf 106115557187757)) (node (lf 1153045214564909216) (lf 1062972121162809418) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067553) (lf 129755928952906) (lf 8658067553) (lf 8658067553))) (node (node (lf 1318945) (lf 756690501989793816) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 891787499385962504) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404841) (lf 1044909887320424456) (lf 132506789404841) (lf 132506789404841)) (lf 3440955))) (node (node (node (lf 13745036271623) (lf 3449251) (lf 13745036271623) (lf 13745036271623)) (node (lf 12684992683) (lf 131951865233436) (lf 12684992683) (lf 12684992683)) (node (lf 8929206034056095482002) (lf 891817740988891178) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 14496235556) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956873) (lf 13087637548) (lf 9731956873) (lf 9731956873)) (node (lf 3825655849) (lf 7822347323339725979692) (lf 3825655849) (lf 3825655849)) (node (lf 15101272277) (lf 134155384815672) (lf 15101272277) (lf 15101272277)) (node (lf 70926889558109) (lf 115460130095146) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550643867) (lf 1135023667417153620) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 123159530176596) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1044950569250971730) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 15838576732) (lf 3187075) (lf 3187075))) (node (node (lf 15101075617) (lf 1008898681950502936) (lf 15101075617) (lf 15101075617)) (node (lf 15906513099) (lf 9932890132) (lf 15906513099) (lf 15906513099)) (node (lf 16040943787) (lf 1062930883167944724) (lf 16040943787) (lf 16040943787)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1008911876090232856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532684431) (lf 1004421474092253204) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091565) (lf 8560090972305744085012) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1400971) (lf 1135014318145765392) (lf 1400971) (lf 1400971)) (node (lf 102816619585683) (lf 9297933724652820332584) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 14966980688) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896983) (lf 134148203675684) (lf 7986896983) (lf 7986896983))) (node (node (lf 5704425491) (lf 1008913531129298998) (lf 5704425491) (lf 5704425491)) (node (lf 138001260109995) (lf 8855446057362144362542) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 972885278027612228) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703804) (lf 13959299128) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12684861589) (lf 8264843985735028801552) (lf 12684861589) (lf 12684861589)) (node (lf 614467) (lf 8043744303011894837332) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 801715503818375176) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 972880879511109688) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 92369446043676) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948559) (lf 107764957872164) (lf 16174948559) (lf 16174948559)) (node (lf 16040911055) (lf 7969876226739257507860) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286289) (lf 878301993364799516) (lf 1286289) (lf 1286289)) (node (lf 3422855189) (lf 7896161319033439420456) (lf 3422855189) (lf 3422855189)) (node (lf 9002984002601856041108) (lf 860290894866645042) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248985321) (lf 1098997064119549988) (lf 17248985321) (lf 17248985321))) (node (node (lf 5838675991) (lf 1135014320964337722) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860077) (lf 123157785346106) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827031) (lf 1062958370959122502) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 114362363281476) (lf 2056439) (lf 2056439))) (node (node (lf 1564833) (lf 8265006115321614434320) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 74773166325768) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911047) (lf 107761266884616) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 134148203970616) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3260781) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 9297996768450533867548) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 134155384815652) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9445818464107210014928) (lf 936839987327189028) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11745222795) (lf 864783498371137576) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 105564659515436) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 107764957872184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 972868784883171366) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846089) (lf 15033983072) (lf 48932092846089) (lf 48932092846089)) (node (lf 139100906021037) (lf 9298113881832055013440) (lf 139100906021037) (lf 139100906021037)) (node (lf 876645) (lf 1004418179583852624) (lf 876645) (lf 876645)) (node (lf 8657838145) (lf 13959397456) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830173) (lf 10469212184) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 936823495659749384) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638241449) (lf 8560136001704948105224) (lf 15638241449) (lf 15638241449)) (lf 3375425))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129754989961386) (lf 8265069172313467502620) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327403610195) (lf 1044928579018416170) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315731) (lf 16375513124) (lf 16846315731) (lf 16846315731))) (node (node (lf 14027071633) (lf 1080958479508570156) (lf 14027071633) (lf 14027071633)) (node (lf 31339772715033) (lf 9298113870836938735660) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626206978123) (lf 891816086688284732) (lf 67626206978123) (lf 67626206978123)) (node (lf 68726792364093) (lf 129753781469226) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627467) (lf 1008926176385433690) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 123159664394326) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 118753631895640) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 134156257230956) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 864785690750451736) (lf 352291) (lf 352291)) (node (lf 1941707) (lf 1004400583371014164) (lf 1941707) (lf 1941707)) (node (lf 9224444023324234301610) (lf 765693306687799316) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3260743)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 14630469656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125265038) (lf 1062930883168428052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980484269) (lf 936830091722686484) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624369291) (lf 100066497314840) (lf 13624369291) (lf 13624369291)) (node (lf 837769598262853778) (lf 105564391079976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704738771155) (lf 778332) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023667) (lf 1098981670956531748) (lf 2023667) (lf 2023667))) (node (node (lf 5704491029) (lf 12483584058) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150620029082) (lf 123157516910646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718556701) (lf 1062957271447494724) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 15570108472) (lf 1056863) (lf 1056863))) (node (node (lf 270351) (lf 8264898028930557345808) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 9298140914424935563348) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 972852292208590856) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 891820483057057848) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 127554691580040) (lf 94568469331996) (lf 127554691580040) (lf 127554691580040)) (node (lf 132505178595473) (lf 111057050353700) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974385) (lf 891794096254402580) (lf 1974385) (lf 1974385))) (node (node (lf 1417349) (lf 13087506460) (lf 1417349) (lf 1417349)) (node (lf 7852236857) (lf 8855446054063609479208) (lf 7852236857) (lf 7852236857)) (node (lf 48934106587207) (lf 891817741525762098) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153056760913527000) (lf 93469628776486) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12282159251) (lf 981890282822516800) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 8265069188806141919290) (lf 8389140541) (lf 8389140541)) (node (lf 106390194929471084095537232) (lf 936859779543466058) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023663) (lf 127556503011396) (lf 2023663) (lf 2023663))) (node (node (lf 1564827) (lf 119856431841296) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 860285394489851912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 127552476479496) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 972880879779774524) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3408241) (lf 13355786375) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 8043645193033766928412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361361107) (lf 936839988334166054) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731804368) (lf 11945787428) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13892968591) (lf 13087604776) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 9298023798844391161900) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 114362027737144) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315707) (lf 846767995585265702) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252196339615170568) (lf 16912449603) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 139101174472861) (lf 116562057658446) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 1044949469739343952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 118761349382226) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346513) (lf 1080949679992307736) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 1062954524547579912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 8560262102494514708488) (lf 7315742795) (lf 7315742795)) (lf 3506497))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 92918464454791) (lf 92918464454791)) (node (lf 11142328850567594852366) (lf 8855392004271011168284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995624981) (lf 516152) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 97862709297188) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 11677319203) (lf 5570453523) (lf 5570453523)) (node (lf 35737953443865) (lf 9298140892434703007788) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407855819) (lf 972880879981101116) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 8707709972986590625834) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 1080987068958376032) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 131956025983066) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 1099000919121363032) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 97862709346354) (lf 3375377) (lf 3375377))) (node (node (lf 3020234789) (lf 1135001672419213336) (lf 3020234789) (lf 3020234789)) (node (lf 1941701) (lf 882810540257738772) (lf 1941701) (lf 1941701)) (node (lf 68727060930605) (lf 107762072190996) (lf 68727060930605) (lf 68727060930605)) (lf 3244363)))) (node (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 981901273039798296) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 122606955348004) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 1062930883168108564) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187979) (lf 1597464) (lf 1187979) (lf 1187979)) (node (lf 8929061901273685835922) (lf 117659019165736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704470319253) (lf 15571083368) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 936859778536783908) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 954865386523361338) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362575931) (lf 8265096208204882935862) (lf 4362575931) (lf 4362575931)) (node (lf 12839492374438441811996) (lf 909835982755938374) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 974959) (lf 108864268189756) (lf 974959) (lf 974959))) (node (node (lf 778267) (lf 8264916043329066860560) (lf 778267) (lf 778267)) (node (lf 1459212463387459588) (lf 8855446079352376918102) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7986815079) (lf 747672308692598792) (lf 7986815079) (lf 7986815079)) (node (lf 3473695) (lf 1098986069003108408) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 32438747504683) (lf 95667980976156) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353681) (lf 115455096930340) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992464) (lf 7969939277134040809492) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973579) (lf 1008895937198424092) (lf 1140973579) (lf 1140973579)) (node (lf 4093943829) (lf 8264961094718503436332) (lf 4093943829) (lf 4093943829)) (node (lf 135804250415303) (lf 936846585403932722) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753999036632) (lf 103365233573926) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 14429905047) (lf 13826023502) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 117660629778496) (lf 4094009373) (lf 4094009373)) (node (lf 106390194929471083827036192) (lf 1004421477716131914) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1958079) (lf 118760544075846) (lf 1958079) (lf 1958079))) (node (node (lf 1826967) (lf 8043735258429244735504) (lf 1826967) (lf 1826967)) (node (lf 127007486173319) (lf 846751503112175624) (lf 127007486173319) (lf 127007486173319)) (node (lf 1621353597059760168) (lf 846751500763332616) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3506479) (lf 9002983993249698086980) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898341) (lf 113260167282716) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056162730178) (lf 12819185706) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255332403) (lf 13288128548) (lf 8255332403) (lf 8255332403))) (node (node (lf 1225023080250851336) (lf 819749701120606252) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107989974220161174) (lf 119858310889516) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549291054346960920) (lf 127556167467064) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 9298289549712696230074) (lf 107763548586026) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 1008919579315667022) (lf 3959660571) (lf 3959660571)) (node (lf 1135012671898730652) (lf 131955220676686) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876163) (lf 1099000918584492112) (lf 1876163) (lf 1876163)) (node (lf 17248952545) (lf 14496268376) (lf 17248952545) (lf 17248952545))) (node (node (lf 12953329821) (lf 11274616856) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 81370236092436) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 936830091722522644) (lf 16846266603) (lf 16846266603)) (lf 3195205))) (node (node (node (lf 756683911430455428) (lf 774708755769425936) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 855780147877691534) (lf 9298140883638609985564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076869) (lf 12819333180) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662549) (lf 103358120001572) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161191059) (lf 963877534318641198) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 105564793733166) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967331868826) (lf 1062952873400983612) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224719085) (lf 114361155321906) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164998020038606868) (lf 756683904919994384) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806492703664705601568) (lf 138554572243056) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 1099005865245966440) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 7674692309255023198258) (lf 3490065) (lf 3490065))) (node (node (lf 88859811120682653817520134) (lf 1080959575597105176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523106831) (lf 1004411578487455764) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091627) (lf 115458653700116) (lf 139104396091627) (lf 139104396091627)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p28084 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x852108c1f10421085e0f8821684b307cc12c429783ea0a5a14dc1f50535119e1cc846688c30e64230420f83e2083a1e3c395078d133e29784ce899b14bc26644cb8a5e132a16dc37305b50b7e1b982de964f0dc4593429f83ea0a7a14cc1f505310a760fa829c84b707cc12d43c5872a0f121e0c39507810f0e1ca83c288cb0e6423244c78a5e131a264c52f09910e161b7838487070dbc1c14b298c4e2ca2281c52d0a0513fe29684fe89fb14b427e45018a5a14022a2c52b0a89150e29585428a9314ac2a443c9872a0f22849c399212541f60f9907ca0bb077c82e50038a5e400a813c1f5204d403e1b9900ea187163c85850c18c52195a85fc0f100b2084a85ec155217720c43c4c8670f1142e673790b78dd239a285ac0ff024d1e6e3cd81a6a16700dc1d147c190ce1f02858c6290ca142be0358daa90c71f9443150ab8b6a16b435c43c980c216dc1e44fbd81a6033c0154fbba09a3ef21d1c38b074538fe2b3801f042538be291874f0a7511be717846f091212147164e2f9c7e11f423c8e2e9c7f38fc2488fbaa11342ac84490ad93be0bb4549508985ee4222855ca0916220bbc54b44638732118a854c3390a264272853c37501963fda852c1cf107205ec3cbc7db0f2d42760ed909ca1471b4c18a453f8a4614fa1d5c03f07553efe31286230ae93ef629181cf0a2614ea719ce331f7e11c47de50a18e4e1cbc38344638ce6118a84fcf3b1c1211ec7ae44638212118a84ec5230e9e14ec81b8aca862f0dc418b509b81fe119284cc017003e01ea84bc01b00f5425602a8214a12714b4297845ea12316d42d88740a11f0e6407f8462a11b1b4c18b502b8ea640aa845c39908c5422650182eb1411421e423877390561dca842c3950b560f12841c1f10b5a0842840c0c104f10c661b88318a0ff0dc43698318a0fb17b404c8258850b0dd4142507b86de077c1c150798afa16fa83bc28120eb18c43168574873f0e2c1cf43898ec60e22839c57d074541c66f98dab02923c4a837c72f0e4a1afa6ecc3710cca19a418d476f871e176c3b782449bab0dc43328669062909160f7808904890e962c183a48fcb20ac3f24dd19baa376423c8dd0a0db158c2b286de9d2f16dc74b506b822e05ea834c7570e19419e21181d920cb0304831c8330efb216c3be80e0a0c31d8c0f38386a0bf187c1b680c104ed215e436886f10ad41761ab905b8eae0e1a1bfc74706ce076c19d837ea0b31d241be50578a461d2c211853c9f83078c1c34e9b8716160c1d04e99a0921d443a045899d3216242c28fc09d333a642c08e9aa0ab042423342d386d60b4a036c033074201b4829c7710fbd40ce1b39032a0a300cc1d0429380563f5c14982dea09f1f3c3dbc8750f6d4136417904b90de1e3a7f8cff10ffd412636786cd0ae9411e0f180cb01e141167318ec1043a36c2821c5e50c69084e0f882129d2f07c474b504186de1d741c4503f86de0e2281ec6d10e1940ee30f8642882b14c406b8414a0731b5422b84fea06f1f5c41ac837106940d61b582eb2067076c1c05031808203ec015502f8d96058c180502d86e21b6c815c6230e81151e2958546a0531a1438550278ce6042414d50178aae405c2fe50258b4a013c1db477190d61dc2811c6290ca91b06020818f023d1af636087270d7940863a98706a03f21343d4501d8da21c1a80dc22b03f140663b387dca02f2124434883aa02b02ec0c181890389404e1d085fd20231f84426c8651099403e353813f05bd1fce3f988690fb9403600c801100f9402e00c8011201303b403e50078b0e00dc24883a4a00b192c3238740a0071a9c09f84caa0031aa435787409fff12940914ffd885e3fee31386549ff306b40d582850e6e0b827fbc629050904a636884fe824704a40098122810b023c05d4083810a003c041454b8a56152a7fac6ad0d6a1d0232cc0fb023d194e32987290cb13fce2eb85fc9fdf15d431a86650e8103ee07d80f903891ebe2df8fef0f5d1056319841485070dd414147118a6218cc20c470f8e1e1c943884e8f83ea3a3a7f3c53108291fc641587f08f673f9c3d94ff190ea21523f4c8690fe51d9e3b387e89fdf21a44214fed8fd61fd2409c0bb0042047a3b6c76d102521162df876b8ed621127f5c5bf0aa619ea3f5c76b0fd51ed63fb886510211dbe1e9876f0f693fa63f98fe790d221223fdc7450c8509fe1ba827e8edf1dbc3fd4fe589463f8e1c983aa9fc303fc24c81269fbf03947eec8331fb7216c3be4fd9827204f40154fd7827604dc015438786de0e1a7eac6d102d213fa7e9c0c101c53dd632a858d0cad3a5e0308214965314b421783d908292c9e1a481df070d2b2e1b3837e959301dc03c802a958f2c9c199831f15922b2c2828ac6964f3a5c593832715a6141456a4b27965214145934e9795a20c9c5924e8f81fa19a414d41f983d607e273ec1f10aca0a4410b4e719ce239ce7398e8e85433dd473e82a1056a39d273ecf7f05463a42739ce731d2e0a8c7c14e719ce20adc15082b51cf93f467e982b7056a39ba739c2a7057639ca7bdce5b05623bea747cfd11ce33a3c15682c11ce13a3e74782a91ef53f4e72c82c11e353f4673f8f7105623e527bacf751d0a0aa47c54fcf80b201740e24fcd8082049a7e5c46d08fe39027e4c38b090e0e7a7e3c26304ca394a7e2c1db06f9) (ReplayFast.packedGroup 6 0x467e0b084f2a33b06d428047a38ed61e8a8ccc201050209fc39b9198a3370804142919983760b828cbc5b700c20f1a8cac451078d45261a39148a327091c867c0d7219d46462df918f8ed61f7a8c6c7350e1944968928380a2bf0dc48af518b807a40a40155189836a03c28c3c33922f546163c487d30701460e2f68fe6a1ff1b4487f5181894e3f8a872c1db21c9444607e81249ba7095c12985ed2221368626b812f0a7e12e440b88309b2b374c6ca821f1b4145fe3b181e70a9145f640f882ea2f72b2c0be91798f2a1f5a8bbc0c301c145d630e80c3202945ce7a982651cc5452e3aa9104a293452c1238387035206b48a451718ec23f028a2c15f228945be0fd8238a2db05ac0e251458662451282dc1e320b51e7e7ed879ea2d707ec170516990aa19028b3c165023606428b2c7270e5e1c328b1c23f1db9458634f874088031884200515f8dae0c5c8aec66d0e81456e3108276a2b31dac3d351578fae20d429f515580ae01f28a9c6db0631454619e87491595453e06080e0a29b14543a3853ca297091c3928729063206d4889503b906621647ed882d0f6e030430f903b10ce08940715149a2261cc418c514782be45163648302a287178c12a51398c52032c32b913901e145062cb8fe2a27f1d7c882513d8e922b2c37a913b90a61f4289cc22f1fed43a63a990e8a26f08fc181513596520f6406a80d109fa116401551338da244c60b490fea1b7436c32050bb8a7e42ec0ac50818e96420482b512f8eaa4372896c27f050a18b412c477b8f121dea895c7ad0fcd44a63db8776a24f09242f751258f160562891cfd705c1448628a860a8efb1b74281460b839e108c82b90ed106606743be40a98c1615d204ec0a9013a00aa88fc6110ca5447621190e4a2371d7c86e50e18c3a438288cc0c1222f2b2c87a80e0852b1b5c0b58295063544560659113848e0a0a888c1730a0121c63cb8870a21f058c3658302a21b0154109510b87b213f2884d0810a79441e2d68212a20b07842a4510382d21402880c45109f513d60b0850f0d8e13d287fc3d90a01407e80f85fca1db073c87650fd8342054287dc3d90e2b05cc36e85008c8b044c0bd463f8c8a1c5431f50f9839a43de3a68acaa1eb1dfc3eb50f381960a0a878c74f159543be30986890e0d43b682b90eba09a05f2874c60d1ff9439e06590d0a1cb1d3c56590e3a06e14f2870c0c30801437e42c864290bf1f6442f50dd83ca10ec2a450dba1aa14fa3c5c78b0fad4366814807ea1af14f486ac83510b9434e3ff8776a1a318a414150cf8c660a0a866c62104f1432e6d98daf090a36ea864c43b0a95431e3b687e2a1031bd483bc853105d41ce7ee80e2a0b30894735438986de0e22828c769105940d603580e4a057077c81f502980a2014c0e24fdf88463f7c82b483f834e20fa80ac0e10c821e063c0885ea027189c20b4ff98186038a7f5c4791bed3f4e42c86409f9318a41404fc5847a0c0a719c1090ce60a7243cc00f0036049a43bc04120290a4e1b9829290eb0e2c80948738af63faa437c37520ed01b61c5806c90db11bc719486b806641ca434c6cf20551dbe044876e90cf0db4840486586ce41621d2c38b074921861c5905090b706bc7fc48378e9e40d2415c75120510e061b3838084ef0db413b43d7871e0f5a410c1d71fa514f6291853c87630e341d843b7871a0eda16ac36b05a907fe0f681fe84f30db413c43d3871e0f4a168c36b05a11f6e1b38fc486fb0d9c1be437b86ce0dea1bcc36706f10e861c583a0889700dc7e4439d87160e721c8c39108950ece1c683b2876b0e341da43b9871a0ee2223c391088d113e1c8844e88930e4422444f58a4a13d2200c52908011e763ed879c8fb31f6c3ec47818fb61e020d3c837034d1e5641b8794900320dc40047cd906e20823bfc8370efd1e2e41b878a8f5b1f343d647758f9a1dd2405c82b1015216642d88588f7b216c3de481590ce205240bc867102d214e437886c903f21bc40f47c590de1f1241ec87510791da643a87688fff21d43ff47c390ea1f0a420c85310c120a64298828903b214c40e482790ca209a403c865100d1fde43287f6903721ac40d480590d620123d0c8690f411d964348764901b21a4406472390f21c8a41fc8770e4520f643987228aaf21042ab483b907e155a3d1c83d0aad1e8641d8556834f1e840d3479f8f3e069a3cec7a3034d1e663ce81a68ed31e640d3400d8ed200323b2c76500191e3e0e785230a7a20bc437878f02be05ec43686c90de620b443a87c305660c061b4830086070da418144f38a4a13ca25cc5270971100e294840287a30e3c1e843d5871e0f521e7c38f079d11361c8844c8a77148c29d45378a4614da29cc5230a713f2e2438fca9c5f076c71750a386e2428a1d5c393075504a629681288713079c1c4509583e24252846c3712119426e1cc909aa0af076482b50338e9e40ca122c5db048941563399054a00f0e2c80350c583c2151a817c369205d40961c69024a07314b481c4ff786ea3fda7f2c5911fc90a061ba8280850f0dd414344198a621062129c1f304a5095e0f9825684ab07cc12a44fb8a5a13ea1f1c39707c5104e2988412882314c420844178a62105a16ec37305b90b861b982e085c70dcc171445f8732117a18dc37106350c561b8831486270dc4189421583e2)) (q (ReplayFast.packedGroup 6 0xe6c5d48c20976316842df47ab99061eac0178c21193615fc5d8822b2256496a5d8c7ab005e308464d857f18a22ec40fc8219176748bc5d94bb19842326c2bf92508f573084628837306ea2ec402a82170ac646446108c9b0afe2edc62887ab19412ec60178c8318a209746578c21193615fc93583a10fba1fa45e08bc5176209845eb83ef07ea2f245e680890bb60ff41e94bc18fce1eb4628825d195e00bc6108c9b0afe2edc935822b19fa319c3d5826118292ea662883f707da49648ee402f984200c401c802d05460ac45d4802f178248ec5ed4ba998422edc628872d0e76333c5d48ce5247a1afa933c3fd0769496e61080310741326e5db8c9aa46b16842de4c2780aa471a5eecfed07a52ede6288bb7246a30ac6138bdca46b2edc5d48c50a3bb320c68cc3f719412ea69398ba917e20abc6554ba985723462017c035005e2ea28c0c667211535fe2c784a11fc52ede6108bb71a630aec63c4cc98e5a1cec35d4bb786e631441ba85ad042e003c5db859123023292660c4a702492ede6418c5106e60dd4841822f184233045dd8bdb1d1e0a8c5db4cc19842162c1b98c5106ea420c1178d310b5a085c00d8047001e08641d087e70eea01c49398125199231e4252814f05463302664cce505463322698c03900662eb268cc2a324e62faa613c2a524e6309a674c0330746414c0374cc5a4a207e265bc22d19671f7c3b59078995f0dc41b9837504aa499c1294c2f81da471a5fbc04d00e11eae1b8836f24e61eac6178cb324ee0aa41578d1919d22fdc382818f06bd1eae3d58c2098c7199c07f849f21151eae1b8836f007249e463182a9055e0a8c6578cb70b263314666835d04ba07e43d587e517ca34c423483a29a630dcc1ba868b0aca085c66fc00f00360492662c705199932de657803924d634c46bf85a123b932be10c922f19be08ac5d94c63a4e649ac6648cb7198a318c10c822b245e2eda631cc63007249d40fc4c6386e20dbc12e925b18c6097c91a8caea4f349cc1588c74a4ef30bc1588cb2a4eb1e9c3b5924aa4e70dc41b9837505320a5c2b292718036085a65bc37106e632dc92b8d30a4df023c12d52598e6a0dc439f837306ea09748c885630bde085c00c8252a3230dc41ba825d04c2095462f4cfd8b42464260ac37106de07e415782a904ba305492c8cfc8f471e8c2df526d8bb60f4a017c031005e2f72935c37306ea49a62db8061042d499e2b18019042d49962d083b0a4c712ec930c057078d497e04485db07a9497602b90089fcb01147f2524f86e20dd4927525b86e20dd48a15259831e0d6a92bc669053148c61b8836f2462048a92ac0452475494e2c88fe2a4a31eac3f283a0a49f023c129524d8b4201341db524b8b4241e2924c4bb211d491e2d583c68723198407b8390a48b00f4921c49f248303fc092523f8b2e12841d5523d807a12948a0523b8b2e460291cc0451fc548de2cb83aaa46b1c141ae52338b220eaa84dc667213548c6342835ea45f0dcc1ba8055041d404e21b9012a45b0cdc432522b86d21b2441e522986560cdc59152278e9a48960eb9116936748944d98b5d084226e24d9c423083a26ca912c9bb16be107c5bd522380720e74895d12b03f148860f981f1050145763ac85d10ca13e8e338915c9c2f385c7d182c51d09487e340868920e9487639384cca437079421f875f0a9510060628400a4331c9c39b8650a42f012c019807120a60e7a90ac1730dba13fa909c7510d0a1aea83bc74720ed03263ad86ba818f031c064802aa4231d6c862520fa1ea0e02906c15f0d920c02905c75b0a8d48260ec841f22ed481e34a813505a948160f19040a28f0d1411f9146a40714540be47c78f821f1a900c2271cd547fe2c583a2a3fb39b41148f6aa3f736ac78b822b1cb140c604781f3206147e6287850d173147de20e8a66a1d7073c0b0850921d614ea8fac13f099d42ee0ea90ba93b3141c4ec51f383aa0562081c107020607128f8c03f010147be22884c6a3db004400c8080a3d7074c19b874905e60df28f4c37102ce071225cc1670631102e0da83ad081612e422184fca3cf136484e518384ae18ac8c148638c66035c20b467b8b0e0e84431867aa36b04d48da51e5a38239c28f1c30323c31f143e851df811e476a8eed1910741476e2f18256a1e3076c878508d82ce42328ecc1d720be1d343db87cf0701475e0b0850d20d51ee636587b8a2d320f48b451d58186072c20f9063a0c645328bac74b03b245d23cfc79f01c1474e01d80baa3a3114426550518a46135c09790510a7d47268e4816d052d473e02581fea37318cc8dc51c9a04e472414c51cd8bd609628e5c111039205ea37ac6c70de9472633884fea38f00f403e416582ca046c0c880b906b947161458ef8a3870a2c81751bd8a2207548de51c181fa0a5a8dfc13f099946f626c90778a7641dc37951098e8e44228ddc399072e13f28dcc0d705091ee611f905f0f720c0a8dbc1f71cb146d634a82d2a367105483e90ce87bb0f740b88500a36300f403e91af8036047a8d5c3d923551dee3bd8150a35b05b40e250d3a1a6038a8d5c7250e5246a628091a7836a3f9a8cdd03f0e4e1ca48cd508190e205f23dcc7c50f711e663c487989fa717dc211874720ae4204419871b1fa5469643886f2a347010405d478f8a2a1e3a8d0c28905bd) (ReplayFast.packedGroup 6 0x2b3c17989f0a67f0c14964532980824ca299ec7b10fe2409299dc03310e94ce60ed9156a19307948645337811e09fa99ac111217b42f429f533382aa066c0bc5331831e048a717ce2f206e1f6a8abc74f22ae1f6a997d08700dd4cb62738440a657078c81f5329831e204a993c02101754c960578364a64708041705321822a28e298dc03326354c7e02b9084a63b4064430531b80de4c668298860a60b0e948089304a62f032c13f463b9066216431d53158e521cdc35c531386822d1a988cacf066e2b92566c27d0c692b0e5618337063e2b32561cac306562b5a987c10105354c3602b83c499cb33941d0530b8e621ca4386530989ce482a828c1d520a140d60e59034852715c414948758b0621d2911c58b244545d62109174a407073c90151bd8e8e46f288cc1d722311e3e195878ea60f121497b52e18b4e4b8296ec10525b948be284922ea16715f485953058b063fca8fcc50923f14c0e0eb914ea2430d14890511d83b2447294ec58b25394c063b0903e840f04ec103501b8062406a5edc22517b534662cb8d18a41b0cc49065249893249228a8c1cd22a145360e7914c90d70e2c43547db8e9e1f6a968c42d25a1477e13591dea137127c84d52ff89ce4842809c0cd20253f562968fd4a5fb4bf497f892d0646231297fc325067a22c297ec915127a0cc445952fb86ca059c18d52f98afa218297bc5870745049e07d8126a5eb00f409251bf8d4e46fa979c5a70b521d02978c08f01160a0a977c45125d54bb65ba89b7083e2d6a975c16909fd4ba60f08544a5cf1cdc39886751f7d4b9602f83c2a5c717941f152e18bba16342ba52df8b5e0f12900c05b0389081e10382e09f0f08b49004e4b96d6136450e4e0d9c1a0abc1628f849c1b38f41588e0c9c1f392c7c382c51c1d392e15882af1c954b760dc81b725b73e8c14e52d98a6203340e248a383a60552450c8a1114615d296bc1cd03ae074c4be52d5904e2042505d2d5022e044450552d5939a045452a4e41888a143472052d38c5615d2968c3d9259f46ac2a481a9035a1404966c7311fcd461e0e7874f230d4b2e06184210c3a100a0f3c1e70ec6151a964c08f04b14b1e39487310e0d46b629691aca45f058491752c5839e05ea917c1cf02f91f6641c87d9206531ce6a4922f18e54b0e295852d16ea298c28a8b7898530b141598c28872312dc1c852c1831e023c13391a2a57f015403e52bd96c6135c5b352a7a5724a9a804c03b20114aee91c8be89a97352c53a51ff894247fa95cd2b917d2309415c8c7ca57312948ff52b787fa13b45ad52b580020e8a959d05518814ac624784831aed4abe24184771ac54ab60c780fd024d4aae0c791a2a5531a141b252a78e7216ec39586bea22f1cac88b52a5811e095a951c0fd2543063c7e64b8b970214445c5529f80aa47c294ec03907414a6e296853101220f8a7efc1d91fbd4a66179929782aa4a563c5837c8f2f351c2768d6a8e471e5c39152938042049a948c60d06c94a3e07e811e876b0ff41da501b8afe406a946c5e304b14a2e0ed874f070240dc717525d8a5e14b424a925ca51316547f14d1188e611ac8ff8d10a50f178c30c5285a1aa1902941c52b16cd4a062768ba8a4ff19a493ec0fd05392fae3348beaa4f72dbc20e8b70876b013c2d283b4a4f314b429883fd09da29b293bd0bd0a7549d63f983a4a4e7175c408876d0fee1f8c1ea80030749499e2eb84ed079d49762309093002615747f1525b8b2e128491c5259883a2e52928c49d1b1d48f62b58466a47714ac2968a79172e14245cc522f8a5a14c404c85ed07c548b6334829ca42f006405d51ff8a5614bc27449d18a5614b44e851f78a5e14b46c351f58d0a048a8eec21d242d445e39c86b89443107c0ec80c3222d274e4e98a21144e14545144a218a12143c51649d1943e288428489d0a2b703148ad51cf89ba206e40d87dea3231d3430e81d7084245ee86f8380a2b3435432150dfa1be1f5289fc1db0e9e1b1c2838337245a44ec379512b80aa02026c7c52f0a5a363a82ac6672125363e07f84609b0f0e6482a46f78e8e1bda6a9c7552189352e53c8d358a0e29ca696c6dd02e60c62690c439227d34760f8823293b347dc52f49d393a627644ea4d1989360eaa67ec7590d7d33968c785bc999f088c2df4caf8eb64372655ccab05620acc6c14cab9b0e0b146c74c9b8e6e193a633c6d109f531462b28214982b45640fc4bf18d3613a25f5c30505392f962d0804d07690e362d0838c97b7168c8e74bd78d4e47d25e6d0c707452f2601c91fe976730843c18bb2978b1da43e74bc1839a45ea5d9cbb317822faa5d4c0f717512f061518bf097670abc15c8caa9753198422648518b261a2a3d4c03b24b91e9e136835c8f071e9c61047658eca1e0a3d3c7a717ca0b143d48ca48f5717642fd47a986e20dcc92b47a786e20dcc8e0402f805e31d49398c50871b0134933402f9842326c2bf81eb005e1eac5d4804307e60fb4428838d0b422ecc0fc87a50f521e9c426876b178a2f0469a8d530bae3fcc3d086e90cc235746a5859709363f8a5e2cd190f5521463d583ed07e60fdc5d4802f1842326c2bf8c5124d634b46908d1d0c72175c2fd88510f5a07e410c822b245e2f125d9cc9b1842314410c822b17652f062d086390b792ea65d487aa976f01bc84385bc9753))) (q (q (ReplayFast.packedGroup 6 0x3932a1ec22b043a3b1aa1dcdb704523632a1cc7dd0fd20f52a1bd09f08fa124479854358456087c6ce43d38fe60f4aa19cdb91b1a50c61308da6a85f3af46d5821d1cb122d67a982611dc9227647288b51286253426c889ca153169c776c58d0ba53b667768f2704be39aa767d3af231203c496c93d89d4f370c744821d1d9d393e50484d9167936565b784d514311f2619187c89267393c6ca48b5929a250c49990a91169393e75382250456393a753cea7043a3b62a16c27d27ad37866f081471d1150ae2049042a7e707d49f954038ce6500a2c4c5830b1136a66d482611b214fae7e393eaa8533b7c1308e5ca84f397c1308ee0958b2b145288acf065a2c8a8bcc4bb09d13f1e7e38eef04be39b24eac9d522f14fae76e8f2904c2396a86fc74d21be43e2562d3eb06720c8c56253eb946e0c8452547c982be2f023dec7c90f7a456a8bcd3eb22f150960ed81d314314b160b08509258950765a1941d1689508e3a68380a8433ccc40f8e66a83f1d343204feb9fd637faa0ec41d1675506e3a590daa833076c3a7853f206e43c2a0bc74d0c7950561ec8412a8271d3431e885f21ed4db604f936c93ab4fac0e981cd13a950461238167069a0c629d3c07d046907fe7198bd6809f013c0ff46458a2e19120c0c11103014e0e9c193a71f7d503e0e981c91311384e7098f71055e39faa06c1db0a7d502e2118a1aa7e74fcc0155409847608cc01d92bea0d30d5430b9068a80f03f49d2540581fa02e49d2540382121192a00c35f04dd207e2c5881ea6cf013c9b353ff807601f2031c3bd00c54cce0e4811126654ff607f84a8a7f70cac52553f9a07e4fde0d582e0a78f4f1c50c53f586522c8a9f9c73f0e7a04049b5499982de26627c2c5690ade18d27bfcf8505523aa273dce911efe0ac47da4de79bce0acc73d53f18cd20a6a9f7c0cd08251dbe17d876e9c230ac470853ed8e62099c18b93e888ab115426553eb83b6073c0ea89cca7d3179c12d4b518a1a2d429f3c1e50a954f962d783c09f2b3e5470982b31ee12c56097812d16290a4e1038292a70f4e349c353e3863e0cd419b8a4ea75f06ac9d75179941e072452c44af8cd212ba1bec11f0961060619a837d22f206029f0c0fd1f994f7e19a8a68a637160c98d4a45866a0cdc52253d58e7e1cc439e872927a94f7618d835ea7b7023404581c4a7b3016c1e253d78bce095a9ead091042d3ace0e78eb2a7a7045c4ea5189835246229e8c4a901fe047a257d38b095d4f3e0148027052a3efa8dec6c9065e46f29dcd3b90f094f3609582e2a797179c12a53c986962cc29e3c41d14214e6e289939aa78b13644f852778e8e49da9e1c7050d154f062d385d2a77f00741e2437d839a0cd41be53bd83e208c29ddc1d9083e14fa9dcc1610ed14d862b2856b0c69219608981d3067a145c43287d30fae1e243ca9360a76f06ac26553b5872e0e4c30683f8a7670b7c16e813b04254ec63a381110a2a4e6a9d7c1bb01e14ea6398873705224ea417153ad866a2b3a81cc16920711f1628b87c4a75713948df506b82be0ca4835527783aa136408a851124ed4ea60d9831aa74f1cc439486810e0d115e22b83d909f54e96020811ea747177430c53a183e207d416e539f8bce4a929cec7310e521c2a9cdc1c90a7620c4417878920964d869b08154a5a718bc96953998e9a4a5e1799296946b0d0c51a529783a64a5a9c9c4e327254cd609681d505d24cd29cbc67f0d754e561008dbca52f044419a9296a727114c9c8c4cb098e04f41e2538f85e62b3a9c6c399072a131a9c5c1f5073219cc2ba519b89ae2b7242dd19b0402216a9c4cae1083a2b6244ac893112a15d298bc03b0101383e365816309e527ce0f981f1262d272670789f3022e27229c3cfd9099928c63048a3081b303640e25379899a4de426353858126095a518c43d0ca521c608a8a308f8b1bcc438817a8f371f143cd510d83f608ca85fd10d217d4e0e34492c6a703044c0bf47cb8efe1f2a990c609214b10e4329504d83be4102759c343209939e6088811514ed383e08893209c1b429429e4de5840208ca4cbc1d503a2265a6cdce0f1bca39e475948539c1a3aa46ef82b31ce9064e0c98d9a8def214c37b537f80ae104a73cc2b3058a39e29bec1a909fd4dee28a833d1c5d4de609c8464a6ef06cc17147718ee200329bac3332671438e3a790e30fb54dce3c588a2a6e31d2c29f45378e9614da6f2ce0f1bc94dbe01c83a2a46b01349979234a6db02ac7eb463b8e9618ec29f47998f32055294ac1d302220cd494a8156a6d704140e25369819a023404892d92692104a9b3c5a507714d960b9816b08c94d8e3748ae49b7b04fc1704d8b807e4afa662d2f5003601f2655c3510e19207e01c8cc4860f04141834723867a219237ac81f0fa106560b090810de9064e6558d8b055e36f20bfc17f032606020adc5230e46480a0abc15b032a055a9b0c19b02f5413628a914d209a06023c7c7470f1d4d7e1e280d304fd4d765a28b1905da286a4ccc16b1591264e4cc899326b710744cb535980ba08529abd2c9069202129aac053099d4d4e4ef8111145d4d4650d84d716e14d3e0b9831aa69b01841095337819e4cda6cdccab1b354d2e025931aa693017c26083c6860f0c1c14e534780aa014c1715217801e485a9a2c31b06b54d0e1798a88a683) (ReplayFast.packedGroup 6 0x431c2458ba7073a1f7464b880d29c5431e2ae85771af630445f18ba7100620146b787670fbe49941ce8d2908f249246b24087800615dc86380870742325e20d87dd0fbe1d9c402926517c635a46978d7318cb12eca6d83f907b23a6a5f1c5290a465332043c5270a46121440d83a2800715dc29485251d561f743b387e924ca325c1e583d10006021c0448c2318ca2f8c6434c65858209b41358c6497c715dc8638ba7192232542ae855b249212eca6d871504b20b145f154db8a4a149c5b64eaba53a0e742458c46992f321c2bb8ba719123254a6d94e11d56325c61f54e18072431c64854db8a4a149c25d8e9b07b22db274dc5290a4e2d6264bd4e30eda1f8c1ce4be78fda1d9c3fb87dd07a2000c1d04ba78a4e148c242839d1037206c26d402d994e00b464e858d174e15dc4308bd9175e00e474d4ba78fc620a45d38bd917a6122ca604ba78fba1d9c2ae85770a52149c01990c7174e121424584911ade35946089249298a34a25d3c7e31052328ca608c96805b329c5d385770a52149c016804700ae2f9c1ce87dd0fc61d9c41483b3298234a25f3c02d00ae011c5d385290a4e122c5f387dd0ece0ecca6d8c3497cf4a74623402d805a471c5f354dd890a530e2458d6e97cf2f9c61154c18a4a148ca6e4be7858a2f9a5d3cba7298652ac03287210332069438b863d10ba1dfc06e50c788f2431a5d3d4e1189100b606d802d008e015c29485270a46530c21388030ece0ecc61a402d81b6157429485270a462e9c242849108f200b4a618427100620143b387df1d3600041d98c3517be30fc9248c42805b036c2bb85290a4600b4a6083a0974f036c2bb8ba6a18f0e8c86394e38a4a149c32d8446805b00e401694e18b1a312a5d3c5290a46109ca53839c805b00dc01685610abe14845d38c1301d6039c07d809f00554b5629285270cb611d4a7092d5088d538629285230dd211d428c54df812200aaa6dc0390a4a148ca6d83a50fc620a469494dd8dd21462a6dc48b1a5153662938523029211c426e80f5101a2062a6bc08b29ab02447f354d38a5214942eb83cea4cb14a42939264a9a3431c07ac5250a4e03d422454cf8fd2208aa66c6390849532e07f802aa99314a42918b5ca98f1d6c88254c5809a0ecaa61c5290a464a74a60d4a7084d52ae2948523295552fe3ab838487ab175c1ea4cb78b4632daa5ec515067a4472a5dc74b0a79438e0ed90e2a97319f434192d2a96f0dcc34e87408c071a3439b82d503f60a12054c603015152d63149464a5b3130c96c54b180c252c2a59c5cb0b8a15d27e7cfcf042d52c62db83c4a95f26f40358a1ca39b1a8c266430b86164732a56c6291fee52b414040cf8032033c10a8ff68cd719bc33587409d57122c23c8eaaa95b033c12c54aba53a529c21254a98b5a0852a53c8070fc1529633286630e81528e0e5834502f9115e36a8456a9431b4c18d549f83ae0cec565549d8eb2408a866c0c52199526e34c86970ae9526630f8866a92f18742108640a41f075c90780e28f171e2ca11549589ce079aa48c74b2921524e3a88706a9230764211853ea91f130c02f83c680eb1a6c266407380ea0004039529585e64a52a2ec04324a53b1e7b18f6908fe3cea111d45d1d8e08a41118e4ca91b16cc3a05481a4525202a45c61d0c3e2c0aa44cf151e321ba478d5487a32e0a1431993e4a90b10b44315221a44200ac7de80550509520e0eb8acaa9032d1c18f8b32a8ff10b420a547da8da1042a3dc66708bd4efe2b493bea8f34c44989c333262551de47288e700554a165619284a7b315949ec5389a7123cd47b484911c0551d62468f30a8e715642b18618a8e301fc0288057082d51be2109226a8bb3c5ca2e8e58a8db0f1c02d8fe6a8d73cd47ac847b1c0551a639887250ca1519e39887250ca94a9e2e585c52091171e2e385cd2091327e9538c9ea8cb1744a31c7590cad51862d585d2a8b70e54a2d540f952a28bc1918a9696ab1d2c3a38b5494af144c2828a56959b179c56645898be216229cac1d1281d4c1e34e9394a20700cc9834dbd8da2440a353c6a71b794d362db934ca11b0d448465135a37644d29aac05726a93b1e763821b1cd542a632390a8a8bf2dec5bb850914cd517610f8ebca8b716bc2ba5011a0220e72425c5f9100a212aa2cc1e50a91515e0768652a8ab169c2c885d2a8a7005400e8080a8a3015c96f544f8b4e18d2a26c1d310bd390e436846f090e11b4721544b969a29542848b4aa89305643c58378a61b16bc204930ca86f0154a1a541f8e621cdc267909f836613fa413c8270fc1290652381fd14813faea1b8feb213d4a169428f26a7134e24704848b1bed4e26247848d1e754a1672d821f1d7d14de3a592850a6d435e2d8821090bf217ca114ed38e96435c3204e51a83e508a55ac4d515692b362d88acc9b4b4e245714d999b4a3a347288d989b4b3b4c728821b1b493b4e6e4821d1da5394611382211ca1511e7b58db9045639b2a0bca9b15461074552485f90be505aa22ca9715160ce45175443a83e43daa20d3c71435507e42f941ea4db0224936543f83e609ba6e3ce151c4211e470c4da3844e36726cfcd9f0452086c6d14d9f9b3e371aa1ac5b10425367e10f8d9e9f4f50d4248847b1f4d50d67cf847d1f31416677482611ec136de82c8db7286a363282cd43d20b2)) (q (ReplayFast.packedGroup 6 0xc29292d116c90eee96894da833f199433392ea805b05cc36e831680070eec01685270a46288c01683bb0a4a148c2938b9b0006067c53d811508122e847ea8c630979102637085270776148c0168003022a067c53d8525173611a4204868b0cca44c2204c0030a4e148c20d85970b26163c3fc8b9f0812345c60b8c631ad211cc6bd44098c7232720cfc5270a46044c0bb84690cee1c740cf81990e2e048c25e8409174112f6293852312d225ac2928b9b0a421b44a5c94b716420ba45f9418185e606021ddd2d10775103e2d592608777536c016c41b005a06b41dd857709ca152a1ddc40f08360f6420883bb072a00b496881c10a42000ca5284690a461a6c3a086d90a060fe42c9894d0ae9103e01681bb036a000c33b871d033e066438b85230e6e1cc420784cd09ca286489890ff14ca2df4204c3430cc500b625e841b1a4a12f40168805097610244ae480588365052331c517234a1912281c5971fc600542ba44bd900e00b2244c62f0776105a016c02d0836150c2bb445d872e164c863402d883600b46924425a94a199c33181bd099500b601683d9084900b6001841b08ba199c39b938d0c5618bc0168574884b000c2cb858f091212f468284251a2912f625e94d31a8630dc31c94aa897b1fa43ee87f5100a2f8c94e8c488913000c2c98ca288bb1cdc64484cb0812140a016c52325a22532001c41b097a11742a18003083612f4611845d233a1c9c6369179194e14a474d8b568007106c25e8c2308ba46743938c6d22f200b40018ca70a523f8c00780450a8a06ac266908509122d5a636cc6d23a14676294852716b245e622e92d1184512266b88489182544060b6802a9d37530c24294ec88bb14a42918b5d184612f4001852308363a6c1cc8eab08ba25349699101077620942ba83df235144069698411082e0f7c0dd91cd0ae93fce39486ba9d57149c2918b6e9d37308c1ec841b0a3a308a281c1b303764b342814d2587b23f9a644c4c9098e06ec39b841698db06ac2a24c238aee12f420d94cc897b2e9c2928523097a2dd2404c41108261cdc0dd84ce897b12f4404841b10062e9c6368c2308d245e2637c6d10a0531b625e880912bb106c28e48038822104c398919c8a3b13ec27e8731234d12f62948523174e329c61184bd0a391df60b9877c897b2e9c6118809005a000c65386d109f614040db84690a4e148c2948b8708ba12f4368895f12ba148440186b50e0e4b843a04c23974e14942918c2318da138c5c94c6d974e308c294852318da138c5c14c6d883620246118c6d1fce10440da84bb09f931b64048c230e6244045d3852316cd308e2938523174e2dba5e3c75b0a912e9e27294db1012106c96784e51d35209636a86d90ae92026293852910120f645ac84e50a52148c40483d916b9200e294852310062e0a405c0cd082d2026a6d88078a4a148c2728b74900735e4245848f1a2a48e460945778a4a148c5ba451d8cf22e32215c015004e0482008c0112525109631c8576805b14740168ba70c72329c2948523084a10ac23484951aca538c7f9880e885700b42128ba7194e15ec0018c88884b2e9c31c8ca70af6000c29485230856202c212880910525304234848f1fc601145ef442b8006329c2158469091e0eaca73442b994e15ec5d386390dd231bc40185290a46530441288050856036c40383ed1795201e01f9154805b329c5d38c231a26329c5d38c2325aa342c0168673196a0ac46184803994e2e9c61186390a52148c40188071a05200e5d38639194e15ec00185290a4631b41d5842510061d9c9328bc7101630d2636c51d174e18e465385290a4611a424a8d2510061092403d2650fda201c212451d994e2e9c61186390af6000c2948523192a1094404881d0a3a11a42408c6d19130eac5e9880b188d31b6a76851c98cb011424e8fe2984715ec5f188050fbe3aaa5d3cca7299e308c68b8ba7091635ea5d3c57b1a2e2e9c6b9841b073a1f743b3880d24ca538c6978c651ad1308ea6794e9190a0fbc64485290a46329c2bd9263073a1f7c40284250c6e1f8c41487dd0fd2000c292841b18460f3c7f485d529ca186463686e10a31498e2bd841b0916124423c8d41182235946118be724ca34a492485650ad6498ca728bd318da21843f98fe897cf14a42928be6a987530c68754ed8902344aa75c03d22a953a664a94cf194e15ec5d38c84a9cf48e45d554e58a52149496492a50e2a10545ad54e180863f8aa67c3f7194553363ad85429a4b1d9c406926529c63492863c5e10ae9318640387ec984715ec1358c2307421f743f48fe918c1308e01c8c229fe720142124fe98a52149404485db07ad325e3aa854298df175ca698fe90bf12126a6994cf2981202e11586390a52148c212880b108e170a2bbc5290a46534c2128085900a1fd2001c0030aee02123fcc5290a4e148c5c386270eb2193a2bbc5910b2a1fe420d86530c7215da3fcc595194515de29485250a462d7c5bd92d116ed1476293852309b502160018591189216546be8577194e14a4292852300860fb46bc8d430dd2534c3fc87f50fd220a440288490a3a109c7f9817701b60974130808518dd000e0018c84810f063ca03402d8a52148c31c92d5084a342c40188090ece20a493294c11a06123c2408bf92492343a001cca70aee00b40018087006e) (ReplayFast.packedGroup 6 0x252426b889e9c8b1a7435d4e43839a05840bd46f38d8e1d243794e23822222da6e8d0591ccd31be0dc8740979b00e42c58bcd250125de34e82dc92eb059c189444f8a4e14942274967853e23f24b0c75d070924be7338f13072e3d141cc8f570ae200a41518f01053a0be43be84ed1ebd21862c18860925340641d14925a63201c248ec72f0e4a1aea487c4ed24bd013e2d2804e920b02242ed943891bb391423d8fc28ec314542838760917b0e5c1cc8c6e914f134472148a5885e0e541cb94fc88670e541cb86270866104214fc29f1133481449a488d8eae4caa445c3f501e11df61cb839912321df44a54883872a0e64096812f121e2f5c4b5479391062f5c445429f853e221a3b0c87b1c52223214fc935209a0a7a1bec4e327190a7e49a9503004a005c05d9149116e0a7c1c4896111320df43c991792a021d844b388dd07260e6484c88a700d637421bec935004a005c05d88992a060e2445b8393072e229445e837d0ec2185c22083f88ec325d44bd437d80520e4c00b83990ec2184485888c10d660df245ec935004a005c05d88b707122264452950312c222f42208f4e918300a41c980170732542245ec61112b20d54342870e914b540c4b091490f2722f43c94899aa1e099ca88479383961e4c0be892923aa24723c9c1cb0f26412c7ed882f229a45dc4af429f8712216c0e591492a062584452829f123a2414061889922f224ba44cc523229a20bc41c904b11820c74a878899124a05841b548c1a40648bca86429faa0625848a480290ae2216c14f878f118125be314861122b923068bc88c0914b216c0e591491252243c452897b2a1605f43c687c305164832452c029072e0e64a828355274a25bc45281110652388a4b0c393072e106c1fc861112c225dc210895e92c3107c2118960915f22bc5eb88b8aa230e5c1cc91bb09f606d43988282aa1f0e5c1cc91bb09f606a4392838692eb14244ba4e779d6239dc1538e8aaa1b24940ae91ba92271874a0d48c7835a4342460c9130516231c0148017114e047c0888df0917b22f4287851512dd22f646085071179542ea8688c10a0e542c45e550d8a1e14544b7950ba37606a4820538d8d364e323e2c1170cf21f12a84c11f0955541e34d84e5271954161cb839918cd540e3198395072e035c20c55018ae2157c34554ff872a0e5c3138418a9fb189c2084e2982d246ea388c0d70e21389e8f0902e9c47388c71484ed1c4d04a69168e33020a04a2a7dc69d05be06ac82054f98ab215942e28be28cdf19bc22f44f78e8213dc3358464a9ef107454d54f5839e142470651098a2a073c88454f38ea21ae435f868509d11f462d9869b24c11c8e02b91f08def1454391833d0dee1f42946c5dd0bbe1d0206cd3db01b13ee615d82b51f7145b630a86070ae909ee13d916d251953c683a85750bc60a0a4ebce79022e275aa77c69d242553b63a886be956f17742f190f2955b2ab420f8ab6a9d304e4a6544558d361152a73c7370e521afa1f0c0d107c1539633e86830ae9537e1a9907aa9b71d7481a54cf84ae094c2f58316a9971a6c26546638eb2198a12ac5e304a946d62b591b4a99300dc1d054c38afa168c67254ab8ea6195aa37c0a100214ee639387370cad0956946825501260a121f0c3e11fcd4e26719900ea6d73d547a684851e5d10de0668627086e3f9a279c16109e514f60e785090a794bae2f1826b25914b56545899b00d627c2967cf05055e3822966ccb325f146d6124886e8f8f0cac14591c30f8e46d2667c5a3199d4b2e20294b0a53f172ca4d517d842a420c02c8282a1eb080414247b3839a508c3eb877f03ae45da2fed0f501bd091613185fd0f6609120bec15f066205f20cac50f032907fe0ff900e89e7073c28494bb22fa13ca949c55b0ad61a2a931c28b1ee145862979160a3c711a40919388a3531084a21445982da116427e51a781f604920cbd08d062e1b5c34540e5807a532a06fc0df032e03921b5c36b025a1e728d2c74902c2143c5e0519f818651ba8cec6d30eaa452c1a883f50e19434e06190d3259543e619190f902be478a38cc719060146163b08384a2f30d54a5f5159856639ba614c76126552f865f08c29189d44ee86b90830cad44062ac85650d15431e10d821d1b55368e6d18ebca06b1a7435f477b85ea01ac0e881110ef640d2840c61f0e96524421191589f4f524421190649b8f3e9c6e350258ac615ac14e93b29f4b500c5eb4eab82ae3a6e0e991849c371cdca1b82e09ad317443294c9d8b92173c2ba4c899f363e9423d8e1a98db46fc9a686a698470dcc09b936b17e71a7416f4be39f7e19425d3c7590ca92e7e0e981d7130d2e6e17581fd1d792c8625884e8909b12dc81247e18a5e14c438e47ab8fc221343d54a7b87fa12dc5ac4a33845e4a7a1e9c3d32539113632d844c944727a40888a3292d314348cf495d835640fa4a6c69b098d201e9dc8154900b1a1c33f85748ff30dd431887408cc73efc32b400380062e9c331471d8b560f02331c41b299a000a0b8c171220115de01d94de881342043794003a9921024001841b23550e0e0f18382881310242bb451d83ca1512204c75b00050eee89d8aca80070eec2bb84090776000c291841b07b21474281c45116cd12f61ec91a888130eec75543df904a15d41ef85008777106c1dd854309c2)))) (q (q (q (ReplayFast.packedGroup 6 0x24bc20d8081028622841ca8397004a007c3ad950709ce252447f889f110e251c097842103a224fc9688413220a252c05e8113116d007e4a7801f0101009620d80250052106c1ca839722b900a6040841d129d00963ad9458803f45dc7e54017804a007c00b4025818a22840408143072a0e5c1cc8bd72a0e0df44048909128e24fc4a7889f025a1d2c20e82f8803f03144508143072e0e6427584fb237638a4a828725035215243be88b712b2253c44f83292761005e00b88a1125e02040a1843f09ce253c4738949113e1d2c7e580b9025e388c81b40178052007c0128017016251da062c8a1125e031427395070866159e714843f802e00a409281430732252444f8947129604542228e18886710ec0aac4e7116e005c01481252a0e050c45083991292227c4a3812f1f4e0444720815512961df43c3950512160ca4825864512b10316062894e85f3045481b40c585f20194040874b0836228406288a5110e0a7ca4881d911fa20b481d861f210203043db88d70b7645bc13c42f9818a050c00f801700fa36aa062c89908362292040c89f12a620dc432801f0ace085c04085d1002e031449a9205274d03167e1893f12a620dc47e80c505f22194484812d110222840e9843312b20cdc3a491eb252e4a643eb88b7022a20d40568947110e139c9dd894e8867074c7e1893f0a522194484812d12a620dc47e80c50ae200a414d856d116e423421f831f1231031605e80c529fe24fa17cc2f9129e148c0128029003e005ca3b8865121215c414d812d03aa10cc4ac856d116e423421f8327123115b647f8143114204443cc815d02c222f44a5443f90ca242447f857100520a6c1cc908d1faa24644a581630f36470a219c2f9129e0094014801f002e51dc0a188a10682256c9d88935209a22da17cc837004a15b412b8029003e005ca3b88fd10ca24244a9857105362204a83843309ce252444f893f024a251c08a843f1c6a11143b8894b05f20a2c11f83272a0a38a41b18ef0887f005c432801f0ace20dc10b808112a6174421f93a6906f02044a98143114200a400f8025002e0a7ca5a841b106e51dc9ba8da8906f254c4b780808f771d64858408192a6257446b8889003e21942b382150102050c1ca8909110e404c853893f11fa031431081fd04f21eec3db87c10f9e481c41b89492a0e253a040c01f0ace085400b829f121223f40fe80811b39257600b801f01b601fc44481431b5522960a188a10fb1222643288a512a61d649958935003e159c10a90a711ae24245cd88fc8fb31d3c3ec486592a621944449099028636ac452c88711ae01ac44f488990ca22944448395202625748288e3f0c52446c0a188a10052007c012801728ee24fc4a79425015a445445b891926f60c8c4ac8e2f22ae14244b8495d802e007c04090f48617099c185488990ca050c8db88d690cb2294440869d072a0e645eb895d12a6174444488651c7653cc4ad89589c77253c432c4e7087e219444f4889910e050c45081d711121d3c81987d7106a3f2c29f48899b52227c4a784e710cb251c0a188a1111234844ac8865116d36a621c894e92bb254c00f801711ce23d403e843d0ba2447a47ac5d10475229649a875d053e229471f895d20a1229647a88a49b4736a46e448f58ba2254a452c23b126a007c00b920500f922060a188a11e252086308826e8f0b08bc2e947618832110229bc88111421d842fb85368abf144c8354143913e050c90282f312690bbe8638da28287007c2af8567002e01f40a187851c7e235c17b82ef126a20842e98db690431d6481f81ab20a224223c2c2f3053d050e71d85710052050c14f82ed121208048ea4143914238ec1ca839911ea46a45eb81431232221c47e8949121607440608527025e1da43c2877702a620844a78fcb01c52086450892f09ce04544a3414d904244a4433414391fa480c0fd8143029a0e541cc91a917ae38ec47a8919110e25240608527241a254c48581a70f7e4334452893ea41b030430f82790f7e069c485c16302be242a901d1a91c7615c401491d5853a25da8d4c2e9121143d621e93ae9c770bcc49a875d1c760e12828c69d05c138ee49a875d164e0d1c00b8025240a02ea492c7470a75044e2928112915f0d2ca5f480780662492089c113100d1dc64a484450ef90dae2918395073241441b588ae80e31dc4038488987260e5c87a83f89103187430f88892a062202479c61d0c3e23cca8188c09c73108c3204e35872a0e5c1cc8e391c760ff471a50f5804a005c8a5912f0c2e02ea839c11125891f663ec940ca06f075485e4fcb910e107c211893f1f8722944a94971aa0a106c20e93b512e123d61b4836d11e93e9e0e481d110f53c0676d8e5904c23c62716c1d91f4d25ae0ec907292cf032c87a49638e8e527c81b93ba92b70cec450909d0a0e1454485c94b1c5222da47fc36706da259a479c3950732242c5eb895a8f270e541cc879291830e541cc88f317ae23fa450c4d1271a228245cc61d235122862688f01118225ac90884d100520e4c00b83992a123c0446088b90ada159c2af8571114200a41c980170732258c09081131f9638c42358e2c918313448ea88c11f8547562689211129d45de1ca8397083610748aed3ef127d416672c895f903e3c22480c61d0c3e257ca8189009f87227c26a89469e03) (ReplayFast.packedGroup 6 0xa2c46f824105ba238a121c1f503e6020485188828483148c3be836d03ea07c43a790f10fae1f3c0d388a9107906560ad81f503e60204851877d047e249c0fa81f30102428c3be823f0482090c44181f327d607d404090a31cb60fbc1fb860d07ea3c8478e892b1e4610741e9415b8102008c00a815b20b60b3405d415b832a07d40f9808121460b340ad88e2859b1c64040419584ba07d40f980812146220c1bf415b86463b72040c023002a065412e82cd017602040ca877d02b6446c189823f122d0c4e2b0856f032a097430c82cd01021a34192896103e63bdc2fb892b118624ec8a291e122a1056e166815b01020c940ca877d062622c428a892686ff07cc76e42cd8efa06541668313847e07cc3468edc859b06544b08081122a0c943a4815b0d1a09742b0856f059a1864690892706fe144445387d30fae247c0b488170efe02bc442877d03ea07c41f783f52232482427e85010a6a246c228872f0e622ca420889210376102c17181351205056e3468f2481031e1c0fa81f3062a1c94189816701020c940ad90dd0dcb1dbc28a86e482b707d40f9831302ce06540ad83250e92057418a86c30d1a2f043cc85f127d51e6689e81d311211e1e0ca81f503e60c4c0b388808edf22ec28388be8dcb143c4b6415b82b60b36447819482b707d40f9831302ce25844598325010224dc2878899120e06a40ae83150e4a1b0c346877d06da07c41fa85491f023bd476b8939059a09d43a3815a8d1b0c940ca825d12c207d40f9833b068a1e644ba88b2864b06544b081f503e624f41928321067224b44ba88c4864b06543be8961127a07d40f9868d047e24b404083131132059c4b9815d1222231429281cd05ca0c943eb83788d1b07d40f881f31d763bc477982c9113e24422b6c89f12050dee3eb877f26061df2167c31f059d0c963be836d03ea07c40f982e51ee23b3477982cb04e6069a167c2e524c50656167832511e21d240ca877d06da07d40f88d1d0b76224c0e989770ba2237c47782ed0c3e508c783885f1d7a31ec77c87cf0dca0b3441e4325864a0652167c96111c60b3c1bd89150ede25844598027002a226c08f81111be90dee4b081f503e20dec4bb890686f70a2c195c1f51df50c960f88231016215b2167c96111c622944b088e3127a1dbc1a188b2832b25840ca82cf127a238c48a832b12c2233c0588886859f0c9405882cf032a25842b985610ade07c42b488f111c21e6c3a48ebf1902396c10d837b0fae1f3c45681d311290c96167819512c20c9447888e110fe1e6c3a481d72906320445b432592c2229444342cf832a1df41b681f503e207cc46d88c9119a0c943a480b110fa3afc6408edd1df603040eb878704ea0bf43eb87cf034e48ac09582cf0d1a0b8c465479b8f36238a45bc7d70f9e22b63be836d03ea07c40f98ebf1dba3bec0fe827504e60bf446f922b034e22a634693cc914f24b42838922864b236c19288cc914b02e497e48a1817222c20cac19511b6226448881f503e60c4c0b388c50efa07f44b0893d03e20cd475f419583ea07cc189816712c206544508337116522863be896103ea07cc1898167032a228444c88a503fa020419e89370a1e07c476248a5920e0cf445648a1919e0cf4454419592c21df445288a103fa065446448a583ea07cc189816711320204483890d234a22b2450c1f103ea07cc189816701022584450819505ce3b320cac1f503e60c4c0b38081119e23644548749039a0652450c8e311d64694455489f83ea07c44bb489983ea07c40f9831506261cbc9bb488f83e64faa16ec1f503e20b7416d872703560e1a198c3310a2a057c87648898ac215a42e94887803a07c400a8e5b1d7e01ec10e8dac904307cc41048839106238419f88b091070c9c19488aa910309740118015017520fe17f82cb059a20fa43dd4a106b521b634682e290cb1d24a4f48378e1a2026057835a8f370c9447043238f3622ac19188e08f370c8419c88b08f33238c49e832f12291e4e27385428f17075c45c4787864a520a3bec8f90ee307c40f989f31f9200740f8801500fa1dc42b081f10ad208c42e947719b6e08d4469419583e609bc2f881948edf07d40f9834d12e91c660f9861704dd1bc63a285f70de1191638c82d28ae3139c256408182e602022b6c015003a01f22b3c5ad045e425229bc4bb232d11be18b83130bd64a9221fc1d121fa0372219c4e300e90e6635586b10e810e5e61780ed2016014c0288876872b2df4532850f16e90e4e3148e1a86fb168c2bf821f0b7d0dae2c5857d1cd50be639b87290d6d0a7e34c85b884ef11bc43688a711b9098e12f876e8347005c36b86db296505562ec933a828f143428b85131749050e313946282271d6432840c5839e07340e589ae810307d40f986dd063500a60a3814b1b6500963a6917a803f074c3c588a2802f227c012801f002e02040a188a100520a7c49a80c503aa4dc4418882d105e20e43c487b720961d2c08981a10336068c096812f11e62304716827721b61e4c1319333015e0daa089c8a10102007c0ea9371002e050c85e8111240a044c29b887b20ba223a089c01f20ca23f2062c025129d00a600f80170102050c450839307321d349ba833303a6240444192992886043408a85f712ca25ec34284b0804b22042738caf2a0e159c0aa401f9142)) (q (ReplayFast.packedGroup 6 0x2e4577493d8a5606e449d893d063a14c41ac835715ce2b443a780af1442267249ecaed06b22e6249dc507250506e629680b9127624f40dc894915de141c57549498a22141457b41b9837206c40c880b51276252c49e8949129e1444282872b036214b4199838716a5253e0dc81b1032202d449d894b127a2524395894f0a0e0ccc1c38b4e929f14b41a08b969293363c67a8cf307e60fa41fa8ced19e2340423984ed24e62ea48888cb0927b252c05c852b0a5a253c222894919e60fcc1f48ced127a33c2222c52b0a5e14b45798af5088a2bb24a4c93b129e0d044a4494f929624ec0d881b90322363c05c852b19ea353c4a983e907ea1e5c3778afb04ca31024a5c93b036206e40c88d8f017202bc295893f129633d44a9894f15da0d045cc49538a5614b457a83411749253e295850b16f9252e49d80af127e14ac5b3893f129214ac29685310a164bb24a4c52b0a5e14b45d08ba5088a2e6249fc531127e14142838b85083e270a49fc52d0a6224fc20f8b8a927f26fc28889c4927706c40dc81911b1e02bc399872b0a5614c438685f107ea0fbc30683f7127626cc49f49478a5a14c492c8b80927f14b42988d391a12353c276847317022e548ba89be927706e40d887330e561c341fb83ef07ea06446c7852b0a5a24ec69c8d091a9e24f62768473172524ee05787330e561c34306852b0a6226ca49cccf11976063c1578c02926f30e42768c40926b34fc2768d62925f14bc2968d8f23ee51ec5f0492d825e40da495cd6d058a31020edc1db2885249e34290a09247379c1628e10924318043048574923f181430988c2923708cc04148f191e204e426449198d361aea48bceff1eaa0ac4731491583ea21f678d82ef9cb20ac477c401d922a234c00e81f1002a01fc44f82ef10fa396248ac01d03e2005403e823092230764070490d83ea0444485ce091be20ac46ed47bda096528a11fc23f0f7a451a484c7930d15241e3af84390a85240e2c993c29203163c34548ff8b1a186202fc05f2401026604c85ed04ad23f606a802a82b306840ac48f98a0e2a82479c42126b523c626391bf0d3e0a6a477d3150ca123b60ff94b10d4d23ae270854703564742474c11505e61354097937306f1050e2e8814291cf4cf402748e38b5a07c42c786af200252943c2c5eb0ae9170e2d687848b83170c2a685c091c316bca46466382d202d489a4017802e198a46fc01729e1237600b94e491b7005c8b648d9802e53e246bc017253d233e00b91b481cb005c07248cd802e3272402c017100915de00b857687bf005c1ef4825802e2092465c01717c505c600b81709193005c91045c7802e171a462c017254d230e00b949a9183005c89148bf802e52e245ec017296502a600b80a89177005c9f948b9802e4db245bc017270522ce00b89989163005c96948ad802e4b9a454c01725c1229e00b921e818f005c06348a5802e40c2450c01720e9226e00b918a813b005c04e4899802e3efa437c01710dd225e00b8e98912b005c8244891802e3fba447c0171fad221e00b8fd8910b005c564402b802e00aa2bac0170ae919163e987cf0f821f0c3224883802e40042f588049103456472b487f843207c4a298db6869b0d3408f487d85ce0bd444b46e58dca23144b9850912f121b60e9944890bf4b64842483f8e62195a410c1b718dd205e0fa87b983e20b6a171c55d05c5157e0e7855e8f3f11cc5e6479b867a4692212c52f08491e66a1e8d9e859b023c16642938ae60a4a165c69705951e4e3ad879288ab138c22a478783b62e7a3b7c1d728451c663a78b548617023c18543e18c560f82346c003180918860018c8c8bf3000c683456f80062f3a2b6c0031aad15860018d54895f000c62b440b800632fa1e9c00319b10dfe0018c3a86f7000c6ac432b800634da192c0031a990c8e0018d228627000c6a842ff802e09c43be8fbc85fb073c70642e38aca12ba0c0c1d303010b369f6939e85271a8414942cb8aca4e4a13ac3432761090e133935684830bbc7268e59044236320cac1f302b722d473140818b0617e2011c77d03e6056c1209163032a09040ad802301021df41b681f503e202e4306824304ea45942928163059a21fc06081d905fa23a4310841f24121e7c3bb812b0f6e1f0c1718867205e0b2c46f42fd832a43a40404195859a008c040905d03290b760b187b8832b07cc0ca815b06560b74120877d06da07d40f881f310fe23bc47180c10c3e075c3a690f71dba3afc64087cf05fa0bfc3b4883f107a04ac43688de85bb09040ad877d03e6458a0adc15b059b02bc0114273819a3f9a0adc273063e056a121c0810ea6008c05c860d207a23aa0adc24304e6056c410832711c509d601180b91a4223b2139c1f503e60204851815b04e6238430693ea84e7008c0bb81f503e6020485188a082b7008c040905d02b5090e040905d0045056e011808104ea452c20d815b03ea07cc8518243110a24ac0eb827284eb056c18f815b03ea07cc04090a3110a24ac49381d7084609ce1bd942305ca15b2121c31f02b7008c0fa81f30102428c48a83270172238a011c2cd0046005405d815b225e0202120c1f503e602048518916832b09bc30b808082b7056c0408617287e056e0ad81f503e60204851877d03e2065447088ab11da057c0e7824306563afc17f827504e6) (ReplayFast.packedGroup 6 0x70c0d880f10b5a07c41b480350e561ce49cb43698a5614c449080ac869300f408f43038b5a174a149cb7d01022872134d23d07c5090e2f1870504d218620f5c041037302bc08f41a78a5614b41ca92c30a12141c53441638a5614c422080ac826712dc5b7413187aa002c226410f8e561ccc38380350a5614bc0988c1924a2128c6b58d75096e04cc0874131806a1cac39987070a5a04c4251849518361ba45bc8c0b09da0fb460141318e561ccc383852b0a5e04c460d8d7724a2043c6b684b7026704cc2838b6e826714bc2968b6c826314b4374810f181e49445bc83ed126904662ec9016821f14ac297810f17420204512410f8a562df426b8a1c815b26cc647408189ae2dca01ac52d0a56020401a872b036240fca2580ad05e631f2056c081006a2742040c081021e165c05684772575043e68880ad8102415401a80ad1a1a12340918c0a81bb32dc97c40ad810241542cb80ad2472302a056c08120aa47fc95740818e561ccc056870707de0202056c03501ba02b491d40dd8a5614b40a380dd0a0a142c54140dd8a5a14ac0a38a7f0a2229f2040c0350a5614b404080dd021e04640a385130c1a2e8a08cc52d14c5043e282850b0a1a2a0c3068a8081bb0204295852d01ba14342898b7481bb020406e80350a56043c20e8a64821f14ac296853114de141453640dd823203746c7810f091e2192087cc1b1abe1234087411988ea11cc6af810f87e2346a06ecd6d1a9e122c1f88d0c810317c401a87330e5614ac2968531015a48ec385860d063a020406e8a7514d629cc53b84ef09e2107430e81db28960d2c52683690a6229ac30e852b14ea10743a5852f14e206fc29087390c8245a442a86950f86291c8d0830081bb00d4056923b0c1a17c429692830a12073c4a38b950e9614b42978b8f01ba217441a853f09ae287a06ec52d0a622e0430e874b0c8102b601a852b0a5a02b469a8a74815b14ac29685150a1e2e4a040c0351a9230e416282b118064f8465d40718c3a10743a590e11fe238e201ac03500e202046a4893b058a30e2040c071006a24ec05683ef021e01c4395873307de1c1c1f480dd015e313461e8c4f0dd224fc040410f858a31cc1308d8080e300d449d905500e211dc2468d3b07da3432038c1b9006a0c7403883ef0e0a214461c8669127101c60dc9055006a24ec05780b5015a14c40388081129e043c09981190f2e4a6c1f492931ab60d5c4d5841f169104664a7853104c204649498b4f2536090c6354119863a0d441ab8b2513562d24365816306061f2c904410f80e2020401a8c3907d230f429a92b91889020601a893b015e06e418e81770a5614b429889c117062e4c5cc851f06a20d5c4148b39169a213c3658163233e04c461c8c4d25360fb42ea8081186501c60dc8035015a097418e86e125264a6c61c8d4704c231ac99f8938806b24ec05780b503720c742968531006a043c08c81a700e22e044df894f0186107c3708747187a4a4c91283f307ea2d2c6198c4d048600dc2c183a3120a307a0d3c035125e046401a810f079602bc0dc852d0a62313c49b8b81137e253c20f86e9187a0fd46264119806a043c49d852b0a5a2e4c2768071125e24aa087c93b08ee4acc06ec93b127a4ac2038c0350796415449b4035927614ac2968119006a14442858115144d00d649d8119015e02b40dc852b052600d40388115145901c62958357022a283a01ac52b006a0d2418e81d700e2030c0708fdb0faa0ae41bc4071863a14ac296853100e100d618e852b0a5a14c422281d7006a01c65c48b8d06a20ae41578b370093389c1bc40358a5614b429892ed01860e3c29084f1079a075c1b3803503d60ae40fb810f022a0de43eb877f034e03740248070888b14ac1a4c115130d0a4e49d8119090602bc0dc831d0a5614b42988505052627141ab82b9135a4bb499c42938a0a14b42988b5b03720c74061841f1296141449d852d022a28340dc852d06ae28a208cc0af037214ac29681190526253c5c94293927613b416282b919ce415466d4133863a0ae415787db0fae1f3c3bf87c3205e04cc90489c306a2269a099cb8506a22cd2098c31d13822e6415c82af06a20d5c59c8b4d0602075c8f08378823324ec01a81eb071e02bc05a80a3015a06e40bb852b0a5e1484296853112b227045c18b9317220ae40fb84ed079a13c45588293169a1114097813302621d9408c42938a5e14ac5c8852d17260d2459c87c7163e0a4c8498cda92b31b840d880af03720c7429685310a0e1d1c49f8b81137e030c91290411695254e2e88440929f0c742968531170226fc5cb80c3083e0d5c5a5894b8e9e489249dc94b17d1219649d8864927b252c49d848f08ee12346b6925d1a3524ee60d84750916302c92e8bfa90cb1204607444586ce030c43281d7178902b64a5893b127a142c05681b9063a1cf4399872b0a5614c405a80af0172267c5748afb088a0d5c56a919f15f2183438390551816120c2468d631a1a0fcc6bf94aa9297063c0dc494985e628b249ec0ad0a5614b405c8af4815b24ec0dc852d0a22141449e80ad12922bdc1a98b5292930d641ab8ad2927b14bc2968b9d06b22bc2056c93b0a0a06e405683590a5a2b7a056c93b09a6141428881b9063a14b457b80ad26720bcc51440ad815a24fa49dc93b0a5a2d9249dc93b127a))) (q (q (ReplayFast.packedGroup 6 0x20da204c1610d8e10223f7c7ef11012636028937e92f325e408a811712f925e64c28111131913b605880af25510a869168299026e41420f6c5c9004620141b888b30db613c418c41b9912a1c1a027c04f054213b44bc8caf013e02bc1f992050ba207b45199233007e274435492a9004623049ae89c3037250724bcc4ed03da013c919897907e6270a4f2c8250b0125e620d897884a30a3c128802a93a30ae415e8e6e938b221c26749bf82e213fa276c1ed010648148f88a3300a6414484442a1a4660a8420d80b112f2020a1c8c82509f50a860f68a33009e48cc234931f07e60fb44df87f1093627141c8826705410e4615c8ea51d3a3a7c7508e551d4639d427683910f6a497a4e2c3f3007e02c44b987f10cd202c44d5829a93870ae473149c18e4e1cdc32a49bf87e607b4027923309421fc24d5c01b27fd25ee080814092e74144029807c909b19a446647f185720af475447ef858a4b3a3d8d4271e8116967348eeb04c23d9a0f6c1ed009e0b1472c41ed87da07b41f98f0e83db4c7c919803f1e163c6c7868f151afe126c78981ed1e21151604f888483db0ff420d8a7b0a6a15145ae41b985e64f1a027c973045e4c7c919803f03da0fcc2d2897b1356013c7268ebd05763b2a027c49d094611a40278f131e163c543f78f10809f128c24e89c10372013c3d887f1137e213415d8e648373397c15d8f42809f086402782c90372395c15d8f049383399c15d8f62837303f40dc49bf9ec63d0c4268f5c935716944bd8ddb1be6269e15d8e0892f711a46bf84a7093638046f48df91c0637fc3f7c535096e21343f7881d09b5254e34d939083db07b4919897312f6254c2d2ce631e1e37f425382bb1ea907b64bd81ed1fca0fcc6fe41ed8eb60fcc2a141319e163af478c81ed0b4a04c24cfc8050a4104c678d81311e29267659d8421168925ee20d8973246625e63c985d1136525ce04191f1015e043c1f9897b0a3a0fb41fb80b112f247c4028805512e6006498f8591133238046fc8ddb1bda380c7038dfb0a6a09841fe8ae892f747c402980551fca1ad4995897a8363188c0d84999a3b6095c9eb8563174e174a4bdd051211237ca4bcc3f3010637f48f880af021d25ce7fb9455050925c654f8aa309ae277a41dc2c51c49196e3ed829a8b0317a41f142458bb2091220fc991083e2a6a2abc8250a010e3e1b881a30a5904c67868f110b02175c1c784ed0cb620ec2ab87f70eda04c24b7c2b505463bea4aec5150a0e298a1f2c16f02d600aa03fc59112de00fc4ae83e50862106406a807e92df189c9e045458a8a150c0d5921c92db0fbc21b49658ba242c218ad2fb06291f2e0ee87ca92bb202ca38495b954a2644551880b29ed256626c811505e61d3c19a939a929f1634a30494b80ba01640e24947824e24fe0c181c4927b132c09c8124927700f429749398da60d2c3854937a01e49a249ac095038924be7378f6d045636ea495c0eb01ce147c0e2478586de53ec42787db0f09017e02f8905920a053c0a48ddc920b36440a58d8280bf37846cb4035806a017a471c03511c5238601a88e0872f00d41cb4883806a220a1ccc035073109ee01a827a81b300d406c48a5806a4a3227bc03509ed226e01a91a68ff300d43fc4897806a308a448c03525b521de01a93da8cd700d43354869806a5292432c0351f9d215601a90d8909f00d4a5b4127806a049a3f0c03525e51f6e01a8fa28f9700d48f447c7806a2292081c03502051e5e01a889a8ecb00d48af4741806a40a239ec03510ed1ce601a88688e6700d4848472b806a225a34ac0352001196601a90048c8300d481645d5806a3fd2298c035112114be01a865881f700d407d452d806a1d020e2c035038914ae7c3943a89a7134c2958ab109ae2aba295c4d91569134e4f189e509a6279a290c8c30d75147e01a81830cb113c601a85e7110513be01a81f10df21bfc30290910ae900d601a8c98889b01541179106888b108c55543d58aca15742e943cd82c253d21b4cd950487134c26c8a14837f2cfc26b8a088363180432a41a78b26090a0b1c46d2445043e00791ae815b48fc35f4035806a327c88b8035815a00d40b18495021e310408781a703620f340df410f806a02b40b184a309421f840878cd51a660af45ff410f821e0da40d383d503610da6056803502c61254250892a821f00d40568163092a128c2508c0b06d2043a1eac3cd015a00d40b184a1058a0fb46a443cd815a00d40b184a10e561ccc2f887070a5a13b45bc41bf82c60fb461c41b1837e06c21b4c16307e20fac056803509461f84296853117fe301c95b8c02837f0fdc0b141b1815a00d40b184a30942360460c82bd19c5069e0b181b1034e1ba41fb8c4c8363058c1fb81a70dd20aec67141a782c60fb41f980ad006a12843f0852b0a5a14c46998d5f1a9213b41fe92ed171202bc28a927882c7309463e80ad006a058c25282bb1951058e01a8163096247dc0d38bf518360a9c5f741a7a3ee069c67382b31959069e8fb82bd054a332a0b1c6b3015b02b40b185d10e7206fc17081b10e5640fc8448c7c82c700d439c81a702c502b601a852b0e7214c41b4822f015a174422081a7a42602bc0d343698e5606c481f8c7d0387070c17a82f11411070e4ef82f3152d02b60d8873d03861cac295853101e20da432a80ac86d3) (ReplayFast.packedGroup 6 0x3b0410d8f0e87fb3cfc7a68ec31dd202247a243b586e20712036c43d00da194a197c02311ba1c22093c041024d0cb62828a7e85971c9c64d421f8072168c10f40ad815a1ae210fc21f143d02361128a0c80db10f4440825d01b617142e5949d065a02349a683b50e7e188c313939f25be4f94a2893bf1cda4fac726800f008e006c76791892866516c0f181dd05960d6c7f18fcd27523764a148ddb0b1239bc98d849100da0444520408da02610f4a4e85cb0b8a0974197809101320ed4398862325c64fac057808d09fe4e2c5c58c2906b50cbe196843d293a097431b80db076a4e7c72f8e611ca602140ad432d887a527444080db065a0cbc9a683fd07da0ed4986842887fb0cbc21e85cb0b8a1d6421b908507824efc00783fd1fc60b2c0d888bc87fb0cbc21b931f087a5274440934d065a036c21443b5887a2e9a197c32d065e0ed41fe9013087a52742e585c50eb20974440863701b6519c7a08fc71dde195479491890c4602bc04f80851e8e0fb4971842909fe176c42543fd8eb20974440843d01d632845148654876b10f4a4e85cb04ba22040478998865f0cb421e8f52865b10f4a4e888101b60cb43ac8ffb210a0064023800f277e17141e0931f269a09842e5875904ba19545db8da70c46516c75b82cb043a3f8c98d8ede865b10f4a4e85cb0b8a1d6412e888120262924197832d012202640f885db2106279442792e3113246249f580af17ea13fa196c0db04ba292419783ed214e0264196825d214e0264a18432f84c216142e2875904ba220421e863701b61954a4e939f0f62056c9f58ee30bae0ff405783b5065e3adc37085db06c929263ac825d110210f407586550e7e28a60468bce90974e2c5c5835a88533ce46dc8ec90b1608749a5408587fa10a4042926c876b0ed41fe8a288bb7078c85f40898bb60222197c84b0851022604483fd17ba0ed2196c2611d6e2e94025821d26350c86196832114920cbc52e4c2386e615d455a87db2765307e2f5852c98372a5ca0c8aa298332a5c3ec8aa2981f3c1c72c82651e31302e8568a96898300d426081c4980f3ab41168d96974b50a479c4a4f9cb63c9c6d6822b17490c86190833b149d0cb619c8345065a2caa602c7530e11220644088f4974b396c7938dad1e3e15fc018923491032e9401185d101da519439f883f0eb203ac89c80e700ee08cc44088970a890a3e72d8f2b058a37d213dc27b051d300e72d896f1e0d2ffe62f825f18412ea672c825f1db52e9612e8ba9240a2e925d4c5d128ae08ea519c0eb17511fc651987f1057638f24c7c1d1131d2fee00892aa97eb19cc9a24bef8bc23f9a5f4c7db11792f8e55a82de819f0964a5685ad019d2f862f7857490cb21941184bd78b1a2e625e7c741262d2f362e2838f0e560d825dbd2a50ab626625d4c0e701f62212432c5ad10c92e960579290974709f41184ba18e6e3fca072c0e51766040a5cfc6d70db623325cec5ab23992bde1b8852d0c822bda39dc73b037a13325c8c72f17211ade46186b697371c142c98b99914a18625cad0ab0d721a7410b4b918bde2ad25c7c09f110d2e36080865a97171b749a74b898ea619425c2cb4b109d2e060b581c502020c6a5b6d00f232d23be3ac88ee907f1c9441f4b55a712400a5a9d27105352d3e07780e903892d3655a852c96971cbc18482de96930d7414883149673016410a4a819d1a2a0470f4b378ea2213a59ac62904e21df41ba8759118614b2594c73304292be67428e8107fa3a0a478d02711e12bde36b85748d474584351857495eb28741748b1a95e707544c04af191ba4c52574c75120392b9e081908a95ab2b54246848f1f3d2b567ce84911f5d2b4e2458e1c959323841e24ab58d4a1a842ba4ab1904a2abe0b885008bd317a42964aab8e824ffa540c2af1ef129ee3ad90c884ab095414041bf837e2d0a4ebce7913ae284a381c6fd0e0614b253bcb1105d228220d7c1af038203c253ac0af089529c646186b894df023ca674a6d8d3a1ae2531c1fb005e07144478864948f1d4438448df86822a9a0c0c74f0301232627191968897112c3b2c33f14a1112e19d833914d10c5e01180cb11be18a487391890eca4baa039c1490896414c039427b8c524bc401d88c906ea008c975827b02d6223c0808567062e1c9432b4a338fe2377a1f1c08f0bda41f490a83e29453318421444278b1a178c514439f8a6a11fc21394a7073d28b63988023007603ac03b88b311760c5a514ca250c31289e39787250d7128961ba827d0b5a288241dc83b1f692886461872a898313041e14a1f8afa3392506c04b0b462eda147c03b00aa4a940478563051e094a4b6c96d296127ce80691d293cf25b498f48818e66085a41bc05727fd1eae67e86bd0b26230a147c0230056085c0b5828f08dd05ce07e802a82db10f43048601117a005a046c43d011a189c8c48653009e0fe4971931f09f2507c0b9816d223618a4226939f015e18dc0d9888113ce1eac35988370b964144614836100460a5c45646ef8dd21bbc79549e793ce3b947758ee713e63b824f3c9e71e6a3d9c7ac846d0bf5279e4f3847f0bf63d4c7a08f5b13e714d425b8af28bf717642fd49e79e5e3cb429a8af3096e3cc22fdc583202217ea3d5cf571dd2399c7af8f611e6611cc2c587ab26dd22060b993eb06c620de3988729240a)) (q (ReplayFast.packedGroup 6 0x4c524edd34313b52f7615682c11ce90df61be857f18291c8e391807e9387270c6fe4b29909e2ca25e7c72b0e06008a5e6c0ff06912f0617a8a1292170dcc34e88a48c9b1934485440194a6100451e4bbb8e3644f25dbc75114e11cee3a8870a8d471cec3514b4d86e62d325d6c5630ab6174a5d3cf191e1e18e478b4ba58a261444534495b8836256a5c6c71506c12c5e6fe848f1ea92c4639b8ad78e6219d445845958b2a0eaa4ecc9d914c92ab63ad84e727cd264e76389931e66122c7af432f8ea20cba4c9c48509023cd2479c55d0c3111164c98aad132623cc2224ab79162105a558c8a105092a3e836831694ff10c4139492d8026425a1c7c759071d09460f9825089df184c277444b89ae24b213dc44b04f506f60de8b8c919f156c46742e38ad60b8a437c77110dd0bae33882ea80ff01fc02749398eae24e2490ca5d124129d621090e088ab04e422a4a5d802a007218bc1fb062d1ece21087b28f8b0d0c3e2419782ce065a19cc33917811bde0e786f6947737cc72c82c51e3511c651d8e1508e23e62527cdf71cba0abc77e41fd802a00740fe4a3b88da121c70c4a359e7639741628df68fe31fc470b4a3182be472a486d3e3121925b616f93a1111d24369148b468f731ee45f148d98fba0e8a460ca0902222942455c75903ea191c5f448939132213a16dc2db05c207d455a487fa742230241fce8924463e6a40bc2e505e6280a404cb1714320bb45a147ef9442237466447cb91ba1aea399c1050389192e50f8aa321c62a5a2e3ca2f154e0cf454b443d8eb21ae204ac8b30129096e44384ca846b114427e41fd91322f820d7ca9715fe07f45884095812a096a00ac0b10029050e34d94ec819f0cdc547406d8b8e14b200ac0cf002a01b421e860d0f95033e21e8143214e18a43ac949d296a195c0d780ce8287192c21e8733046a07ec614806d028627c455c8acf15b22b94866904f23d51cce11a843d03f600bc0f887592276194c41f93b9002e1ccc35c866927651f2e6b48a8a8d471a8c29646b78eb2236211ac2350c971744325464d821a1fba13dc96d146a2b5a11ac27b046a192a13dc43d0ca6192c03c807700da4814a32862507de239451880af0c1a2ac413d464b80da005454546278ea61c321bcc62921ad0cbe46186b70df214b2175c309053105b604d80a700550056175837304321a740b685c50c4e1ce419780150e62191c32493af102e2374810401585d61a741b986270e7205b42e285cb166e288401186fb00290cbe34e83730e7217142e592050eb247b4a2983791442231444c832f0c5250dc9eb93a91011189e21e875904320bac0b681af0b8a481434e86552046188c31393af102e22f405780ab06ca4ecc334928f051f3f44147462784320bac0b681af0eb219548119453286e0bac34e864a835f17142e592050d3a1d641b9864d0c8e22941bc93af015e205c5e681af18450de63ac869d06e622943239453117a1f6c9a3931682db0bac34e875906e605b439c83790ca2189443f931486f318340b6c43d02d90d761b287cb06b905b60b687590cae189c03690c1240a36dc0fd80af159e28ec1bc416d8eb2195c03682eb0ca6430441f9205043247b4a29943723b605b49d48b49250921fe43f88dc85d71d6499582eb00da2b3a00ac02700da005444980af1156047c48642eb887a0864067822300da0bac52e8a4f1e261acc35685cb0b8a31e4a17873928a6288432392c694bb134490d8a4f00da2924474869b2425293e03682eb015e25b41bb89eb86ca3c1a067c75903e244ec8738629293a2adc8608f75086e033a175c2f705d627aa524cadb278a2b8251dc335146d28a6368852c93cf04bc892496d866e0cd451d495d92ba25b474a82271b9d25b6114822d1b2525767c98e7f045636fa474c9f123362b8243dc87b06c9162601785890442086c5d64379959e2ae44f88ad905e2074c866904f06f1220633488988c9722e41704589805e2eec10e8c2a88c348542318b8a864307ec1088317805e1cca13dcae5159e28dc3cd8ade811b074c474408997164f3c23040858e4a1cc4327406d80da18342c4917100da023404481af23be4c4c04241af8c96163432690a70b5a0c5a042c589011201b41fb8f1d011a19347918e5b22e2220431b80db21ce3b74042858b1b5a06bc06d85ab269a3b3c75f81e503ba08740258a1f152e2a8c4ef91e719d10226036808d0c8e192c2c6858922e2008c0448601015e10dc190408984f6439c226806d0c9a16244ae83ef011125764f3806c81133b747918ebf1e3e0224790408d80da257404691df1452429c2c4806d0c6e036c4b68a4e811b25742c488810c6e036c8738ed91452396c6d68a4f0afe00c49a6808d1d7d25762c4917114ea01b413d83f70b1200ec44086371e3a44ac4ae4a41872a3c924aece5b12ba3b6213dc0ed01d61624036825d23be09ec853408587de3c7c0428f20945316248b8931292bb087c75f4395872a2574534850916f1287e5538aa30a2a28ba0b8c17109f9283652b944a93cb2a9c19d8a968b131d64995858893331454530484b945e277c553827515451ec64ef8aa715262a8c54e812d24ed1c263ac85dba7721afa2c4c06d0c1a097499240178eb24ee400b85930d7114ae29591fa8a0b3c247868f151df23c443cf8e58886f230c1c744299cc6) (ReplayFast.packedGroup 6 0x174c2d686f71106090418e81330712484421d842d25522fec01489e913ba25fc8cf89e08def04cc1c48c0f0dee032434e90888def23e42c785d30b5a23e45d686f702661d6c9f5808f04ae0a140d6854691f3220c21c8132910704cc1c492e90386220c60744f78a56302c6074029a0e213dc01448e5a0e2277a46fc43b2555220e64b83648dbf17ac36f44c5898a2b9a170d4b105c10b3e5448a85059e2a1a15bc2b713b5107e20f8aa290af511460d469783e61a8a0fec72f0d2e07f237bcba10b1e4f02378cfd1196232dc79546a3910608322d9c52d0fc218d2014cf13005238021e0ce631b62089c78742e18d4e0f0497285b305c11966319865885433c4c60382290541196606b82868c7f16b48be45b5812216022d4c9df1546136454e4589803205d44a544f7829e052c6c244c9a766420a263c5e70bd61a52173c1d328450a861138dd68487168c966421da20e006c812420d8d5e1aa43958869120107de66d8658837b400c74b84c7099216d49ac41338b5219dc0fb813315162b840de906f1e2623a4524869b0d0a1afc572875d159e4c4489f895d19c62b7a0dec5a902662a2c2c48ae111ca07dc2c781bd002a171496a8dc31b8a292433f868511322b9434a8507104a2b7a0dec5a90d52163c0998a8b0b1227c457081f727820f542e985ad0b563a9c4748a4905ce47bc342805f15be2b942838dc5043a3b42099c1f7026606f47898cfd0d3614ac4b841bd83ee3c4c099906f03ee16a433b81bd12e2277c5518aa50d36136435f94ed153a1d745538a970bee44fc37b8aa125de28ba0dec52b026707dc2d486af0d523c4c09980150b8a00748db897113be2a8c26c8a9d100a1154320922d152a403c8e28a9282673c4c35486af0b1e4f041ea85d30b5a16ac0de85890c7e1f8410681331432286c2fb8a1d0d0a1b445099379048504ce2d58e81120a0b9c63182a102663a1a173c5ab0d521abc2c78b9d129a04e424f909b0d1613dc6de81228543136426b8b7116c617dc3428080841b08341308265043a3ae41858ecc841b17c465f830b1b4506f62c785d30b5616b49e08f130d5e1a8c4b889df15462a945ce86a7129a13640de8a9d0d0a127c55385f7150107de10682a103ee0bd44f842a190ae070a0fbc5a9041a31ec00e858f03861d742c482e705ea07dc50182a10b8a23e441288c50de10a862c7858927820f542e9863f14361a542d685f712ee287436982a090af536c66d46f19cd240fc0ef89d28c7f16242c786af0d524f042e9852d0b5a32046cc420d8b5219dc1068c930de200740e189911516277c55181d905d22a4ca6d858f0c7e171447c88c5154e237c42b48f98b1e1a5444094fa90af1b0c41288f920ed18fe2c785bb0cee4f041ea85d3154a1a542d684230d8625dc31f82a10da62a9a378c20d192616a400a81c313be1d741c182e91526536c34e858f27820f542e9852d0b5a287a31fc3410bee1bc442b863e943f25dc18482a0841b16a463d801d038625c44ef8aa30eba1a6c26c82e90d7e2a74549858f0cfe1154636900f0d4e0834450922d15ee174a351c5930d5e4f045d685d30c3215a42d586f90d0a1a8c26949218c3e506a2d4ccd91e261af46648ba1123a32ec2d48cd9123a524c50f892125aa372c6e293631b9124868db891d292625c4553869b0d761d644908aa499c74bbc1b24a1f923a524c65d8a1f11d21a6c35d875d2649287e66c91b71516005448e949312e2277c5518aa7154a13642fb8a9d1f5a141c50f92ef154124862fb8f188cb3277c1748a928b5316a42e286590d2e248266ccc7b19b232ea66dc2f505ce280a66cd32918dd33561538e568b532eb42c686190ba616a43814ccb81964e1265dccbb196132fe6c88dbf04ca372265dc96103850ade7dc8e93056e3aba65bc2bb1cb5276e7448f8f05823ea2178c2f113b532c67e88f06995b22c420841afa7c606ba196c1470a220cb2654cca9168e0d0c52848f38ad623ca654c33727bd31de5a38b430a0e2d025e2d44102222762473c4b711cd20ee41d8e9092271074489415d82ba2e9e1b9892b86de422463c415da62e014c041803b1256020c076815d262e015c03f83f700a6005401d912b240a4144111839fa1122e9c552415d810603ac0ae80ed178d0576041920502ba0e7c1ffc6b318dd0e7e98b8083007644ac02980af20a24224654415d810603b400a93170c4203ac3a0815d00a6015c06d803b225601d482890891e1231dc7858df31e1e3c4c01b80af037e275478a8535073e2dec50c83ff28462c545e24ca99be6088c9a94ca18046063c2154c9f8c723d9a64ec6391c0d06360c6818703892e4639b8b90858737f41618f54944718e45114c9ba44637da64cd2231cb1323e3c1873382021cca646c75b206932062c988a50df2186263ecdf708e637fa63dd205038531ce9f88669076b041408083b5053131be4e88a3a856737cc78d82b31df11e063c0949698830afc63549ef9882376a178c2f505e227ba635c2af1df5318672d92231e39315e3a886b8989f1c14a5f4c4d8cd21a2a622c2b918830a9472b4c3d942604445304c3b85e6510261cc4871be530ce72c8df3055e3be2514c757145130ae3458c29a6c221a22f4c5e50bd1309695e8a12982b19a44284bf58b024b8c4274be98222380a4e8c9d117c7269c6ed4be1900a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a5c388897e962f2c5c7a74a77882a4d3453b493d81a222c47f34295852a0d7a34fc69f12792e766fa8c6b1cb506160c581850e812e36068841694fb29f47344b2586e20a5a008c011216a096a573c02b01a2535256ac5af24c12b4e068857708252b263aa9458952721bc9344a8d89522a34233486fa19e21ba069d48701a6035c1e1486f90de52c42ac935e917b062445e4a35903e28d2547c36928412a369fe84b295133c8c7aa82c11cc509fe17f827e950f3cc479d84751e6912d6a35847728e902ce02685a1096a0eda050c0a1016600aa542c2ab1882395a541d197200649a2540cb250652295253ed2231e6929de209841101aa50d2525ce6f103e3cea437d0cf296221bc9ec827e84873cbc7a88db104863b0250fcf271b5a3c741218ebe93d307ec01749e588d63cc24f0ce631ea208ac6d849dd9cd2207c79a49db9cd23d941158db493a7274c9fd8a6893a70d0c1948b3293830dbc1b8890c930f2d145bf833d14cd25fe9a6820f21ae016420c495d93222a942118aa291fb257429640d181a223f24b1c059082d1b7e18f8a4a85870b0c93e86df1cf5257618b8634926b2d5c59e8b69232226d2495c8950e1519be368866e921f26f45bf842116c1220e5478212909713941e1483b94262a7403589b48ec305a427e450b9506142c53e475f87ce1d8236fcbdd1efd0ed61da829a8c97218c74b86588c13108c5b344cf91c215d2161c2c31075044e36f81128983171c325443783b2418a153ca97154e2a8c4c88a8b12c62a6a12ac255057a0a9c70542559c560a947c141af8a264a2a049c093126905960099326820321dc8d140a981fa2242044c1010c12005400e808901521d7c3008a7108721e4c3068165182a25da0b2c0a901120e240b28239211105960808611015210e40448239015204048bf83ef0c1a34840448db70c6e2a5c2e38a2f154e1e6c4418b8d154104ce060920e8203022485280a8811308c4054808902660e243238015003a180446b8100826702a404485c507121634323875f002a0074690860d0c22180421b825506c2308c0d740898ba2022426081c282031744844837312ee414409b8132811302a421c80a90982174408086b3099e1d7c32a92c71a42097427285cb09ce048c425826702ca371c231808906bd059631b8164909702a43af86550ba2040435992c71a42130448744cf8ebe195400a8dab1a424b1c1b2897e89830e24054421f89d22b2426740a98152087c4bb87590d3a1ae4334905103761afc0d581b30d4e0dcc00a801d1096242c2c98017113215d414f842f0981212e3ac869d0d7219a435f8015003a232c34384e8843f02a411c81f70c6e3c5c7848ebd043e396240bc81714ed1e9e37d83988dbf005400e841f8c46189457840cf93ca033c544430f9fce32b406a83c685df2d1c50e82ed163507f618786de83bf1a640fe40a981520dcc4bb869d20a204dc09986490c8e1d649fc85d10386107a099c759002a00741c788908153174449585d1015242244c385cb0b8a04cc00a801d1e261ab40ef8647179e0e3c3d341df8266174405490890eb2107c20d895c815317440fb8759207e077c05486470b9617142e881331e261ab45e7884a8153261c05485d102021d6478d841f0c92175417582ee883f00547fd8f0f285e107a4c3c5d10266461484489870c8e46142e585c5002a00747898f070d5a2f3c1c79480930f174408086ad230a422405485cb0b8a1d6400a801d1e0e261c324838f0e5652024c3cf191e363c1c3758dab002a3c3ca338ffb180a52bc20f497f981e4b52054c5c50ba21d6400a801d0d660404178864710d202a24becf2b1e521ba479242219d7e08846d64063827a018a0d7cf07035e3af2031c0d500c52576a178c18921f32a4783490795aa38545698e20920b493c60f92c8909750bc42548f98fd2243a472cfaf1c3a0b1474548df8da60d6a45ec11b030600d401548839f2636fc7c48ecd0066530a440ca8928322a3238ec1cb130d1a8e0ec81cf12f91a2601980391b2104ce118868909a21844099468989a208c40804681877a00aa080c101243233f2335c6810d1215d22fdc977211116a664c8f0888bf2a845178a970f362a9a080c90702011096335845e82cb3c6478485fb1db5040600a801d05e21adc0b284250eb2040448e8ba10e39040621285cb002a007408088990cd225dc0fb41018d5216a464985cb002a007435b87590d4608341c78fc9133e22044bb905102024092440c1f708491c7642781f68b53109412089710d4e07da212c015003a1adc178842502cb1c7432481650b511c762e58015003a1adc3ac949d1382195484193b311021aea2d4c759002a007448e86bb109e235c38e821082cb19240fd802f0b96005400e86b70eb21aa44718869041a0e3c395863f117a087486881ad03764c045f9922d02ca5002212cf130eb209044b8869b0d761a9c2e58015003a16a43248425071e0a6454991c5152916a600a801d0d6e1d6432a85a90c46267a38ec2490c7d0da61b48c248def164491c4589a8da1c721cfc01b0b110bc609983890dee10ec1cf92d505e236aa1cfc39f09ee04ca37bd4cd026513de1fa94cc873f04cc37b8c8d071242243ad94e70ca214ac27b8f0111ca0e7c04788de8def04cc441891d0dee0e243ad92110e0e0d92441c8f90b1e) (ReplayFast.packedGroup 6 0x46743aa8d53031e0fd48b2930b120a13949f58755031e452c1fa870d0d9e354c38784a50e5a4c2c8b2818308760074216854111ba1acc6128cdf01f203641e185b9040a1b6c54546e595b22b3c4cd919f15c51b6e10c815d0a5519d69848440898b13140e245b3807a33122d2c03d0ae7057495f82328a8b08ec17844f9a04e48548e444f1933a26a2265c15d1b650ff60ae82f086c3048c700430d96f64a2c5a24295893249020f6c5e90b650706179886c80ef0bd48f9402782ba01e403b9205004e013c91980af086203341f680b1013e2f3c13984e308aa2e8401592a9004505d63a8891f0c0a1f2a07dc2f31455009e076802681cb396410c895e812b0054a0e80151875009e04a815d0b9e48146578015015e03940138bb301f615cc01187711f0a1a5437d84ed0d1503ee0ae822f195e02bc07286a9004e2ecc35786b3012a4c7c2e792050b9203ec10681750cfa237445485e9098e070413793eb14920ff20bacbb301ce057403b8079002a1a2c6149337005605d44a380b1225905d614a836481f7057465780af01ca1aa40138bb30d5e03ac07392050b9201dc402868509e2229407d92a906be027436d8b8081f70574072868508d2481410c81ed04de4fac5618c60804f03ac073815d00ee01e49d2812312762f3401386850e6a05d44e089bf072a33e2072c0af012a32bc0ae9205002a039407d9441283a02c404f82f306b624541b88a3318dd03ee07280eb01ce1fc4043893b184235741588cbc81cb027c01180eb01ce05749028015110a0394a20941d13b20bcc19a828f199a28ca072c0e501f61ccc429418d8d362712072cc211aba0aec66b409582ba173c902807700f2033407580950d661aa40c68021004e039412d840f082e1cfc07d80af004e033455b86690cfa02c413d8365173906360ae8545015e0254657818c838300540588b9b07f106360119205016213b444e41759766063c918409582ba01dc04a81750e7e07045d98cc9101615dc65084e3081d05d605880af031a32bc0ae9205012a01e403b85c901d619d40158783019a05d45e784e3113905d605880af004619d406683d907de0d8440585d526920714186817486c3008c0f9873106b64b1c18a418d82ba48142e480950f0601e403b80eb0cea00ac0118573019a32bc10c8ba1123a202c139840f0fa21aec3a88361291e217c0c684f907de119423486e503e6169453e436183e6132c0d9831b015e008c05883608f0703ac0fa8783110a19d6a6b93691741025607580cd191e0574066807701d6008407280790b9e009c45d880b081e53a444384550fa209cc05786b502ba01e403b85cf019a03ac010802701ca22ec11791b90b92025439a867518f502560ae807701d600840728027240a0714519872b235a17a4459809506be0fbc0588feb27d628e245dc73711762b5a63dc3db11992f767848e591e2a3c6c2459222978b192434a4bb181060bc258ac015132123ae22888eb0a8e1cbc9be4963a4d2258c10b4aeb95c6266c2118ae090432d5c21089b48f1706d463d45eb96d22cf45ab878b136914365508a9d0a1a28ba297c06f210e2ec212bc041015e095a21ad27b16b1095e07480ef0a5d07962f5825681e30794066843501e11b5e00a8bc4876b2f741da81670dae208418c4a59811e460a52bc0b106c9280e2d7871492f7295c52c45af8b5e50aa3cdcb4514ce2ddc3cd8b7e8fb723c44bd429584ce0a52377c6ed0dde3dba375cf670dd63da20fec7db03fa14b209acb15142a04d45014ad1a65e16fa238c47119111b7e64c83350dbd01fe03f80ac94df3e94807486590ca08ea42bd41710ad20869528a6f0ad60ed2188c8210622241251ccaef15a22bac3cd8a3896a307c4030802a81bb3ec47d98dcd1daa03747c548df8e0e237c38742fd8a260bf252ccb5114b10416334810499334fd4528472d8e5a46323b2c765275a28da3b2c3330ec9324e78085a8990314248c34927a3fa3c62083c9272425025e083809684d31cbc3928c80812f025c27c8268941f283c551457b8afe15ec2bc8eb495e70d941ad86d3292501fe2c8946100fd283e5508509145d1e1e3c38af2935f1e1c50781d1135d31ee0dd810b01a11c760e4871c98db092c1374a0f8f0e2bcc5074c6b8e8e14fa631c8f310a10dae1b58e5d0afe3cda478d1bf11e12c961548df095e70764579465b964a196a267c8a5099d1fe624584731eb90a068688b3905011a9635287f8939b4b5c4e64b878a46149c2948b869883237446187f8984b01040924c1f862e085a155cef91e0e0aac6f94c1b9eb211e47b44b2b918610f2225c74b0895140639885008a1706dc28544f18ac613c2558d1e5051d29763b88ab08cc729743314a6396562b0a514c36f14511ade2b486b6919f1dc4467417383ea05ca4a8c01d002a25423d8c1f70f61039601380e4944b07c451247858eba1e1242fc85f248d005e00b86528813143c204484d83ea2132516c1f114c5251e0738a2c8a3f01044a3450b8352147a278c1f309e10cb66a5832d0a1530569ce93a296570ccc19383411655046e08e811b0055302e0b293a4980f178447f46a383aa1a8a082c29b0532041483f42ad855a395a350c5650d424eca17fc2ff11420a0a12ac2551f293016097929697bb1ccc14b41c183821cfc7f34bcf9fce104c31783c692ff)) (q (ReplayFast.packedGroup 6 0x87610e90828857009c4b9401188560042375c03b15a51a5e02088bc884f07cc213466383e61e1217fc77105fd16de18e8a848b1316ac2c444358b1e1a5a1d6c951226644c41ec92d10cc62dfc398876108b22dec21a874706ea110c228843313762dc420c81d9075a368450d4435883602bc4d9913107b21cc422c8d25086702d4068437587b229fa13cc8dd292504ae41687b710720db43ce8279025645aa1aec685292509ae17091be83c70b944d241cd83aa136449241758392072c0e6898082731f840ba41038272040c53d4139820604e421983748273477c081826b05e209ac21a85e31996078c44581ab02720d720f1c1e3111510d621a85b704d6040c09c82f08b6f09ac8a18433086a1b4c39d443584d60fd405791df25d60fbc823871504f629021bac0270d79040e65783f50b6e184c8ef85b70866185c0f980af06ea032c975808f07ee040c09c904709a20fbc20a86eb086a0f546db88568dd707cc2f188c325d61b4c8ef8375086609f4381873a8273178c11d82310b1a2892081c15d01d622cc4428a33038a04e40818b208b6f10cc2db8e691ed20aec78a45b7a5d602bc1ca83ef0e29160673182bb1e1d142e73e857504120a6a219c59304d610cc94344c18386130221ac0cb14b910ce0f985930ea2178c37c8c4123bd0b9e3a88c41176d055e2ee863482a302b40a880152882009c032869b02ba481468e821900f2507404a8b8f086613342688f171e120b9c785857d0fa6492c3c4884702ae1f94a644433804e10d2056c01502a21a6c01380ad0eba507421992370d7a13443a1944100ca02bc94a89d8886700fc0a8802702ba34745c78433086b52c42dc41518a160054a209205283a05443c487d305cd05469028015288250740e98435025e01940a880af0dad0b9e173903316f5142e00a944105e64814a0e44bf9432502c4c144b99686108c5a243bf8c5e10441df827327fd126648d8238878b46e42db8862876b41bca7385ee872f1754178437384320572161c4b716c504ee1518f048203139403a40618b2601842db83c7097e0f1493581f10d6222942ba86650cd24584319893681bb06ec16f8b3881ab01044098101094a00740178041031e06248b380a3117a4bfc06a870f273a18345c689b310561b3436982c281ab00bc0c48183003a028c08d894b031e459c3cb84a301124bfc017801d0146010445e818f0202129406e83ef02760354209413b93662a2206ec10109460fe497f802f0312060c00e80a30236252c02088bd031e459c3cb84a5093203744318b8d01aa0264398873d097204ec55840dd9366037490a90390585037697185810baa41eca3c80dc82630104375410187d200bc1cb84a509461264234801d00820dcc35a86ad07ea142c99680d50202006490b92ab117a1cf40c1818920f61c4409d805d076a21942fd81308203007402086ef01f2040401546ef805e010439e86eb80420406051811e81ab007401781ad0376022c06a81008a1700bc1fa801d0ba2171432485cb01122bdc0dc8391120a142c0d681bb01160164080c11b0201142e01782831106006402e873c86e70fd49948c0b0312459c0c1802f072e1294251801d0082166438786eb262a289c83d86ef0a1617bc06883728ddf0074047802b129636dc11b80cf143d1bae605802f003a010405188bc8a17007498a8a27083217bc1b9cb2b26590dc62e886b50b9224ac4af436f92fa1bbc37543598eb22e5217dc2fb13ca3cca17dc47308fe3d5a122c58304890b260da850a848718b41ac41b79266090a093d16526161caa017c02f194a34c4610402f974e26fc92783731d1e00bc1b8812718f2317c63a8c7f05f60b245ff8aba824f493c0db836f031e21ea090c041024226ac0138126937f4954641821904ba207c610412781d6039c09389e90b711ebe11287af17b523c69ff80550b711cfe39f87290e6e191c5eb446391e2118a4cec99d091a121c7af499d9c0211fc701495f8d6a1ab45eb4947a7a212ca197d4e7065d0d3607e834d238121c60888870883b13647dd855e83b7187420e81da92771d747224915a0de539c59448cb8ba20054041861105e122ee36d85ad048122762cb84a129c121b602284a32221214e22a8ae6904f00f47f047f9845e05723e5c69d18ad1e0e01380828e83043c028800f0a1606243a046e5a01a4aaa327c4a525e917f62fe876e86b31b3c89343578db64162188c8a127d10aae3a9864e81c3038448889ae84b319f44664253810602220c8c67d1195029e69080a6830f1b4c65540a78f06452c1f987cb04b2452c6a985410eaa029c0c89165261602e482e831102ce4b749f589f1271e0aaa053c3572296354c2a0818710a621b412980a7003a02d405181c3102e223c41340a7969e029c04d81c30ff2205a129d14b087622746a987cb06b20d441ab831d003a1b9405186ab0d06094c780489d9aa609643e5835906a2214c44e87550e59227644e8bad0d66139c96489071e022b6a44ec4e70d66173c2e486ad258e241c4a1872a90db15040768aaa90ab00ec076885490bf1c1c39686cf0d9a2332429c2591765209e1b9869d2646081c06c47f9a77a223a3e5c3f522951e0e216914a8e6b209c1d14733950e1fe460d45b98466057212cc0b90b71094e12c82530ac6179c1ba872a8e5b289c38345b9a296) (ReplayFast.packedGroup 6 0x2ebca6091c7184e208c02b8c1d0ece24cc61a494b8c42197465380390e6a305c5ec8741185d0f0e1e1862101da2ed21e1cc85194e0f0c4a58973091611e43f98d6500820a524b9c0330c42329c49b873512bf0fa46a047358b0e1cd24a5c0330c42329ca6e893712960fa469e494b994e149c291881b220525163068941a032401a04bcca70b0e0e8c3f188290c4224dca608d651a8234a404b8d6e927f0fa45e547358e6a5302495c033006e2eaa26ec5290a4e148c26e8819103a1d9c3f1892a892312442938523220605248e74937a4ea534a49ac5290a462e1c2288b82926714a42939366878719746514097897610141e18b87012e150401a492f8a52149c3fa87e90fd61f74495d2b50765249697b8923a032499244dc89b175e08b4624489b8452089c5ea47f389161244608465d87ea1882306c5290a4e53122f5c7f329a510266e0881f1b21072e0e584088b0b2334837457b840208c2176c2ed05ca2812286caf111350bb61768b1287d701043f042eb865228c20c9c5f71da504d62c2901f03f10126024875507e622742a1411984620bc2024c04908d21434a704085969a196a03fcd8b04650126024807f014e0fc41f5860d0c2e17c41c487650eaa15240d685430a1a0e24897892509ca3f8c2f5800f179d01fe3aa804907e2150c268860d014e0e243c984e5167a29845098b69026a4e62024c0850eaa1c1c387804905d61434897801d03724284367801d0eaa29c406488c50b92139c03f8192810b029c09184a321420322024d12f009216ec1c48085087210b408c82190386249449a41198232249454e411980921d54286912f003a17240dc40858eaa1434897801d037216b485093f70a9101263aa8707010a0e2438780a70da60d6c12e850d225e00740dc859b0d860c74963901d0dc224940ba81231fc62cf45308941165a284c5b4894500260bcc08887391c12012487c8d9b124619742bd81188603057c180492589ce53ba391d02f0602057c539408588720212024cb3d16ca012459641939076064a286c3890c26165c38787550e0e1b4c053859126420c74963901d074e157489783f307da152409181ad1fce14344d5829d0c9914362c8823b0b2e164428687230fcb2aa45598a99233e2652391c5910db514360918b170fca1434391848f125d1f964ed8e031ece288c7b2402f805e1f9209cc02f02711e160178784865f00bc197491b805e257a093c02f024d0dc60178370830b00bc0c244c5805e1312049c02f012521560178854922b00bc48a41ed805e07b247ec02f178907f601781fc90cb00bc43244cf805e133a34bc02f0d2d238e01788fc815300bc05447a7805e1e9a212c02f0849087e017821e841b00bc106439f805e0e7a21ac02f0869131e01784c691c300bc5cc4269805e09a22f4c02f0bd1233e0178c28915700bc4554703805e1c0a452c02f169d226e0178a20912300bc4a54035805e00d243bc02f11c10e66017839881b300bc06c4869805e22923f0c02f11351ce601788908e5700bc43b4695805e21a22eac02f0fc1152e01787388a6300bc395452d805e1a5220ac02f0ba90d5e0178530865b00bc29641c5805e0712166c42328310a9e0b08c8084074744228909e832f01ac50441678db602bc1fa83ef02ce0d5c7838f0f1752477c20a80cf014e11120b3c2f109a218340448d2114ee0a9a016c23b005e065c0f986b3098e1abc2e888cd10d2199c3348ba3254a49bca2782cd04ce00b40d481b302ce4104a65832d085a080a196c54b040732a40a383691f6d065e0cb86b305e1065e133896104061abc0cb832c8d433e247c78e7f02c63e32196c1231202199433486a10642422412085c71c25065e017858f04ce080c263926f032e240213ec02f04fa238a101c1f3005e163c88082030419051e19691f9028e2e5c28a8b92894312848a0477195b62b747208ade89df00bc277425184a2454a307c3d90e210e5e01783968b9b1e1c0ae406d8402233c3b886290c1e01b42e68ab491d71afc2e7899e8c8b0a2c32248c789c629ba331c6292082198c46348bd89c61a6c8e8460f8c1e4864036c02f0c1e1d4c0368650914700bc61547af87b2106231ac02f0b1a1abc35485c9114a23745cc427fa4d2400c1e4424ba32e11545a842038c52174a0b7cb5708422da20b5c5a30f5d055e2d3890d04f60c740ab8eed1145055e05b873104960c640b7816b0b4e008c015820302ae18d2101c20304fd228e486831d0c6a09ea125c2470496513a31ac5a704de31b4123863491173d442d08f3c9107162c736487b81822442431ca1310af045c4e348399d36228a0bac175272a2732017c02f1765012e02580330afa168c5684253802a094a409c667249113262d684c886f307c444c86290d420de23f2c7e10d7d1e162c9878511320e623e3c4bb23011eae013807c8f3b034420941978cd2065a297c04d0a5d1e5e78386f11cb625bc15c927f1be91c8e10c879d1b0a1c8c3cb479d9bb6089c6f947979c0a376c10c822b02ba36123c3c02f14651e1646587aa8a3f00bc28f4761808a330212bc02f04ad1d060178740862307cc1884743805e1f1a0f2c1e51ba5073628881cc8e7b1384475473b935e14cc3c3471d839e1c72081c015020502ee02080bb0ddf0624017893e843f2fc410f430f91620c3a106c58f0419))) (q (q (ReplayFast.packedGroup 6 0x1d0c61a8d2928de063c634847f19de097c576400981fe010485a8ca1030606240b680c7027a0712003c0050d1a001c00489030a4a149c2918b6f0a062dd2004c0ed0a52149429380f101ee2d62003c0071756002400285290a4a03cc07bcb5b08a2240c5ab40f380022ff4346840518020fd460b807b8bd62182004c68d0a52149c291865c800f000441b8bfc800b00040028bfd001220dc0028c0908da149c291800680130014604846d0d1a149c29180ed000f24ac00440058a4e148c003800510362f22023c5270a46473c5e4400786fe149c2918c3f08da001c5d780330013136c29285271032207440687e30aa2111a003c00101da53ac61a40038afa00cc1d187df0ed61f8c41487e70f5a1f7440680030e4214940cc81a50e2e149c291822b203632442248447001203cc2a98ce90d824e942de8177202a146c1328cfa800b11b41dc4001800200141eb848f0ece1f7403d8007062615b42b7886b08fe1582003c001000a001c2474005800200142948527007603dc1e78d670ada304c07680ff003a0f441d98047201600aa1e8c001079e001c2b643cf81ee001404b83cf064a491434643cf800e49921dcc47f1ac9001e03d83d709420fa400343b1845241e207bc07b00020f5c07b8d7108ea12346b743a187ea35ca07bc07b0002121c23a8c4900f6121c23a80010b1613740a58ce080f7000407b85f91a2a102c932400181ee01ec00083c30fea1fac1dc400180f60fa425083d70002001e3b387dd0742001c69e43a18fda1fdc294852517ce153c1e740079a8a35042c1847f0739000603d83e90a521494293860d12660ecc1d88007000215341d087dd0fd20f445e587f918a901ee25083d701ee14a429385f906260dec2c1844f0076009c2b0847f073a1f743b38933076612bc023822f00f512861eb80f70a52149429383f507de17e41898561065611fc250854f0a9a0f3c7f683b0894314a4292852717ce24bc1d9800707a111de37c852c858b22a42c782c50ae9113e07b85f90ade160c98e860c88171fb43fb83c387ea0fa41e18d1687af113c1eb80f7012e0fd41f48d171a0a534c3fa87eb24ca102a227c3d708ee15f4227926488ef11dc3b387dd253a2364624447787ae14a429285270c1a0ecc1d880070002011c2a683a10fba1fa41e89009127e0f5a227c76717ce1f7494e83e9186d0f5e22787670fba0f5a227c09724ca161a1ebc0f70bf24a741bf40f7800a002e04b859729c20fcc24d8324800b002c00280f707e60c4a07bc00501eb010c2508096800b002c00280971a1e03d45fc84a501ed03d61eb800b000a343c2fc852901ea203c3f588d9089e34540768be51785113e46c85291a2a2f944788bc287af001423480f7006e11dc68940f78016001468785f907ae03dc40787eb1266314c22789371785113e04b8527249a102e3598d1487af043465a80fd0749002e002800b08d615841f98d128017002c40887f7101e1fac002852907720fdc1f9837b0ac20fb4933832a8773499428c8d148017001404b85290a4a149c07a8449088e002c00485550aa60ee43f687f707ae00dc92a88230bf10e96612803797f20fcc34640058a521494293803708da0e942248447000a24921d2c5290a4e203c3b687eb0fc60ec41d9854d256900de01b84731ade00dc239847b08d2102c07b880f0fd60e92205c40b0c1a1d9c3ee92f91245102e5e98c110076113c888840a889f03b44d5864e806f00dc3ee8767101a1834499926501ea24a201bc5250a4e00dc22745518aa20e8a327c64f012d00de40787eb0c1a24cc01b9265125324a41d2d2651266025c1d286b3182615b462d893781da309a1d2c8d9091d00de40787eb1266183404b8475125200dc3598bd4806f11d404b8587006e11d440787eb074a312415c8ce0874b24cc3fc83f5074a3172494cbd118b21fe46b849258012154449483b2924723646bc4903890e11fc60848d98d66025a425c5930dfe181443b85749093057445d47f38f6a03da39ec75b1096431409147278e7a1c9c3f94827893e199c48147f38e4a080a39ac2690ddb4e8c1cc466188ee03d232ecb6f085a2d622efca65022e2d9a2c3c6b30ad91466499860d18a61fe45e14491a4aa025a247d2650c1a2f52227c4470892154400283a281ef198407b844e88f315f41d14475924642ca162c5df0a59025e04b83f30c41025e653809708d20b14689848f17f230c4160933119d50f0ea698d04858b025c2348ca709161fcc62382c1266233ea04bc47908ea00cc1e180970c4219741f482c51af624dc6a042c5994e161c1d187e310521f743f4865d0a4a148c39a85191a8a1bb47f48cff258231c204bc47908ea00cc32e8ca7104e21242488945101a538c04b82c51895212623c84750066329c2c388d8904f19746538c110e6a305a23cc6210cba329c68b88271a2511d6310865d194e11e468b8d1308ea209e424882387d2341223ac4791786344c1e18ca70902123c23a8d0f17f2209c68544798786329c411848b08f21fcca6e8bd31aca209e8e388270ddf014c02886ee9047188432e88231af6311c01c893712bd208e32e8ca7104600dc39a8bd90cba329c01b8735078624946be87f918ba00ec4a58d2f128224ca4a5c3c322a9249601d8ca7006e1cd432e892522aa34ba411c3c3129619746538c4b17be) (ReplayFast.packedGroup 6 0x10b40fc868503c107e62c785d50ba5078614e892d1c6614ac01b87e4834b01b403d8669053a04a41f4816504ce19a414c87010df6069438086fb0cd207d443782430d4a1c442ba90c308810696334829d053204dc00d905102cf0c5c109406d80f619a414e812902ca0d5414c813700360c1c38081a508723ff40368166834b19a414e81a5135608ea0d2c07b0cd20a7409483e907e605941338299026e006c01080131c6649fc18387010df607d42c785d5172215d409082431162036443f819f845e11042a084ab006e00a4509412980f619a414e816506aa099c14c813700360c1c0fa81290b2e0fb40248b91024222c407a816783d20362094c669053a0084094829903ea059c1fc4187903e39b20b3c7010df6213c45f8bf48227005400e889881eb09c43be88a080f702e407a815d05e2059c07a80b900f602bc00e905d014e061c1a8819f0226069422088bf0f4d0696089815d0a560c74268801d0d0619f43d388bf114211149e5815b1101067e359807a830f059c3a8818720ba01ec0b38751207a1a1405c80a70f2e2b1c73482b51e2906662cb94e082cf03d405c815d05e201ec382905d0d660fdc0e1816681eb01ec07a80b9015e007433e80050c6a13bc119412b846608ec02a8c1e800300040954191800245a20b8c001245505b600087688263000441e41218e021bec19640f580f602bc07a801d0d9e09643418895046608ec10593fe81eb01ec07a80af0a5a502207bc18f27d503d603d868501ee03d42d3807b0b1e1cc43948737015e007405380a3024204c41fc85e925c6067c2ba41318b1e5382090c8fd088103de057801d117e01ea07ac0af281103ce5ce85b7164a376a078c17312d9031e1f7841081371d4442f409780a6471a045c6d107b901ee637818f0de1016e36980a8808f224410a4037896a31f4a3540359f5e3a2c1588f76802f3e847d686391f55002e0058b7d14ca145c5b3400b974a26645b54007800a1d643418015003a0642002c015003a001400580070cfa17fc37c878480171acc465400787ea1c241fa8015003a001c00b4009892e4602003c611000a164c3ac86ab10d20fdc33286950cd22cd49cf800706f2094a003c7590d2a19a4332823b046601549ea94fb16920c545318c02800b0fd4002931528c500163ac8015003a17442e288cb0c8e0fdc356838f10d24bac455825301ba0a0c26440038b1e1a542ba4001800a325446c800100060c8c00383f31a05001e00080031a5200040018cd3186a001c15c8bfc800f001400080031a4e025c003849719a603fc0008003186a0ad49508cee800f00040018d2b0016026c61a400380160014003831306fe15b41e980f50bf200d401b8325001211cc001868c806f001418980971026011a01ac561000f002c0028007006e016c6b880351885016e01b80070016019404b852900b601ec6bc8ce11ace226c15c8473182612940458d43080a4b2c11b8aa88117338415c8c1300821e7c8888cc680f7016c01b800700160194294822b0116026c6a0807b07ea35ea04dc22b0a4a149c648847310d61f743ef880d0ed6111c2a990788117101496582371535016e01b80070016025c29485250a4e312461f8c47001211cc5ef8041094a2d5c4a18b6316ca0ef42028170806f002c03280050a4e00dc6218c49185a12ec29b822d00b500de002800b00ca00dc15085370f3100de0058065000a149c01b8cdd097614dc02dc237153d00de0028097006e016c15c82a3056a30346618cf70082127c956405b892e1f1a01bc0ff02120ae41518bec800f001c07a8c3119a20ae45fc803701fa0a8c65a4037812e001c07a8bf9094a0e9201acd61006a11cc6b74035800a358400480031819002e000800b177a0f4c3d48cd28017002c5d7800517a2025c15c82a3056a2eac5dc8bbf0023010425292ac8017002c008857d000a00d41898c4301da00e411480370ffa1eb40fc82b904ba0ad460686e519ed00de002831307d234f4a6983a0806b000401a832306fe015c01b804785721a3201bc15d012e12948e38ca10242026c3c340358002025c3d4803517fa129461786ef10f100d600087a9057230d2008c0011a5615b43d48bd48017000404b8007001648fc2fc87a91a05002e0038097113a2f0a004c47b29a221aa003c00506260fcc6874005801600240028007090e043426885250a4e017c5d794d9142e284c50a8451187d002e0048bb5000a001c2438149008d002631087a90002321a003cc85000a0fcc2b0852907ee0fb4005837b0656499c3da8660800b001401b8005000e06240048096800f00140988097000e002692a85f90082025c921928f1a1632d43f983c2800f001c02080970a52148c0c78183004600d434b92430fc2124468585f91a26101c235873d1705001e0008d0307e60c8a002c001012e001433380070082127c847801100b60024395808b098633bc0c790b48013010404b849f0cce423c004801d01fe337c015408b812e127c333908f008200042948091011e444439584c3186a32e463482631a3d016e0f090b48023025c24f80ff00b600440c48fcc80b7025c24f8667211e002400e80ff21360104000808b01a200ac49a805b08fe34a2008c097093e00440d9851e8023025c24f8667211e002400e804109a2000429181c5098a04f426188870022)) (q (ReplayFast.packedGroup 6 0x6ec0d581b30b5a07c405082d7191e409c14d8c73052e21940a086710cda00aca088247219e02749c884e309ca048c22089b30fe100ae09b80a1036606ac11782d710ca01742d681bb191e050412f87db04c20a6c336855d0ad60a5c63990270ba208640f88a9320822e8406487ef060a109c126828f056e303c0158a490d42047413d4261835606ec64782d7052e31cc02e81f115260c14126828f008a00aa12fc1ab0376323c63984e3184a31ba0b1ce591e263c240b18f108143028415980f904bd028605080f91865028609b85d1043201740dd81ab03e21acc82080a10c6a30cc61287610d824e9424f874301ee1a144ba8a630d41028602e81f101424e94619425f85661b04738413784be16b402e821505ae30cc2d6805d042a04dc612425f8b5a017410a82d710fa017488381bb04b3163c13e867f01ea0a0a129c4e5242109264e18f0e848749a413e8a92845b1e6c64f8f64843b0cb4184873882770aec09d42138b1a08ea108cdef1bc6098472441298bae04a20fec4111fce162422a80d083f3465c11841e980860fcc027898d0f55077e0ef88cb000652720efc759000a42c20eec6ff065906e603d88de83470b04156419f8b5617543d7906c831b045408b89ce82af001407781038006194a077c759205617440e140e98c26181428640dd820643ca016c02d01ba095c51d40dd805a095c4e8402d815e005439b86b3004e169c1f987310e5207e401680dd242618ac2f385dd04324cac0ab846909da4fac63040dd8c5a17742f2856b0e524cac3988737252602bc38680ef0156027c058823106b603644b6881701d228b49b28504805b009c00a87310e5207e49de858f0b4e1cdc40280dd005a048c0ee83ea81bb005406680cb06ad00b605785a7004e0054398872903f24ef42c785750cce10ec1f4839111ba201401686692656051c06e8dd5121a37d47c082a51f21037600a80270e621ca40fc93bd0b4e23749958a56817707a46f182bd1d6102964a6866726f1001e438886280070374001819f031a02940038759000a10e420d82f109a242c429580ba833f23d40c6c0a5002a23c206ec0a5000a23ba05dcb1515222a8c55380c103b224447ee8c6a814b000c21c83f3017600542e88649014a063406e8ff7036a06b442a808881bb001400a801d0b9617142e8815d072e1cbc412821316720bc406e88c71b0e13a406a84b0831b000c32483f30ba2172c2e28759002a00740c684150d5a068c1088252831b00545d840a58d662ec2001c3f3000a1d6400a801d017202dc05286b7031a17442e58649033e000c21a86a90a5a1b640dc87590c82174410e825283731d64320854b0d6e07f4140419f833e06342e883e907e61e0c2e881b903be1a74841808883bf1d6435d41b9800a1d6435d85cb002a007446b824903bd067e0028759002a00740c685cb0d6e06e432485d1014a02dc05c83f3082a1ab40d188250456022410881fd042a18fc1cf826712c2067a0fec6b70eb2005400e888f17e6198c0fe94008423084410e8c22845717443c1418d814a02dc05c843907e602ec11580050eb2194400a801d0b32226417c822d031a19cc326418d831a2c82116c015003a3f842cc928f115908ae1158015281108ae00a801d000a1adc3ac86510c462014a3482790f7610e405d822b045a536c4b084e9068e07fa116d0d704461ec2115c0050eb219443dd83f30456435c129422b802a007400286b70eb21944311946904f2486405280b701720fa44478bf310fe0e4c334822b003614ac14e871508bd08ae05b8015003a00143dd843907d202ec3ac83590d6e48643289469042e33f43118aaf100a231c274421f8d3a0c82109c759002a007431490b105060e3c482420b933a37dc2418f32817710bca5883f3002a20dc0444051a01a025c8e38051017507b601e91c7030a047a0f4c2b9134d078606a81651f9906de9aa93fe834b1a0c33e88a1166d066616c823081b31bec382835d036e1c0442781990cd21a0c0fa8899114203640848e3308c6280c23240d98df61c141ae81b701b21c040cc9003034a00da06cc6fb0e0a1c040cc835d0d0606dc42781e901b2374403d80b103c107a6334830517d6008418841e193920d820dbc07b0df61c141ae81990cd23a3c9879257204e13e4a65834f060a06dc6e88a3713921dc20dbc6fb0e0a0d7433487010332409c98794cb01b206968648368833303640cc8669060e07d40d288b91149069637d87010332213c38080d928b200540cc87050df619a40fa8683116222841ae84e905c207fc35388c7062e410c38a419f8a8207a20ccc705006e1c040cc94590cd20a6c00d9027261e1c1437d81f506ba1a0c1cc88b1043d066634286690536006c813930f0e021bec06c843b0862087a06cc705006d0246216854280db0f6c65640378cd201ec036834f02ca0a6c38086fb03ea00dc3418892806f1a0c0cc86850cd201ec036834f02ca0a6c90b834b060a0c1c38086fb063a07d434e884f117e228401b809107d215dc5fa85e90b5e07b423088e3036e4eac4d940378cd207d414d884f11423f3438a83f9280600dc0d2816705ae142c22080d9033e15041da41a5a7fe08c412087e483331a140cc41359b5e488c6c64129806204d2036c6690e021bec18e807b24fe0a740b2835502520fcc03681a50872) (ReplayFast.packedGroup 6 0x96e3ae8520841726741058f348487009c9de40b78ba2163c19286a90d5e238413685d10b1e0c9435486af11c202c405b4195902e3c1a05bc25b0ba209842e883250d5e1aa4434858f11c2213412181f90b92008c359899f07ea02e41f780b7024606520fcc40f03f1090e01188cd0cce1724359894d12a6403c1de824327fe08c212dc3250d5e1aa443480230b921acc2c78961109a484412d8ca917390c962e886170e0a008c31a4323882e0fa420c43158a2e4e02189c62d174218c440241cf8a2a073a188c67923790c2e2ad856b0bc232b2184c593114509e691f8278860f1b5436c858483db26ac0f641e987da07a2114c22900620df2182c9e10606411217fc26d07050bee438885685f3230c35f42e5a2a21bd427a4103800a040a16cc8f505e10b3605e819d1f8a0a1a165c18f04dd0b265a389bd16fa0b345bf42c78d0a291a01cc0330072363215ec36f15c9068e0d18f7a84cf531c13342b3884621ea112c8c7237d012e112804a805f1a6401742af89c21c9a156c8cf0ae90aae2c6837085434aa457941f18ea21cb20c2c15d238e0154119815d236201ec8e38055055609740c2907b19be11a401e82a1043210ac0f842ab8466174448d42a18946165210ec65b05b2087214fd0a912361ab43814235803a106c4d983d910060a7c2ac83a707f2185411a8731226213ec90b9194846b0f64692947d036a08d214fc3d908b2115c458893d097a0ea441283f9016e51ca14ecbbb2885073e21b914d033a1ef4417414d8c3e05320c9c345039e14542fb81930e364422140c8b7055509fe9118c391e2509f617d8f591ebe11b479a427196260b9459e41e383c626a2133c7930245098622089b30021097e5b6897684b71d6c908899f024509561c481c2827721f409d8cd51cdd09263ad8a6c845f06cc5f940a98e5e2d2c05482de841b1d4448f832c83eb01ec94941f1902e16a2065c5c9041900d6065803483d71a7443f41c58cfe22c4296401f825e007a0c8c6850135056e4598887038904263a483bb0de502b69a690d7082d013e1f98010807f00fc02780ad00ff01fc04140ad82b602b491f84a3004605740848254815b0fcc01f804f07ee53340c880ad13660b2c67e419182b600fc02786bd094e06446fa40d188221e7407e8b10807f0fcc0ad802303e207ac11783a7007e0fb4458898d03ea12b422d845301a22f3a0fac3ed131a1cdc01f849d162207d407e8ad50dd508be0f581f102b600fc0118495074e0fb4588898d02ba01f4084c0eb013e04220f5c03f07da26340f541f182b600fc011923f24aa34642cb83ed131a06541df926103ea1cdc0f841f584b6027c0db41f18046214a0f5ca7f00f9065665684130cce19a43c541919d220ae47c5415b82b648dc147415b824602bc01f8cc4814319a406c868a813308bc0504011849207d404c80110d79026692a81f504fa099c73180111e5e488c12e8f4f032206548b9815b1e4601040c7830b258214740f583f9010e0b2409180ff07c602642f6891709fe0f14335839483233d3c79782671cc607d40088bc90fbe1dac3f18841007209f47a88c8b0be207c47aa82710b3a167c43985c10dce1b8c0c841f18b26099c7318f2f03ea004413e922304ba2f243ef876b00723d442bf8f0f0a8a09841d882a3056a09fc01e8ec10b82166c4458eff1e4607c431b80fd0cd2069c22e825e84fb08640ae89e084cf00447a682671e5e11fc7a7426780223d3492a8f5509023d3a0fac0111e9a0a047a581f508d211b413e41f5853e163c731829d1e5e00e40088f4d1e1e0a846d883c1029e2f2491182a3056a47743f38eff1e463b043ba81f501fa19a4747927f17d60b641338309116a1abc26742a19e1e0a7c2c782811e96398c0088f4d007a0a8c15a8eff1e4603f43348e8f17d60bfc1639003089a103c760842911ce3cf214fc9171cc63d541408011053a0b0479184a925450a762c092551ea90a067318f0f05760a8c15a8f551dfe3c8c24f866701b2240213fc2bb1eaa209c15a8f2284fb1bdc79742798d6608ea133c2671b6100461248f0f1cc60a8c15d82b51dfe3d540088f2284e319dc797936b196611e2133cbf71e79099633e86130c0a0074458857509de11dc14f42638ebe105a0eec6f903b90986667918f08f1002e00589b516ce2cf488e8b6884bf24f417f827e849b1d2c29d90d50c7908ae09182179be606360c68c3c8283048c5058df2826f09ec4f5410b9cda0ac47814109910a039c64740cb827639da050c22b0605017e3ad89148043006c2d694a9042e028463780210ace17442d681f10d66017c35786a904fa090c50990cf100a096450885e9035a032c33a8af88043042c63780a1003652a42e882190b5a085c2b38021002607c435986a904fa090c9c3810904ba18d478041099be604dc911883f055e28547cb8f73096e04247cc410b98de00ac2c7801b295216b410b801303e23f8c35786a90cfe09f424d880504b221a42f488a1036a17bc0858b9f24ad04de41f8df300be05249118dc0823b052420440a1803652a42e780a108d2004c7f189068143006c2c784690b5a085c009802b03e20284450811d0d66090c23886af0a5a01d44128424823b163c7f140a188d2163c00986671fc61acc238409d8cce119c2ba85e50aad01763078440805704dc11785d100ba)))) (q (q (q (ReplayFast.packedGroup 6 0x22140a8889702b6034c93485b882b732bc016801102a2009c0ae8d1d015e039c902801506464fbca0a9315117e0fbc1ca822c81a7033401691b302b6034a0e0c98b0846299a097c12f06660702112c5d1020503b6002896501d9088e0029022843b044c002865483fb46e413041dba1de0c3a0d2c1a50c0a06e430b870500461be403d86ff000a076c13282e7055a0c5c00280110932088c05641db9f823ffc0c6838683731c1401186f90dfe175446e41a58c0a1c1401186f90dfe04e419741938df20c5a0abc6f118de04ec07e821c8287106c3c94141803611541e34137803a106c1d481fd136504ae5d0820c824302dc11d4107863a0e0a037c223047202244ae403182423cdc79685a100220dac72e86db0b7e210c42387670ee6041c6d7823b009a2f940188aa5084201ba083cf09020e37dc2dc8055238e3c240ae8d1d020e37dc04f85cc824300543ac8657277200743128623087a3c244028157024606346fb41078572397207dcb7f00f6299a076c5d128d204aa065c02d0021022e123919880e70d7c4868df48097422439b93b30b6217ea016c0b1005900ce3198966805b01cc90281c301f601ec0168033240a106c02584d10115012e07d807b005a00cc902841b0096022e3b29418809703ec1fa843b020e012c1b44073805a00cc1f980ed0836036c3ec84d105e208647848dab00e6095c6f9402d886203ec902843b03721d4401684e917e2022c1cf832d0da623b4404807b0246177c6f9408b887606e401684e9240a10c407d801500f63ffc04585df1be6202417088ed0d4e403c1128acd01b234b2045c1b9005a03ec21d920500f63ffc5f884e90ea210c419687a70da60d446fa88ed24ae0dc44048f71165e0a2c58f402d81f610ec902875101da0bc402583691e26202434e889f0d7600b4a79404b8ea200540a18919048600b601680ca806710ec0199205168500ce9028a0901f601ec07d875107ea481401988df0cfa1a0c0c9869d0d0a048c505804b024203d406c835b0876022c28981da811729544bd808b03ca2e2a025c70d06a237d2019c29d032604dc0ea80fb0dc248141fa841b297620c441688150f6e1ffc1d08033063a0d44193833f0046291c1638b3714aa19dc45f81a51416124c5298397147a1004122915a80670e840c98f5f0d3a03ec3a8920507ea0fcc07680db11be1a143598fff1416391c7188e4902824e846fa8d890096160c01982f501b204846f5852f201e22fc1e48e36874303ec3a8920507ea13640ed88de853b00549028b4483b748143428b3c832706e4902881701f648140c941b981f61a143a8920507ea06e20c9c07b028104de9028ace81f702bc09b92052682481413d843b13aa04dc0c981db086203ec14e894881f710ec00a80fa83b7064c90281db087604dc20d920504f610c4a0c84d1052609ac57a4193a40a10ec5a19205002a2d141d092050836064a1d0d205002a0e8c52d429d8bee0a7209bd205015e04da0edc43b13aa106c00a8431074217dc0ed429d8876106ca21861d16b9076e1d2829d146e0cec0ed8a5e874b09ec0ed8b60853b145419e829c8747106c5288acf0327064c5a343a18676439428a8a66861b2dec26c830c873f00b498a43979242244c58040a58d3602921c9d2550d790e463a080b127fd05ce0208172871f009c11843878eca37d21bfcbc113c60bcc54c43618ea20d821bec23507290dee63780870275090e00e8243111107ce2e486a90d5e1acc0f984c711d50de645f853086e304549e9434b9936376a180c1111be50bfe8b2854a85130c0c12041ff869e1c3a077c69d210500ae077802a828f22fc09040a1a3260982038d04d00e2298203bc06b00ed01c61c4904d14260bfc4da807116ce048c0888b691be602840a38bc109a502866f98a1301422c1442d81ff09ae051e2748e00814337cc50981470f7e02840ff84d71c5907fe1748b1c828f030421188350efe52440a780e2814307fc30f875d10ce07ec828897703560e1c0a380a083ff13a449d41478b9e13a4a6d407187122d9c4b089b516d2108c1c48a13209a0bfc18e81ff06960d1c038814713923acc577414796d20e2482689b5063a284c17f81ff06960d1c038912116d501c653c8a371fa617dc038814683ff048c530831d16d21a6c3ae837116aa07fc80784d105c20a24a48882d0f862cb40af83010d861c6c1968633160a030400043719626284c08882e91be50dbe3c0821280e31c5487d83cb00e229aa1b0cba10d76247410690a086b3048c4eb8df2840b08148dc41a7834e4f721abc3f500210d4656286d304f50bfe38e86a3131d0be636786cd119a289a12dc12312f237ca0c0c2f3030214d4999421388423fe2056ca9b132210845524059841e0164056419f833e313ca5f888d0eae1bf400e81390d79067e12d85590ac615942b4821305fe22c41fe89610eba410417c8347035a067a195c8b10ebe2ada17fc1e707fa18441fe82ff04c1096e10983fd04261844303861505fe3bb400e82f88427084c2c985cf0d79084e82081ad240a00743ae821303ce096c2f085dd0c0221a43e8841904c10c960c78bfa84271d7481f81ad2656084c9de81e704b60c942ee86010bc6242c3af8a9304610c9681f81ad2656084c9de81e704b617842ee86011fce098212dc2f9016e096a17cc75d05f1) (ReplayFast.packedGroup 6 0x8c00b85cf0b9214c41bc939c8067009c1c18816802b0e0c01388170196027c01180b1002a00cca3988f31172414406e80db011903760168015180e1cfc13940db805a059c40582731192117435e40338196009c00b838300660334058802d268229649f540cb870602ae0138caf012b0254065409f870602aa013c0db002e009c11d823107ee03746078043016232bc065802d002a0fb4a2e8da5013e092c9f740dd81b6009c1fb801704764814058945d015e0a8206dd20501ba036c1bd40dd81ba3c1a06dc0db002e009c09040dd81b6005c013831d0476005465780e7016217c400b80cb005a16ec05b858d07de305406e8273283a5104a45944c81b7036c072801701620e3c7808c0f0b5a023ca16843506f50396072801681b7009c11d8016815702c413d4017802e02c401382f10d6602761bd86f0810739bc1138dba802f1b6c4ef8caf0db62a8c36d8015154a02bc51780b1004e0bc42688017013a020c2718a9c813b1b6c0588a8b015e28bc18e8345288a416c55340178db6032c00a8aa511a632bca0b874b015e28bc04f80ab0162009c17884d1005a036c274816712b609cc1ba919707de2a8450781eb002e43ac083908881071d2c2898fbb270101f6359811880ab009c2d240538076009c041807d00aa05f41f9805300ae04043ad82191356403400e8547218a06a40d785c90b9e1aa404e91d304ba0d240c0409d8cce119c04e8307065906be0138572830312ac0c6820b069505f6359823282cf18ac3178be082b7009c8e34151844a021a077c0ef099104ae31c808681db1d640028cfd20de42c410f4019a2f200643a98015003a00141c2903f01b206ac07683fd0d66107c5c440ed800a1744076921905bd00660028018806f00140078019a04251a4002800f2042005400e88c4801f089400a808302560014007930b0c4e0bfc369926f17120014359826f05b1003e3a98015003a1bec00788fd0baa06c446e400f8df6001400a8037025608943a981510112059c190800f003248644b64151802a0074002804307e60a048a0412b8ea6001485886b303bd03ee17b90ae816b16d41fc40a383a22822046c123031a37d2043c0b502562dfc50d80e7010e2da41a080fb168a0bcc04680a306b102d607380b507122d1205ac12b16fe021c5718a1b01ce0bcc19b8359016a3c1a095c0fb168a039c0538a1b010e0bcc1ac40fb8712039e0738b7b010e286c07d83590eba021c5b4905d29be2c9c0958b7e81f7021c0738b6916f6286c26c8b45061a06bc28880fa81cf2dec0438b691436039c533815112b22d120a8cb7b01ce299c50d815116fe22bc598815f010e2da428982f505d210741758329154a2c64389878d22f2216c3e18ae3226e2c2a0a8ca1b010e2da407381cd105e412c5338a1b010e2da41a1831481cf286c0438b6900f62dfc073875d29be2c9c095cae306222cc2073ca1b05e62d1205ac31d010e2da41a98a1b168a0234051c25316e1021e05a8a67014605440438343115e2dfa043c12b010e039c05a945f1e490546095808701ce02d4a2f8a6716620ca4792412b8256054404380b514ce039c50d945f26522fa20a8c08716ee02d4533831d01ce2dec917878d0f8604ac4dd945f01460d541a38b7f166239a43a381cb056240ba095d205014502d682680a382a2039c5bd808716ee2dfc283812b168a25443cd80a3017202d4571833b21ca42744d984d11436135c5b888870d36115434084cc82a3039c5bd8b450e9e021c5bb807b14ce517c0b083390f922b8c59886850c2e07fa095cb4501ce2dec0438b77015e299c05882a715c5039e27392ff03ce286c5a280e702a22dfa073c4e712a21a141b04087810e25440738b7f0da20d7427386850255039e073815b168a054450d415ba92a021a073d2ff010f021c06d826102b62dfc4a8808716f6039c1d690fb14ce1e3c598415b92a2021c073801102b62d140c0835520ba021c06d844102fa286a0adc15b03920cdc5bf41c982b60c740c0c6d11055056e4a8808716f6039ca0c815b03022dfc1ec8c6708a24d420c0c15b010e2dec0ec874f15961f5c41a895101ce45341d68a6682b7021c5bd81d90e9e2b2c3eb877f24122d7a073c0db03b626ca043c9bb005a021c5a2815b16fe2b240c04087805a2ab4013802d231222340578b7f03922d7c5338b7b0a2a00b40139047161602c404f8ae303ca08fc59886dd06320c6c38a808707de039c10841c987b214041ba415b9376286c06580af02b506064468b45030202bc19a8a66830322345a28b7b015e299c50d81d50e9e2b2c3eb87950fa61e240c080ca82fb2b8c5bd8a67039225440be81db039e24445bf87790da2412c19f811102f220ac0af93c883b7036c20d845707b246ac11a880318ce1b4443b845103b505f605e819d03420304585863302fa106c692417d8392073c5bf8a29067e04443bd8179154a1e4442d87c116320ba4301415182b61d243708377130e032c4dd922502a2030c5af415b83a61d243708377130e2b2c3eb87950fa61e24533831516d2050c0c08b7a82a3074c3a486e106ee261c56587d70f2a299c3cd92d116f614540be90fb166101664bf83e700b103ae002948504c5039e36b80ca81a704b434881310cbe0b4a03cc2492111009e058815d00f232bc013802d01d6039c04f80111a3a)) (q (ReplayFast.packedGroup 6 0x205c04581c280b30634043821f1c1219e411f40578062029c017861703c231bc018875506ae106c053802f0b261c1437c854903563ffc30b80f30cd20a7430284ef00b2015c16d818123be041202fc18f03c1016e147939d00b61c2a02cc0590c0a01ec37f800504d2164c0b2808480b3001413485930dda00ba02bc593034a015a017c4f70061004e009801b871200c2009c0130df21bfc2c986050272092a009c005002602dc0188eed07ea1e4c8804013802641bca7380310eb64844017869510a2079c954827b0329004e00985930036181c3dc81ab241600c200dc593000a09a49d1852d191a00c2009c06f00260a6c33693f1019200c2009c06f204e004c07e8075003608b4018819f0476008405b8571251202aa00dc075003601bc10a85592952083c81381bd01e2001411682f12292091c8448f1300be0164036897102020c12055c27704e101d61fb80ab04ba01d2055c22d01560bc203ac22d00de01d411880c680eb03f4116806f204e001403a82311dda22ec0b140c7833e4222055c22d046101d611b8db700ea277c789811d1be501d611b81f680df00c4646858d0d3a1d6c06488690cd206e41fa890880b3016432c406d8836192c0b34061884625aca484057800a164c39a403180620014055947311e6015c48d88ff0b1a0a8413083f700c20d5c20d813507c201b44c980dc80db0fdc0a08263024212ca030c0ab0062001402b88ff0bc6098486783f71236067c4799473054216342dd85f100da0b1420d81bb1326031c03a8a8d16d22d9c582861f046a0da431d405781d2018402b81ce80c300c4055800500c2164c9d1826907321512030c3570d7a018435e83f7000a03a4037853711921ccc06ec0870c12037209ac0050c324e8c5f740e987ea0fbc01880ab000a098416986190b264c5420840c7800a0b140da81da8157031c3a880ab0466184c30280e90326090a055c0c70062001414582ad041a098431982b1048a0c7430d84d10b7601ec2f88087026a410449c81c7035243fc0be863b049a051c2118509015505f604a8b0916ea2cbc16e8ae0826b04d44ea9412826b2bfc06d8e2d168503ae25c80da818f01ec018800504c2184c11c80c718ae0ac414f90a902ba0c0c20a89610da61b445628f071e4a088450740c78cfa1be414e826480b33a5c02c4061830a31ba018c0050062057430a806104220d5a030c005051214aa018c3f5018e001413080eb02fa1acc11d8135030a018413c821904ba00c482c881f13dd04d635886150cd2079c0e68209045a196a075c26d0de1031e1fa8011026a0014075858d0132078c1fb85c903ce067c10c825d010e41640638423101210ac3538977007a0b8c5474135800a004417083f701d6078c05b821904ba508482c814f219604d20f1c58d000a0c0c0ae83f50022090410840eb81d60d5c00286db042103ae11d823301d608246f2807f04321af412e860703c6077c8df8a8e81d701fc10c825d033e205c82c405981d601620f1c23304122a0c33381e6818f031c0cf81e2818f031c2c68005129e0c0c1ea826120a206ec16240c78d3a16342e48207018e097c14c83c6818f02dc002826117420fd40634299a006181c9c540eb8c66035c075429785d63812078c2970532006c6284047943a2a9c03580cc805717443c18fe501121ab435a80410056408c94780ee805701042d685d10312060c01580470e56224407842eb993a0042173cca9011907065058a811be9061e0c38f38802b005427840eb802a03aa0a3c0150381005e00b814680ff005403f4137802a04da170c015097d07f600a81fc80df005403742df802a0df216cc01706250b4e00b830a8593005419242c7802a27ca050c01501410b1600a8017065502b600a80ac84b7005412d4071802a01c2158c01706c10ab600b82f883db00540f641e1802a0782155c0150591061600a818483c700540f14261802a0982106c0170419064600b819081a3005c068406d802e01b20e2c0170389002e00a800a84cb0054132405d802a0172028c01500a10a9e00a92c081d3005c07441b7802a06da04bc015012d0a8600b82c4810b005c042429d802e212a04dc01701350a4600a85b28517005c31a4281802a20ea139c01515d505d600a817484c7005c2194139802e04e212bc01707c9035600a80d48497005c1974127802e049a124c01511e1091600b82aa81c300540704243802e2eda11fc015104108e600b891e846b005439d411b802e046a116c0151355087e00a890e842300544ae4165802a05920f5c017133d031600a80c483cf005c46d41e5802a4b520efc0171009076e00b83de83ab005c45f41cf802a4ffa0e6c0171161072e00a89968393005480641af802a4ca20c0c017114d059e00a89b2824300548d14119802e14c2083c017111d040600a844081cf00544c240e5802e15d206ec0151369036e00a89a8819b00544de40cb802a2642058c015130502be00a899a815700544db409f802a268204ac015137100ce00a89b0805b00544c44027802a262a011c0151345007600a89ac802f007400ac027240a205c00a92050155005600b889f1172481400a80b1015e2fcc44f869d06ca0d6c3a8814705222e143e5862b119900560578033002a0e0c0118027195e00b404a80cd0d3a1d4404f86b929e61a0c2448378813f) (ReplayFast.packedGroup 6 0x108c81987d70efe037c066808708462d1c3ec8a1d028a019481987d70efe03dc0508b330a66520415980e1161a06742bd8645163503e63ca815f02f102865a38a1d010e033429982f320661f5c3bf80a105662c3207bc15d008e36aa07ac3d900f9035e04380cd0a12035c19f860a81af033404384230e9614f441687c302ee14cc57280f5161a017c31980d7219e444c11e8b3313a6443a07ac4230e96419c29e40f396e62df4225808681e316ec88640ef83a60e043e9878902b2483a075c07b143a0e245a392ff16d6021c00f825316e5007e08a82f309aa007a00bc017001501ce3c99252805300a40394003800603aa00ac0030029021e001808681db000c09b40e9800607f2073c00305bd01c600180708143000c05040ad800602b206ec0031549035600182aa819f000c571405d80060172064c00304e5031e00182108177000c1ea40b780062eb205ac0030e3102ae00181668153000c2e940a5800627fa019c0030065008e00180228147000c58740958006290a042c003043d01fe03f8085012a027678b82bb1ed90256001852b04762a9402783f7011b18e4002408580060fcc00880851cd5022e1fd805e811336ec3748db480b731bc0d7870f006239c43aa805a810b0fdc09580048033139c024801880fb000c080407380060b8202fc00304c100d601a886d01762392026cfe500e61acc03e804d1cde017c00290b7000a363472e81551ca5017e12e805f27d501f635982a70de101ce1338030809b013405c94070246129409d404d8082035402683e90022444404e800301aa010409280f903c206243f082c920f6060c03d86b3220207d45e386db17e6059c06b840d254a11bc4b180f704660b3a026c0d50082444406a82c900820a544b78504807b488c23482908057068c73982a91e090016736802b01120014252804d1edd001601e8f6f000a36e4044802b0d66015201ec0051b72022401e9111021500ae7b080051b7201cc79c81e90d7a3d84039802b1e7101ce0028db9011201cc7b7807d08da49147ad407d80063c640398f6f1cda00146dc80850b1e01f410d85c31d9101f6736807d0111021678c8e6d0112249c03ed223056a09740d78f28800b0014032944700fa02141f68f4707e600447368f6b1e3208ec045825d203608a43d28ec90ece29dc1c694b11e81022e03280050476511c03e80850112128c0f082c900f641ec0678f28810b02240208e6d030e097406a82c91e3244444b7407d800a0194a23807d030e09742a2407d811200141c9402ba4aa0222002cf19010a16ec03280891cda089c15a8005030e3ca415182bb1e8209747818f6f00fa3a3c334858f29620b5c01581cd0a5902160449255010902267368e0705723c62002cf6b1e720014042cf6f00e73c6415d8e6c809b042c16080fd0d823ca2002c04d0d663c647b0814f1106201a001c22502ba01cc0018103000a0ffa039c0030eb2176c001807301121d642e585c528ba06c40f540738eb2089411180ed0b96420c077869d0d7619a410e405787220142029cf091b56012e0f4807e806f05746da402f8b921a6435f4019800e01ec4a380410965005e00381f1144e4c541064013800e2ba2007c00f000e1d44156870a801f004c024800f00264184273800702ba01ec8f1837f050236aa009c00700621c3a007c007005e1c3a003c7510d0a1a0c00c80070d66004c007870d024e1b442d580a50cde517413e400f800e003c354801704c2001c3598084800f001c01b805320de41a42a24037800e00dc3d38960806f003c341867d039a001c1c48260800f01cc355800700ae07540ee400780a601cc11d852b006e19f4341868500f61d44045870d0732036407a8007009637ca045c053047614ac01b80190d0a01ec37d86d3281e0bec6fa40738d061a14a708072810b00dc00c80490415014e029808501160e6436886ab03ba48fc05a808500f6022c1cc86cf0da61a0c35581190f4e077404a82c680a7014c046409584de0574102926e811b021404583990da21aac359867d0d0a08b4a798465036d022e33e8683039a044c045807b0d0a048c341867d039a015c08980850d66021c0c682968117014c08040858d061a141d5807380f61a14091820b003100de03d91f480331a1401b80190ea2213c03d807302460bb410b40198d0a0064342807b010a039c179825a810b1a14341867d039a015c01b87510e1a0c7408980f5160a2da4060816f244d01ce342801980322cf201bc0850f861f3c36986fb0d0a006403d803702ea022c5b4807321ed021636886d30df61b0c342801900f6048c04580731bea021439182a51e0d006600c80708117048c0e04085940e04445264073863e0cd4526402b8e4a01ca002c005005501d60eb80a280e71cc4054406f84ae0942036c46d0585009e2c781c48017015c005842d0061002e008801b0062002c2c9841b005e0014273875b189a21448828665195208ac0468817045e069a005c06f00da002c017802709ce2cf2013c02f004e139c509402785e6139c115400b99520014043802f09a203ac00582ab0e9a138c17082f3004e108c5328c0516dd009e0138275012901be234806d031a08ac0918be280db106ca63803080b3475c528405786ae00140b38057083600bc27394c70eb6099c02c8c6306120e240c6822b00e6))) (q (q (ReplayFast.packedGroup 6 0x9c78d8dbb010604a47a440279fca1acc0028057009a009c02083e9005a007c15d8fe11e123c343448733260900b600f8e691cba39bc730848b00724c12013c6b3003e01ec05c818f05790076113801f14961ba44ee40178b76005c046401589a202e41fe40038006009c72780748007007406d8003002a2a5c0ae819718ee36d200ec02709a2007434d91ef117a080c01a813d07b24214837401d804e00540df400380ea0054018807b006e00b4009801d000600cc3a5800f063a01cc1e64037802a00dc03d802700ea005400f8003159e003c268834f00b2021c007831d000e1d2c5288b23079a1b2c086804709e5016627589d5141a2cf4007831d010e415c417904b00b1009e00a8003002a009c007807b13aa01d402e8a510a1214e40b0831d105e412c460817a80bb009c00a80378062004c5a04027802a009c03a8a9718ee036c04381971fbd009e54b8037004e294400a800300ee05a4074805f002201748858537099501de03a80db03b202d400a80030a7e20cc7ed80e301822bfa013c0db002a000c0068015018a01d405a853f10663f6c07180c1002203d403e819d016a031429f882d0f8605dc57f863300ba009c59e90fb006a2c8c48691970d920b32013c177016a32a401340759686005600a8a97006f065c06d400b8032002a00ac01f159e005405c8a50802b021c00c800d0e8a036c03a893100ee0e2c04085830be600dc287851716822cf41ce92d1055e1f7400a8b3b167e187410990d3075e1ddc3d087ff0d1e29d40b883cb0e2a2c8a040c019001a1d1406d807506de2cec21692d10f262d0459e86c702c21f1203bc077299a0fcc0ae8dae80ef05746da84e70032003459e851714a2007c05c8ace80e704440584067857237d2031c01f15150186061861d0e9a075c1b387d70f9e1f543bf880110b2084c201949700ce16842fa85f30f4616fc362884302621d9c34783b68093187c3df885d10ce03c43214047888612b2021c007203900d622888bd036613f200cc00f0086185c00f8043003200d41f88705014e478a00cc01915b5010e00c80a70246011c02480190eaa001c15884e50085011e1c480470032001c04d837e808f0064053822a806b325c273803480871c1c3378fea806b029c091800718dd009e08b82fc804b013c01383ed07e6010c1fb86b328ba009405c807301da4b1c0738034804f227403f4025803e517427380c8803f009400f800a804b001400f800d0bee021a00fc25d000e016a006ca1d003e00341798b46803f00045be8389019a021c5a3876f0f9e0d9c00f81d100022df40128dab02920514013804700c229a41b287b316c2464c58680c102da05849688b7880c300040758b7c808f00045be8f0701d632a2013c0cd010e2d1c3b787d700022df4599948101f2009a012c0cd010e2d1c3b7800116fa00940888026804b01943eb877f0fa61e2421f401f819a07440008b7d010e007c7898025168e1d3475589e716e613840404025803e36ac0128b3300022df43b19061164e07b41808a68804b007c06681d100022df40438f1300a600345a3874d0ede3aac4f380ef0fae2dcc04287cd09c22dac968848d08f6383c5bc401f803e00345a3401f810e007c30f80cd0ede1f3c3db88670fa61f048ec874d06da01ac0e8895712aa011c0128e510af2168c2ec816b01a61e8a023c0cd010e1dbc3eb87950fa61e240008b7d0836011c18e9333298e29a2023c41b06ee00045be94c70f260b9a00fc00d168e2c3402380870e9a00045be801f163604b441c9297022a29a497f8b6a803f00045be8087260e3c4c5b984e7003e2daa013c0eb14d10036000838916f900060138a1d019a021c0308b0d0002053c716400180c603340308b0d0182021c30f8027143a108c0ec853301e6003434d819b025a051458d800126e1018e0308b0d004e28740668087029238b2006c00d0eba2874043874b019a108c29980f3206e37cc34d84d11c961aec820849f276d01860068027008e28740668087084614cc42d9041209a2bd40d58a690456035c0888b79117a03ca013c00d143a021c3a580cd0846076401384d126e2018441881a101821e2485d8b0d15ea01dc42d8aa6804f2874043874b019a108c0ec802726e2018441881a10f1242ec0a98063010304545b54063819a030458680bd001a1d74031869d15e9018e35d86bf0cfe1a1c12c8a5c804f00343ae8a1d0102392c34d806315ea246435f826b027e2d544b08b4b004d018e50e80811c96136400685330062018c034c15d1b55018e34d875d0432246435f805303e60e6c649400d943a021c3a580cd08462d1c050800d00d2134404083fd00c6037c58682ef026501a60508ae50a664c4c06a406381422b945a3800d143a14cc0318b73052604ba031c0a107fa021c0668423168e003498382ef0bf9003604380cd03b2108c50e8b47014203dc81987d70efe011c3ec80810f9e1edc07e8b1b229e2c343ca87d30f8205140a48e4b09a2019c034806b00ca14cc4ab89551be60b640709209017a067405f8b610202018c0fd82d505a21c7c349828d004a394400685791089018e1438063011d0406534827b02f1023e047811a81fb033404386a7260e07eca4c8b0c81ef2d1c1798a1c81432d1c50e82f30141037e06680870d4e4c1c0fd814d161902865a380cd010e) (ReplayFast.packedGroup 6 0x6b43ae802f005a00f40008037002e055c01a81de801f007c007800b000b007c004904d0072044401680230056053c087800480170024005803b0022002400f904d007214540144011803e003c00882e90045002e268801f0015009e00f80090eba2464019802c801700fc716800a804b007c0ae80270049000e00183628083000c02d403f8006033a01ec003149100e60018a368067000c474402780060792010c00315f500760018ac08037000c55e4019800627b200ac00313ed00460018abe801f000c4fa400d800602ba005c00315c100260118003003e4d02002c15b0049000e004800d017600142c780b701ca21240014009801a00fa002c00d0016001412e8015002200cc0108c6f001200b4242815d001d005663780090d7900360058005010e009c003800d0bea011401e800900820044019802d00322404333869f002a07e4036801a8033004401986af0d52172423481f303be127c1ce801d0bd2005401487dd11f20062007c039001e21d42aa867a804f1bc409d803d0082002c0f6834d280e08c434e820703160b5c013403d808a173c0238c6f000e313401e4047808a0ffc016800b002200cc0028583005653243f1881d0fba1fa42e4846918de1aa435781f303be008c2f4801d0296006426f926d0a66022a022c249047500f601e8022807f1b6c001403d988a00aa007c00f2171000616c80008077216c0004037850a000201ac24f000100ce0078e5c805b003c733402b801e376a014c00f1cd100960078d8c8047003c72c4021801e39ba00ec00f1ca5006e0078e5e8033003c73040178506000200ace65001f005c0078015003214ac120813b0b5a007200cc003002f005411d82190022005c00f881e802f003c77e82a31e11003e00b8023001e004403f4017801e004400a823a801f006c012801b002e006400a823104021bc474793f1001e008200cc01b0032009601186f08033006c00a823b004a08c42d68219005219a42c78b5301ca0664103801924fe01040374019803e003c13f80188053006c378402589a21acc014401b8036063c012402782e6024c1654025a80e006e637801b00470054001852b117600762c780a8803731bc06c8669002a08ec48084690432007c91180199bee0ae47844017802a08ec2958002802b005c00c801d0036007c1b99255007a005200ec01b002e00aa00dc01d00323a3c04b82490b1e02648284019802e006401f82bf07ee00441b983f3052e006a00cc019002e37dc15f8f1c803b0074a028050803b005c147401b82a2037200bc04b002d006600f8373103d005e00b81ed003e0dcc40f8a4e802f08b400b93f1039200ec12481070ff2414200bc1ed06e6007c51a401580ca014c15a82a31ef9003e15a80668007000c1c4801f15160054001800f018e037455180cb001a28bc8a6878f003a2a52001c003002b02e40314003801e171c51789df001e000c00a80cb154e03740e990f70032008c00d80ad153a4b4400b8aa08037000c00d92d128fe0f2c1728aa080371f5442c800300360372011c9df001e000c00a80cb154e03740e990f70faa21643ad84e70f26024420d801b91a2235400d8a9a8033003c2e380cb002a277c007800d0002037400181d321ee1f3c3db905f145e07bc30f875b11aa00642738091015a00dc54d401981ba074c87b87d70f2a0c5454e4015801e005455180dd0196108c2604015818e070c00a8c18801f277c011807b00060bcc06e80190396003c0129423063a1f5c3ca8a2f0ea20064018804320e62a82012c0191545008e00f800f06aa2a2a00ed14920ce0002009c423292220d4024400180022bfc00e8013068e009a009c96115fe00060118533006200b41bb801f013e2ae40128a3f297a000400381ff0dbe44742848013160d008e0118025803e02e455c4023947e00b404f8b09006a2c140a184e70eb6075c0118a4521ee00cc01288f711f602444fd948b160600de03090de806b00b404f81d70046291487b87d70f2a00cc08b851702fd00ce006802380322c2200dc0610035007600e801f161a45e455c401da09a28fc57e838900462c2400e878e8047008c051801f019e537c04a878f004a2a442118150805b00940a88a90804b08640124029856e00241474025804a27ec548806b013d00960138025152200a40168355068e0d4c03482f5014a02c450089cb066227e2016c961004900a60128389152205744fe82f51b55009e00f8ab8804b027c0018a9113f6057407d401d8846027a00dc61d0ff5005e8a887d70f9a1e5419e85170d8e0424721847d12d100461f9802503d2005c00894cd0051005e00b85911fca3194022925507e60fb4a66801101a202aa00bc0170b561bdc0a080450172047a00bc01f0b561bdc0a08045023e4bfc064804e8013007402a801d0a5608ec00f8009094a496c4ee8a9d20b2095400f8a8b1546144c05c8a2e8013007c004801d00fe14ac5ee82bb14950026013801d0a5608ec06e801700223964004807f005a00c400d807880130074295823b1cd2363401384a524b6397497c8a9d0fba11cc3b38e6501fe204c00480b31cbd00b600290b907d200b2013c01d00aa007400f8e6b0a56027492d881f1e6d007600e800b801600c200ec057004e3f9400286b3011242e400e9488804f015c02683e91fca0014359801f005a)) (q (ReplayFast.packedGroup 2 0x2400f800308461d2c8268039000200c42688013292200ec417904b001600540c888af00e2157c00c400b80121d741c2831d010e007c00484d10e961d74018933520e60074021801a8007007c0008021000e0102000c009003e021c00784230e8a413401c914d106a012437089610006002c004801f2082) (ReplayFast.packedGroup 1 0x107120022000c01f001a009400f80030002001400a8007004d00160028003810e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28084 : (runProg 6 (evenMask 217) (s28084,get4 s28084 0) p28084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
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
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h92 h100 h102 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28084 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z948,(R Z4965 u76 76),Z948,Z948⟩,⟨Z2001,Z6139,Z2001,Z2001⟩,⟨(R u102 Z2782 102),(R (R Z7090 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3992,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1177 u88 88),Z5187,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2148,(R (R Z6359 u24 24) u88 88),Z2148,Z2148⟩,⟨Z2997,(R (R Z7229 u82 82) u92 92),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z446 65),Z4356,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,Z5456,Z1470,Z1470⟩,⟨(R Z2345 u110 110),Z6528,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3216,(R (R Z7496 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R Z697 u6 6),(R Z4740 u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1631 u24 24),Z5818,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),Z6712,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,(R Z7584 u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z978,(R Z5038 u76 76),Z978,Z978⟩,⟨Z2040,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2040,Z2040⟩,⟨(R u63 Z2826 63),(R Z7117 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z281 70),(R Z4098 u76 76),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R u26 Z1289 26),(R (R Z5272 u36 36) u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2176,(R (R Z6394 u24 24) u88 88),Z2176,Z2176⟩,⟨(R u127 Z3057 127),(R Z7272 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4490,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1502,Z5639,Z1502,Z1502⟩,⟨Z2401,Z6574,Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R (R Z7514 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4803 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5859,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),Z6772,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R (R Z7669 u92 92) u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3771,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1026,Z5095,Z1026,Z1026⟩,⟨(R Z2081 u100 100),(R Z6212 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2883 u24 24),(R Z7159 u110 110),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z4176,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1306 26),Z5351,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2224,Z6430,Z2224,Z2224⟩,⟨(R u124 (R Z3123 u92 92) 124),(R (R Z7313 u24 24) u88 88),(R u124 (R Z3123 u92 92) 124),(R u124 (R Z3123 u92 92) 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4561 u36 36) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u26 Z1518 26),(R (R Z5712 u36 36) u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2498,(R Z6615 u110 110),Z2498,Z2498⟩,⟨(R u127 Z3263 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4885,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1812 u100 100),Z5990,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z6819 u92 92),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3575,Z7768,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1083,(R (R Z5150 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2131,(R (R Z6295 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u49 Z2932 49),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z4266,(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨(R Z1392 u92 92),(R (R Z5378 u36 36) u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2269,(R Z6483 u92 92),Z2269,Z2269⟩,⟨Z3177,(R (R Z7402 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),Z4640,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1550,(R (R Z5767 u36 36) u100 100),Z1550,Z1550⟩,⟨(R u113 Z2529 113),Z6655,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3299 127),(R (R Z7559 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4929 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,(R Z6104 u82 82),Z1913,Z1913⟩,⟨(R u113 Z2732 113),(R Z7048 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3692,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z952,(R (R (R Z5002 u36 36) u76 76) u100 100),Z952,Z952⟩,⟨Z2015,Z6147,Z2015,Z2015⟩,⟨(R u102 Z2791 102),(R (R Z7094 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z213 1),Z4020,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,Z5197,Z1235,Z1235⟩,⟨Z2152,(R (R Z6371 u24 24) u88 88),Z2152,Z2152⟩,⟨Z3008,(R (R Z7233 u82 82) u92 92),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4432 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1480,(R (R Z5469 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2352,Z6544,Z2352,Z2352⟩,⟨Z3225,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u70 Z708 70),Z4757,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5828,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2550 49),(R Z6744 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R Z7633 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,(R Z5050 u76 76),Z985,Z985⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6184 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),(R Z7124 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u70 Z285 70),Z4122,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u26 Z1293 26),Z5285,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2183 u110 110),(R (R Z6400 u24 24) u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u124 Z3099 124),(R Z7277 u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4500,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1506 26),Z5659,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6587 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4849 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1756 102),Z5958,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2622 113),(R Z6781 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,(R Z7681 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1053,Z5127,Z1053,Z1053⟩,⟨Z2105,(R Z6223 u82 82),Z2105,Z2105⟩,⟨Z2891,(R Z7168 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z331 79),Z4190,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,Z5358,Z1343,Z1343⟩,⟨Z2237,Z6446,Z2237,Z2237⟩,⟨(R u63 Z3128 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z580,(R (R Z4568 u36 36) u100 100),Z580,Z580⟩,⟨Z1529,Z5725,Z1529,Z1529⟩,⟨(R Z2504 u110 110),Z6628,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3268 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4905 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,Z5998,Z1817,Z1817⟩,⟨(R u124 Z2682 124),(R Z6827 u92 92),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3594⟩⟩,⟨⟨⟨Z152,Z3866,Z152,Z152⟩,⟨Z1111,(R (R Z5156 u36 36) u100 100),Z1111,Z1111⟩,⟨Z2136,Z6315,Z2136,Z2136⟩,⟨(R u113 Z2947 113),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u70 Z383 70),Z4282,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u26 Z1397 26),Z5393,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6494,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3194,(R (R Z7406 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),Z4678,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5771 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),Z6667,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3319,(R (R (R Z7563 u24 24) u88 88) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R Z810 u76 76),(R Z4934 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R (R Z6116 u24 24) u88 88),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u113 Z2743 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3701,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z965,(R (R (R Z5013 u36 36) u76 76) u100 100),Z965,Z965⟩,⟨Z2024,(R Z6155 u110 110),Z2024,Z2024⟩,⟨(R u102 Z2795 102),Z7105,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4050 u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1274,(R (R Z5212 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2156,(R (R Z6379 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u63 Z3031 63),(R Z7241 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u26 Z471 26),Z4466,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1493,(R (R Z5598 u36 36) u100 100),Z1493,Z1493⟩,⟨Z2360,Z6552,Z2360,Z2360⟩,⟨(R Z3229 u110 110),(R (R (R Z7506 u24 24) u88 88) u92 92),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4774 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5839,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3454,(R (R Z7639 u92 92) u110 110),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5066,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z2060 102),(R Z6195 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2850 127),(R Z7133 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u70 Z289 70) 102),Z4142,(R u102 (R u70 Z289 70) 102),(R u102 (R u70 Z289 70) 102)⟩,⟨(R u26 Z1297 26),Z5294,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2187 u110 110),Z6408,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u124 Z3109 124),(R (R Z7289 u82 82) u110 110),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4513 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1510,(R (R Z5669 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6598,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4856,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1786 u36 36),Z5970,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3505,Z7690,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1069,(R (R Z5138 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2110,(R (R Z6238 u24 24) u88 88),Z2110,Z2110⟩,⟨(R Z2907 u88 88),(R Z7186 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4213 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1362,Z5366,Z1362,Z1362⟩,⟨Z2242,(R Z6455 u92 92),Z2242,Z2242⟩,⟨(R u127 Z3153 127),(R (R Z7339 u92 92) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,(R (R Z4578 u36 36) u100 100),Z586,Z586⟩,⟨Z1536,Z5743,Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z6635,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7549 u24 24) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4914 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1893 u38 38),Z6011,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u124 Z2691 124),(R Z6844 u110 110),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3615⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3879,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1129,Z5172,Z1129,Z1129⟩,⟨Z2140,Z6343,Z2140,Z2140⟩,⟨(R u113 Z2956 113),(R (R Z7215 u82 82) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4310,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1405 26),Z5403,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2304,Z6504,Z2304,Z2304⟩,⟨Z3199,Z7412,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4700,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5776 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),Z6679,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z7567 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1962 102),(R Z6122 u92 92),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2753,(R (R Z7082 u24 24) u88 88),Z2753,Z2753⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R (R Z5017 u36 36) u76 76) u100 100),Z970,Z970⟩,⟨Z2029,Z6164,Z2029,Z2029⟩,⟨Z2801,(R Z7112 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z239 65),(R Z4076 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1283 u90 90),Z5261,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2166,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2166,Z2166⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7255 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z481,(R (R Z4476 u36 36) u100 100),Z481,Z481⟩,⟨Z1497,(R (R Z5614 u36 36) u100 100),Z1497,Z1497⟩,⟨(R Z2369 u38 38),Z6566,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3237 63),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4781,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5849,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u82 82),(R Z6762 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3460,(R Z7646 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5081,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u102 Z2070 102),(R Z6204 u82 82),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2871,Z7146,Z2871,Z2871⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),Z4168,(R u102 (R u70 Z293 70) 102),(R u102 (R u70 Z293 70) 102)⟩,⟨(R u26 Z1302 26),(R (R Z5317 u36 36) u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2211,Z6415,Z2211,Z2211⟩,⟨(R u124 (R Z3119 u92 92) 124),(R Z7295 u92 92),(R u124 (R Z3119 u92 92) 124),(R u124 (R Z3119 u92 92) 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4538,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1514,Z5689,Z1514,Z1514⟩,⟨Z2476,Z6604,Z2476,Z2476⟩,⟨(R u127 Z3258 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4864 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1791,Z5979,Z1791,Z1791⟩,⟨Z2645,(R (R Z6804 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3538,Z7726,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1074,Z5144,Z1074,Z1074⟩,⟨Z2116,Z6275,Z2116,Z2116⟩,⟨(R Z2911 u88 88),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z349,Z4234,Z349,Z349⟩,⟨Z1382,(R (R Z5374 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2255,(R Z6467 u92 92),Z2255,Z2255⟩,⟨(R u127 Z3164 127),Z7380,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z590,(R (R Z4588 u36 36) u100 100),Z590,Z590⟩,⟨Z1546,(R (R Z5762 u36 36) u100 100),Z1546,Z1546⟩,⟨(R u113 Z2525 113),Z6647,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4920 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1899 102),Z6023,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2707 49),(R Z6880 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3619⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,⟨(R Z1154 u24 24),Z5177,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2144,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2144,Z2144⟩,⟨(R u26 Z2984 26),(R Z7224 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4330 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,Z5412,Z1447,Z1447⟩,⟨Z2339,(R Z6518 u110 110),Z2339,Z2339⟩,⟨Z3208,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R Z692 u6 6),Z4718,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1627 u24 24),(R (R Z5782 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2542 49),(R Z6691 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,(R Z7576 u92 92),Z3393,Z3393⟩⟩,⟨⟨Z887,(R Z4954 u76 76),Z887,Z887⟩,⟨(R (R u102 Z1971 102) u110 110),Z6131,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z2774 u38 38),(R (R Z7086 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z949,(R (R (R Z4981 u36 36) u76 76) u100 100),Z949,Z949⟩,⟨Z2002,Z6140,Z2002,Z2002⟩,⟨Z2783,(R (R (R Z7091 u24 24) u88 88) u110 110),Z2783,Z2783⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4000,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),Z5189,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2149,(R (R Z6362 u24 24) u88 88),Z2149,Z2149⟩,⟨(R u124 Z3002 124),(R (R Z7230 u82 82) u92 92),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4422,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R (R Z5465 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2347,Z6535,Z2347,Z2347⟩,⟨Z3218,(R (R Z7499 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u70 Z702 70),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5819,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2547 49),(R Z6731 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,Z7587,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3742,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z979,(R Z5043 u76 76),Z979,Z979⟩,⟨Z2050,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2050,Z2050⟩,⟨(R u127 Z2834 127),Z7120,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),(R Z4100 u76 76),(R u102 (R u70 Z282 70) 102),(R u102 (R u70 Z282 70) 102)⟩,⟨(R u26 Z1290 26),(R (R Z5273 u36 36) u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2177,(R (R Z6395 u24 24) u88 88),Z2177,Z2177⟩,⟨(R u127 Z3061 127),(R Z7273 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4494,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1503,(R (R Z5653 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6575,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7515 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4810,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1736 u36 36),Z5863,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),Z6776,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z7672 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3793,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1027,Z5099,Z1027,Z1027⟩,⟨Z2083,(R Z6215 u82 82),Z2083,Z2083⟩,⟨(R Z2884 u24 24),Z7162,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z4178,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1307 26),Z5352,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2230,Z6431,Z2230,Z2230⟩,⟨Z3124,(R (R Z7315 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z573,(R (R Z4562 u36 36) u100 100),Z573,Z573⟩,⟨(R u26 Z1519 26),(R (R Z5713 u36 36) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R Z2501 u110 110),Z6619,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3264,(R (R Z7538 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z755 79),Z4888,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1813 u100 100),Z5991,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6824 u92 92),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3589,Z7836,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z139,Z3848,Z139,Z139⟩,⟨Z1085,(R (R Z5152 u36 36) u100 100),Z1085,Z1085⟩,⟨Z2133,Z6298,Z2133,Z2133⟩,⟨(R u113 Z2940 113),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4270,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1393,(R (R Z5379 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u124 Z2271 124),(R Z6488 u92 92),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3183,(R (R Z7403 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z634 15),Z4652,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1551 u90 90),(R (R Z5768 u36 36) u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2530 113),Z6656,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3300 127),(R (R Z7560 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4930 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,Z6111,Z1923,Z1923⟩,⟨(R u113 Z2733 113),(R (R Z7049 u82 82) u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z953,(R Z5005 u76 76),Z953,Z953⟩,⟨Z2016,Z6148,Z2016,Z2016⟩,⟨Z2792,Z7096,Z2792,Z2792⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4028,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u26 Z1236 26),(R (R Z5198 u36 36) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2153,(R (R Z6373 u24 24) u88 88),Z2153,Z2153⟩,⟨(R Z3016 u90 90),(R (R (R Z7234 u82 82) u92 92) u110 110),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z455,Z4440,Z455,Z455⟩,⟨Z1482,(R (R Z5470 u36 36) u100 100),Z1482,Z1482⟩,⟨Z2354,Z6547,Z2354,Z2354⟩,⟨(R Z3226 u110 110),(R (R (R Z7503 u24 24) u88 88) u92 92),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z709,(R (R Z4758 u36 36) u100 100),Z709,Z709⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5831,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z6747,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R Z7636 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,(R Z5051 u76 76),Z986,Z986⟩,⟨(R Z2054 u38 38),(R (R Z6186 u82 82) u92 92),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u127 Z2846 127),Z7127,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z4126,(R u102 (R u70 Z286 70) 102),(R u102 (R u70 Z286 70) 102)⟩,⟨(R u26 Z1294 26),Z5288,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R Z2184 u110 110),(R Z6402 u92 92),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u124 Z3100 124),(R (R Z7279 u82 82) u110 110),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z512,Z4502,Z512,Z512⟩,⟨(R u26 Z1507 26),Z5662,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6591,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4852,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1762 u100 100),Z5959,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2623 113),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3495,(R (R Z7682 u92 92) u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1058,(R (R Z5128 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2107,(R Z6227 u82 82),Z2107,Z2107⟩,⟨Z2896,Z7171,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z334 79),Z4202,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1355,Z5359,Z1355,Z1355⟩,⟨Z2238,Z6448,Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z581,(R (R Z4572 u36 36) u100 100),Z581,Z581⟩,⟨Z1530,Z5733,Z1530,Z1530⟩,⟨Z2505,Z6630,Z2505,Z2505⟩,⟨(R u63 Z3272 63),(R (R Z7546 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4906 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5999,Z1871,Z1871⟩,⟨(R u124 Z2684 124),(R Z6828 u92 92),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3595⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨(R u70 Z1112 70),Z5165,(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨Z2137,Z6320,Z2137,Z2137⟩,⟨(R u113 Z2952 113),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u70 Z390 70),Z4294,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1399,Z5398,Z1399,Z1399⟩,⟨Z2295,Z6495,Z2295,Z2295⟩,⟨Z3195,(R (R (R Z7407 u24 24) u88 88) u110 110),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),Z4680,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5773 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),Z6668,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3320,(R (R Z7564 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4939 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1956 102),Z6118,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2744 113),(R Z7064 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R (R (R Z5014 u36 36) u76 76) u100 100),Z966,Z966⟩,⟨Z2025,Z6159,Z2025,Z2025⟩,⟨(R u102 Z2796 102),(R Z7107 u92 92),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4058 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1277,(R (R Z5237 u36 36) u100 100),Z1277,Z1277⟩,⟨Z2162,(R (R Z6382 u24 24) u88 88),Z2162,Z2162⟩,⟨(R u63 Z3036 63),(R Z7243 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z472,Z4468,Z472,Z472⟩,⟨Z1494,(R (R Z5610 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2361,(R Z6555 u110 110),Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4776,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5843,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R Z6753 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3455,(R Z7640 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5070,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2064,(R Z6196 u82 82),Z2064,Z2064⟩,⟨(R u127 Z2852 127),Z7136,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 Z290 70),Z4146,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u26 Z1298 26),Z5295,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2188 u110 110),Z6410,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u124 Z3111 124),(R Z7291 u82 82),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4514 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u26 Z1511 26),(R (R Z5671 u36 36) u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,⟨(R u127 Z3255 127),(R (R Z7526 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4860 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),(R (R Z5974 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6801 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7715,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1070,Z5140,Z1070,Z1070⟩,⟨Z2112,Z6255,Z2112,Z2112⟩,⟨(R Z2908 u88 88),(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4214 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,Z5368,Z1364,Z1364⟩,⟨Z2243,(R Z6459 u92 92),Z2243,Z2243⟩,⟨(R u127 Z3154 127),(R Z7341 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z587,(R (R Z4580 u36 36) u100 100),Z587,Z587⟩,⟨Z1540,Z5746,Z1540,Z1540⟩,⟨(R u49 Z2515 49),(R Z6638 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),(R (R Z7550 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4916 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1894 u38 38),(R Z6015 u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2696 u100 100),Z6866,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3616⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3880,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1141,Z5173,Z1141,Z1141⟩,⟨Z2141,Z6348,Z2141,Z2141⟩,⟨(R u113 Z2958 113),(R Z7216 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4320,Z406,Z406⟩,⟨(R u26 Z1406 26),Z5404,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2318,Z6508,Z2318,Z2318⟩,⟨Z3200,(R Z7423 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4706,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5778 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),Z6683,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R Z7568 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4945 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 (R u70 Z1963 70) 102),(R Z6123 u92 92),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨Z2755,(R (R (R Z7083 u24 24) u88 88) u92 92),Z2755,Z2755⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R (R (R Z5018 u36 36) u76 76) u100 100),Z972,Z972⟩,⟨Z2030,Z6168,Z2030,Z2030⟩,⟨Z2806,(R Z7113 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u70 Z275 70),(R Z4078 u76 76),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1285 u90 90),(R (R Z5269 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2170,(R (R Z6390 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7256 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z492,Z4482,Z492,Z492⟩,⟨Z1499,(R (R Z5616 u36 36) u100 100),Z1499,Z1499⟩,⟨(R Z2370 u38 38),Z6568,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3238 63),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4789 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,⟨Z2594,(R Z6763 u82 82),Z2594,Z2594⟩,⟨Z3462,(R Z7647 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3765,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5087,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z2071 102),(R Z6207 u82 82),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2880,Z7152,Z2880,Z2880⟩⟩,⟨⟨(R u70 Z294 70),Z4170,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨(R u26 Z1303 26),Z5340,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2217,Z6420,Z2217,Z2217⟩,⟨(R u124 (R Z3120 u92 92) 124),Z7296,(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4542,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1515,(R (R Z5709 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2477,Z6608,Z2477,Z2477⟩,⟨(R u127 Z3259 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4865 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z5982 u92 92),Z1808,Z1808⟩,⟨Z2647,(R (R Z6805 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3539,Z7754,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,Z5145,Z1075,Z1075⟩,⟨Z2119,Z6283,Z2119,Z2119⟩,⟨(R u49 Z2920 49),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z4250,Z353,Z353⟩,⟨(R Z1388 u92 92),(R (R Z5375 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z6472 u92 92),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 Z3165 127),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z591,Z4628,Z591,Z591⟩,⟨(R Z1547 u90 90),(R (R Z5763 u36 36) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2526 113),Z6648,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7555 u24 24) u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4921 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1900 102),Z6026,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3620⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3980,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1167,Z5179,Z1167,Z1167⟩,⟨Z2145,(R (R (R Z6355 u24 24) u88 88) u92 92),Z2145,Z2145⟩,⟨(R Z2986 u60 60),(R Z7225 u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4331 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,Z5414,Z1452,Z1452⟩,⟨(R Z2342 u110 110),(R Z6519 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3210,(R (R Z7490 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨Z694,Z4720,Z694,Z694⟩,⟨(R Z1628 u24 24),(R (R Z5783 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2543 49),(R Z6695 u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3394,(R Z7577 u92 92),Z3394,Z3394⟩⟩,⟨⟨Z917,(R (R (R Z4956 u36 36) u76 76) u100 100),Z917,Z917⟩,⟨Z1977,Z6132,Z1977,Z1977⟩,⟨(R Z2776 u38 38),(R (R Z7087 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,(R Z4984 u76 76),Z950,Z950⟩,⟨Z2004,Z6143,Z2004,Z2004⟩,⟨(R u102 Z2787 102),(R (R Z7092 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4002,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),Z5195,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2150,(R (R Z6363 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u124 Z3003 124),(R (R Z7231 u82 82) u92 92),(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4424,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1478,(R (R Z5466 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2349,Z6539,Z2349,Z2349⟩,⟨Z3221,(R (R Z7500 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨Z703,(R Z4744 u76 76),Z703,Z703⟩,⟨(R (R Z1654 u88 88) u92 92),Z5822,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2548 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,Z7617,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3743,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,(R Z5046 u76 76),Z980,Z980⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z6180 u24 24) u82 82) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z7121,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 (R u70 Z283 70) 102),(R Z4108 u76 76),(R u102 (R u70 Z283 70) 102),(R u102 (R u70 Z283 70) 102)⟩,⟨(R u26 Z1291 26),(R (R Z5274 u36 36) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2178,(R (R Z6398 u24 24) u88 88),Z2178,Z2178⟩,⟨(R u127 Z3062 127),(R (R Z7274 u82 82) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4496,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1504,Z5656,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6579,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4828 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1737 u38 38),Z5865,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2610 49),Z6777,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R Z7673 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1048,Z5101,Z1048,Z1048⟩,⟨Z2084,(R Z6216 u82 82),Z2084,Z2084⟩,⟨(R Z2885 u24 24),Z7166,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z4186,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1308 26),(R (R Z5353 u36 36) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2231,Z6438,Z2231,Z2231⟩,⟨(R u63 Z3125 63),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z574,(R (R Z4563 u36 36) u100 100),Z574,Z574⟩,⟨Z1520,(R (R Z5714 u36 36) u100 100),Z1520,Z1520⟩,⟨(R Z2502 u110 110),Z6623,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u63 Z3266 63),(R (R Z7541 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4897,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1814 u100 100),Z5994,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u124 Z2678 124),(R (R Z6825 u92 92) u110 110),(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1094,(R (R Z5153 u36 36) u100 100),Z1094,Z1094⟩,⟨Z2134,Z6307,Z2134,Z2134⟩,⟨(R u113 Z2943 113),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R (R Z4274 u36 36) u100 100),(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨(R u26 Z1395 26),(R (R Z5381 u36 36) u100 100),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u124 Z2274 124),(R Z6490 u92 92),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3186,(R (R Z7404 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z645 79),Z4660,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1552 u90 90),(R (R Z5769 u36 36) u100 100),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2531 113),(R Z6659 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R (R (R Z7561 u24 24) u88 88) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z793 79),(R Z4931 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1951 102),(R (R Z6114 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2738 113),(R Z7050 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R Z5007 u76 76),Z961,Z961⟩,⟨Z2019,Z6151,Z2019,Z2019⟩,⟨(R u102 Z2793 102),Z7100,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4032,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u26 Z1238 26),Z5204,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2154,(R (R Z6375 u24 24) u88 88),Z2154,Z2154⟩,⟨Z3018,(R (R Z7236 u82 82) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z459,Z4450,Z459,Z459⟩,⟨Z1483,(R (R Z5472 u36 36) u100 100),Z1483,Z1483⟩,⟨Z2355,Z6548,Z2355,Z2355⟩,⟨(R Z3227 u110 110),(R (R (R Z7504 u24 24) u88 88) u92 92),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u70 Z711 70),Z4761,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5834,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,(R Z7637 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z990,(R Z5053 u76 76),Z990,Z990⟩,⟨(R u102 Z2058 102),(R (R Z6187 u82 82) u92 92),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2847 127),Z7131,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 Z287 70),Z4138,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u26 Z1295 26),Z5289,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2185 u110 110),(R Z6404 u92 92),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u124 Z3105 124),(R Z7284 u82 82),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4510,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1508,(R (R Z5665 u36 36) u100 100),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6594,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4854,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z5962 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3496,(R (R Z7683 u92 92) u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,Z5131,Z1063,Z1063⟩,⟨Z2108,(R Z6228 u82 82),Z2108,Z2108⟩,⟨Z2897,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z335 79),Z4206,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1356,Z5362,Z1356,Z1356⟩,⟨Z2240,(R Z6450 u92 92),Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R Z7332 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z582,(R (R Z4574 u36 36) u100 100),Z582,Z582⟩,⟨Z1534,Z5734,Z1534,Z1534⟩,⟨(R u49 Z2509 49),Z6631,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R (R Z7547 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4910 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1886,Z6002,Z1886,Z1886⟩,⟨Z2686,Z6832,Z2686,Z2686⟩,Z3613⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3874,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u70 Z1122 70),Z5167,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z2138,(R Z6335 u110 110),Z2138,Z2138⟩,⟨(R u113 Z2953 113),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u70 Z392 70),Z4298,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1400,Z5399,Z1400,Z1400⟩,⟨Z2300,Z6496,Z2300,Z2300⟩,⟨Z3196,(R (R Z7408 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),Z4694,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5774 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),Z6672,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,(R (R Z7565 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4940 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z6119,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u113 Z2745 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,(R (R (R Z5015 u36 36) u76 76) u100 100),Z967,Z967⟩,⟨Z2027,Z6162,Z2027,Z2027⟩,⟨(R u102 Z2798 102),(R Z7108 u92 92),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4060 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,(R (R Z5248 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2164,(R (R Z6383 u24 24) u88 88),Z2164,Z2164⟩,⟨(R u63 Z3037 63),(R Z7245 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4470,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1495,(R (R Z5611 u36 36) u100 100),Z1495,Z1495⟩,⟨Z2364,Z6559,Z2364,Z2364⟩,⟨(R u63 Z3234 63),(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4777,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5844,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6757 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,(R Z7642 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5077,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2065,(R Z6199 u82 82),Z2065,Z2065⟩,⟨Z2855,Z7139,Z2855,Z2855⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R (R Z4150 u36 36) u100 100),(R u102 (R u70 Z291 70) 102),(R u102 (R u70 Z291 70) 102)⟩,⟨(R u26 Z1299 26),Z5299,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2189,Z6411,Z2189,Z2189⟩,⟨(R u124 Z3114 124),(R Z7292 u82 82),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4516 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1512 26),Z5680,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2465,Z6602,Z2465,Z2465⟩,⟨(R u127 Z3256 127),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4861 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),(R (R Z5975 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3524,Z7717,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3826,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1071,Z5141,Z1071,Z1071⟩,⟨Z2113,Z6263,Z2113,Z2113⟩,⟨(R Z2909 u88 88),(R Z7195 u82 82),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4215 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,Z5369,Z1366,Z1366⟩,⟨Z2246,(R Z6460 u92 92),Z2246,Z2246⟩,⟨(R u127 Z3162 127),Z7346,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z588,(R (R Z4585 u36 36) u100 100),Z588,Z588⟩,⟨Z1541,Z5751,Z1541,Z1541⟩,⟨(R u49 Z2518 49),(R Z6639 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R (R Z7551 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4917 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1896 u38 38),Z6019,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2700,(R Z6870 u110 110),Z2700,Z2700⟩,Z3617⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3881,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1142,Z5174,Z1142,Z1142⟩,⟨Z2142,(R (R Z6350 u24 24) u88 88),Z2142,Z2142⟩,⟨Z2961,(R Z7220 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z4324,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1408 26),Z5408,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨Z2319,Z6512,Z2319,Z2319⟩,⟨Z3201,(R Z7440 u110 110),Z3201,Z3201⟩⟩,⟨⟨Z669,Z4708,Z669,Z669⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5779 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),Z6684,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z7571 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4948 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 (R u70 Z1966 70) 102),(R Z6124 u92 92),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨Z2764,(R (R Z7084 u24 24) u88 88),Z2764,Z2764⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R (R (R Z5020 u36 36) u76 76) u100 100),Z973,Z973⟩,⟨Z2038,(R Z6171 u82 82),Z2038,Z2038⟩,⟨(R u63 Z2814 63),(R (R Z7114 u92 92) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u70 Z276 70),(R (R (R Z4082 u36 36) u76 76) u100 100),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1286 u90 90),(R (R Z5270 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2171,(R (R Z6391 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7258 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z503,Z4484,Z503,Z503⟩,⟨Z1500,Z5632,Z1500,Z1500⟩,⟨(R Z2372 u38 38),Z6570,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3239 63),(R (R Z7512 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4792,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5856,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2595 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,(R (R Z7648 u92 92) u110 110),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5091,Z1023,Z1023⟩,⟨(R u102 Z2072 102),(R Z6208 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2881 u24 24),Z7157,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z300,Z4172,Z300,Z300⟩,⟨(R u26 Z1304 26),Z5347,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2218,Z6422,Z2218,Z2218⟩,⟨(R u124 (R Z3121 u92 92) 124),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u124 (R Z3121 u92 92) 124),(R u124 (R Z3121 u92 92) 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4550,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,(R (R Z5710 u36 36) u100 100),Z1516,Z1516⟩,⟨Z2478,Z6611,Z2478,Z2478⟩,⟨(R u127 Z3260 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4867 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,(R Z5983 u92 92),Z1809,Z1809⟩,⟨(R Z2670 u36 36),Z6817,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3540,Z7758,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,Z5147,Z1076,Z1076⟩,⟨Z2121,Z6287,Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4252,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R Z1389 u92 92),(R (R Z5376 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2264 u36 36),(R Z6475 u92 92),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u127 Z3166 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z618,Z4634,Z618,Z618⟩,⟨(R Z1548 u90 90),(R (R Z5764 u36 36) u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2527 113),Z6650,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7556 u24 24) u88 88),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4926 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1906 102),(R Z6102 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2727 113),(R (R Z7041 u82 82) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3982,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1168,Z5183,Z1168,Z1168⟩,⟨Z2146,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2146,Z2146⟩,⟨(R u124 Z2992 124),(R Z7226 u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4332 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1464,(R (R Z5444 u36 36) u100 100),Z1464,Z1464⟩,⟨(R Z2343 u110 110),Z6526,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3212,(R (R Z7491 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R Z695 u6 6),(R Z4733 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1629,(R (R Z5785 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u49 Z2544 49),Z6703,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,Z7578,Z3395,Z3395⟩⟩,⟨⟨Z922,(R Z4962 u76 76),Z922,Z922⟩,⟨Z1978,Z6135,Z1978,Z1978⟩,⟨(R Z2778 u38 38),(R (R Z7088 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z951,(R Z4995 u76 76),Z951,Z951⟩,⟨Z2010,Z6144,Z2010,Z2010⟩,⟨(R u102 Z2789 102),(R (R Z7093 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z194,(R (R Z4012 u36 36) u100 100),Z194,Z194⟩,⟨Z1181,Z5196,Z1181,Z1181⟩,⟨Z2151,(R (R Z6367 u24 24) u88 88),Z2151,Z2151⟩,⟨(R u124 Z3005 124),(R (R Z7232 u82 82) u92 92),(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4426,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1479,(R (R Z5468 u36 36) u100 100),Z1479,Z1479⟩,⟨Z2351,Z6543,Z2351,Z2351⟩,⟨(R Z3224 u110 110),(R (R (R Z7501 u24 24) u88 88) u92 92),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4747 u76 76),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1656 u88 88),Z5824,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2549 49),Z6735,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,Z7631,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R Z5047 u76 76),Z984,Z984⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6182 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),Z7122,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4120 u76 76),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u26 Z1292 26),(R (R Z5276 u36 36) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2182,(R (R Z6399 u24 24) u88 88),Z2182,Z2182⟩,⟨(R u127 Z3063 127),(R Z7275 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4498,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1505 26),Z5658,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6583,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4842,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1755 102),Z5943,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2621 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,(R Z7677 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3799,Z88,Z88⟩,⟨Z1051,Z5120,Z1051,Z1051⟩,⟨Z2104,(R (R Z6219 u82 82) u110 110),Z2104,Z2104⟩,⟨Z2886,(R Z7167 u110 110),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),Z4188,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,Z5356,Z1341,Z1341⟩,⟨Z2236,Z6439,Z2236,Z2236⟩,⟨(R u63 Z3127 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z579,(R (R Z4564 u36 36) u100 100),Z579,Z579⟩,⟨Z1528,(R (R Z5716 u36 36) u100 100),Z1528,Z1528⟩,⟨(R Z2503 u110 110),Z6624,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u63 Z3267 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z758,(R Z4904 u76 76),Z758,Z758⟩,⟨(R Z1815 u100 100),Z5995,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2680,(R Z6826 u92 92),Z2680,Z2680⟩,Z3593⟩⟩,⟨⟨⟨Z146,Z3861,Z146,Z146⟩,⟨(R u70 Z1110 70),(R (R Z5154 u36 36) u100 100),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z2135,Z6314,Z2135,Z2135⟩,⟨(R u113 Z2946 113),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4276 u36 36) u100 100),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u26 Z1396 26),Z5390,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u124 Z2280 124),(R Z6492 u92 92),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3189,(R (R Z7405 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z647 79),Z4672,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5770 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),Z6663,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R (R (R Z7562 u24 24) u88 88) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z794 79),(R Z4933 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1953 102),(R (R Z6115 u24 24) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2739 113),(R Z7051 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R Z5008 u76 76),Z964,Z964⟩,⟨Z2022,Z6152,Z2022,Z2022⟩,⟨Z2794,Z7104,Z2794,Z2794⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4048,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1273,Z5207,Z1273,Z1273⟩,⟨Z2155,(R (R Z6376 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u63 Z3030 63),(R (R Z7237 u82 82) u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u26 Z469 26),Z4456,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1491,Z5503,Z1491,Z1491⟩,⟨Z2358,Z6551,Z2358,Z2358⟩,⟨(R Z3228 u110 110),(R (R (R Z7505 u24 24) u88 88) u92 92),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u70 Z714 70),Z4764,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5838,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R Z6751 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,(R Z7638 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,(R (R Z5063 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u102 Z2059 102),(R Z6194 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2849 127),Z7132,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z4140,(R u102 (R u70 Z288 70) 102),(R u102 (R u70 Z288 70) 102)⟩,⟨(R u26 Z1296 26),Z5292,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2186,Z6406,Z2186,Z2186⟩,⟨(R u124 Z3108 124),(R Z7286 u82 82),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4512,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1509,(R (R Z5668 u36 36) u100 100),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6595,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4855,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1782,(R Z5963 u82 82),Z1782,Z1782⟩,⟨(R u113 Z2632 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R (R Z7684 u92 92) u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3814,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,Z5137,Z1064,Z1064⟩,⟨Z2109,(R Z6232 u82 82),Z2109,Z2109⟩,⟨Z2906,(R Z7181 u82 82),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z340 79),Z4210,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1357,(R (R Z5363 u36 36) u100 100),Z1357,Z1357⟩,⟨Z2241,(R Z6454 u92 92),Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7338 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z585,(R (R Z4576 u36 36) u100 100),Z585,Z585⟩,⟨Z1535,Z5737,Z1535,Z1535⟩,⟨(R u49 Z2510 49),Z6632,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7548 u24 24) u88 88) u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),Z6003,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u124 Z2688 124),Z6836,(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3614⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3875,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5168,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2139,Z6339,Z2139,Z2139⟩,⟨(R u113 Z2955 113),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u70 Z394 70),Z4302,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1402,Z5402,Z1402,Z1402⟩,⟨Z2303,Z6499,Z2303,Z2303⟩,⟨Z3197,(R (R Z7409 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z658 79),Z4696,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5775 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6675 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R (R Z7566 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4941 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z6120,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2750,(R Z7078 u110 110),Z2750,Z2750⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R (R Z5016 u36 36) u76 76) u100 100),Z969,Z969⟩,⟨Z2028,Z6163,Z2028,Z2028⟩,⟨(R u102 Z2799 102),(R Z7111 u92 92),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4070 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1282 u90 90),(R (R Z5258 u36 36) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2165,(R (R (R Z6387 u24 24) u88 88) u110 110),Z2165,Z2165⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7247 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4474 u36 36) u100 100),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1496,(R (R Z5613 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2367,Z6563,Z2367,Z2367⟩,⟨(R u63 Z3235 63),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4780,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5846,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6759 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R Z7643 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1020 u82 82) u92 92),(R (R Z5078 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2066,(R Z6203 u82 82),Z2066,Z2066⟩,⟨Z2859,(R Z7141 u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),(R (R Z4152 u36 36) u100 100),(R u102 (R u70 Z292 70) 102),(R u102 (R u70 Z292 70) 102)⟩,⟨(R u26 Z1301 26),Z5307,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2191,Z6414,Z2191,Z2191⟩,⟨(R u124 Z3118 124),(R (R Z7293 u24 24) u88 88),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4534,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1513 26),Z5683,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2475,Z6603,Z2475,Z2475⟩,⟨(R u127 Z3257 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4863 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),Z5978,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7723 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3827,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1072,Z5143,Z1072,Z1072⟩,⟨Z2115,Z6267,Z2115,Z2115⟩,⟨(R Z2910 u88 88),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4216 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,Z5372,Z1381,Z1381⟩,⟨Z2249,(R Z6466 u92 92),Z2249,Z2249⟩,⟨(R u127 Z3163 127),(R Z7349 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z589,(R (R Z4587 u36 36) u100 100),Z589,Z589⟩,⟨Z1542,(R (R Z5761 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u49 Z2524 49),Z6643,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3294 127),(R (R Z7552 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4918 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,Z6022,Z1897,Z1897⟩,⟨(R u49 Z2706 49),Z6875,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3618⟩⟩,⟨⟨⟨Z173,Z3885,Z173,Z173⟩,⟨(R Z1153 u24 24),Z5175,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2143,(R (R (R Z6353 u24 24) u88 88) u92 92),Z2143,Z2143⟩,⟨Z2965,(R (R Z7223 u82 82) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4329 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1411,Z5411,Z1411,Z1411⟩,⟨Z2338,Z6515,Z2338,Z2338⟩,⟨Z3203,Z7442,Z3203,Z3203⟩⟩,⟨⟨Z671,Z4712,Z671,Z671⟩,⟨Z1606,(R (R Z5780 u36 36) u100 100),Z1606,Z1606⟩,⟨Z2541,Z6688,Z2541,Z2541⟩,⟨Z3392,(R (R Z7574 u92 92) u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u26 Z875 26),(R Z4951 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z6130,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨Z2768,(R (R Z7085 u24 24) u88 88),Z2768,Z2768⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R Z5037 u76 76),Z974,Z974⟩,⟨Z2039,(R Z6176 u82 82),Z2039,Z2039⟩,⟨(R u63 Z2815 63),(R Z7116 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u102 (R u70 Z277 70) 102),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1287,(R (R Z5271 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2172,(R (R Z6392 u24 24) u88 88),Z2172,Z2172⟩,⟨(R u127 Z3056 127),(R Z7265 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4486,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1501 26),Z5634,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2374 u38 38),Z6571,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3241 63),(R (R Z7513 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4795,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5857,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2596 49),(R Z6767 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3464,(R Z7651 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R (R Z5092 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2076,(R Z6211 u82 82),Z2076,Z2076⟩,⟨(R Z2882 u24 24),Z7158,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z4174,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1305 26),Z5348,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2223,Z6423,Z2223,Z2223⟩,⟨(R u124 (R Z3122 u92 92) 124),(R (R Z7309 u24 24) u88 88),(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4560 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1517 26),(R (R Z5711 u36 36) u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2479,Z6612,Z2479,Z2479⟩,⟨(R u127 Z3261 127),(R (R Z7534 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4884,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1810,Z5987,Z1810,Z1810⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z6818 u92 92),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3542,Z7762,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1081,(R (R Z5149 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2130,(R (R Z6294 u24 24) u88 88),Z2130,Z2130⟩,⟨(R u49 Z2930 49),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z4262,(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨(R Z1390 u92 92),(R (R Z5377 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2268 u36 36) u60 60),(R Z6482 u92 92),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3175,(R (R Z7401 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4636,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1549 u90 90),(R (R Z5765 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2528 113),Z6652,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3298 127),(R (R (R Z7557 u24 24) u88 88) u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,(R Z6103 u82 82),Z1911,Z1911⟩,⟨(R u113 Z2731 113),(R Z7046 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3633⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3986,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1176 u88 88),Z5186,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2147,(R (R Z6358 u24 24) u88 88),Z2147,Z2147⟩,⟨(R u124 Z2994 124),(R (R Z7227 u82 82) u92 92),(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4348,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,(R (R Z5454 u36 36) u100 100),Z1465,Z1465⟩,⟨(R Z2344 u110 110),Z6527,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3214,(R (R Z7494 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R Z696 u6 6),(R Z4734 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1630 u24 24),(R (R Z5787 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2545 49),Z6706,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,Z7581,Z3397,Z3397⟩⟩,⟨⟨Z941,(R Z4963 u76 76),Z941,Z941⟩,⟨Z1984,Z6136,Z1984,Z1984⟩,⟨Z2781,(R (R Z7089 u24 24) u88 88),Z2781,Z2781⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28084 ok28084)
