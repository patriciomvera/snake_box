import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s23235 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864780749122306076) (lf 90117) (lf 90117)) (node (lf 1433745) (lf 138546787287080) (lf 1433745) (lf 1433745)) (node (lf 102158438020455122562727954) (lf 103363220307976) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955258445145505848) (lf 972885278900027460) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11476885643) (lf 963877535123947578) (lf 11476885643) (lf 11476885643)) (node (lf 9076653869361651826838) (lf 8855401025763917086774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 11945787412) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 2056439)) (node (node (lf 5838921751) (lf 1135043456478969976) (lf 5838921751) (lf 5838921751)) (node (lf 12685058205) (lf 16912449620) (lf 12685058205) (lf 12685058205)) (node (lf 7047274567) (lf 127554758180906) (lf 7047274567) (lf 7047274567)) (lf 3309867)) (node (node (lf 1269903) (lf 9297996768450533867548) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 108858027065364) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194345) (lf 6936804525309719674918) (lf 16175194345) (lf 16175194345)) (lf 3440987))) (node (node (node (lf 1204363) (lf 102265520603176) (lf 1204363) (lf 1204363)) (node (lf 102816485367955) (lf 9298086850338686091310) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076869) (lf 8117450172732132589576) (lf 51133264076869) (lf 51133264076869)) (node (lf 9187586568371679461560) (lf 8560262143176444936274) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9731940485) (lf 13691543628) (lf 9731940485) (lf 9731940485)) (node (lf 16711622839) (lf 9298086856935755857978) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 1098971775351734292) (lf 14832853149) (lf 14832853149)) (lf 2105597)) (node (node (lf 118759605059720) (lf 102264245534736) (lf 118759605059720) (lf 118759605059720)) (node (lf 11806492703664705601592) (lf 1117004865827668044) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642281) (lf 115461069619256) (lf 66528037642281) (lf 66528037642281)) (lf 3440955)) (node (node (lf 1368103) (lf 927827290783072284) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 13154902084) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 7305757431078695960632) (lf 2007157) (lf 2007157)) (lf 3195245))) (node (node (node (lf 107761535877253) (lf 1080971124630487086) (lf 107761535877253) (lf 107761535877253)) (node (lf 33538930286613) (lf 117659824472116) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415315) (lf 107761535320076) (lf 135804250415315) (lf 135804250415315)) (lf 9298289549712696230074)) (node (node (lf 13892706439) (lf 112155823800355) (lf 13892706439) (lf 13892706439)) (node (lf 7010609527555859234970) (lf 7896125303430559924288) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942181) (lf 945866977925742612) (lf 942181) (lf 942181)) (lf 3318163)) (node (node (lf 1286173) (lf 9150512881256066826256) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 9150666037728258162766) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 115461874925636) (lf 16040943819) (lf 16040943819)) (lf 3342661)) (node (node (lf 1400875) (lf 12080021544) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 16375513183) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905641205941) (lf 1044936275868319800) (lf 136905641205941) (lf 136905641205941)) (lf 3506553))) (node (node (node (lf 1122313) (lf 12215148598) (lf 1122313) (lf 1122313)) (node (lf 31339772796967) (lf 864791189650931766) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 882782500026875916) (lf 16711885015) (lf 16711885015)) (lf 1153060609606779068)) (node (node (lf 12013723795) (lf 131948912214051) (lf 12013723795) (lf 12013723795)) (node (lf 11658900736126696767540) (lf 13690896460) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1925283) (lf 103365233573926) (lf 1925283) (lf 1925283)) (lf 3195157)) (node (node (lf 121508719730829) (lf 95667980976156) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027736550504854511682) (lf 1564767) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449927727) (lf 134153975529546) (lf 7449927727) (lf 7449927727)) (lf 3162451)) (node (node (lf 12617859212) (lf 105558753935400) (lf 12617859212) (lf 12617859212)) (node (lf 130855776895118) (lf 990910671653404760) (lf 130855776895118) (lf 130855776895118)) (node (lf 16712130743) (lf 9002983988851651575868) (lf 16712130743) (lf 16712130743)) (lf 734172510832263184)))) (node (node (node (node (lf 155655) (lf 927831143905607708) (lf 155655) (lf 155655)) (node (lf 1974465) (lf 810743596075876398) (lf 1974465) (lf 1974465)) (node (lf 1089988771729391762) (lf 115457848393736) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775456473) (lf 9003002007648207601732) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1155085) (lf 1135009371618508858) (lf 1155085) (lf 1155085)) (node (lf 31339772813353) (lf 8855301948771138011194) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294557) (lf 13288128532) (lf 51133398294557) (lf 51133398294557)) (lf 2023615)) (node (node (lf 1761431) (lf 85771570872336) (lf 1761431) (lf 1761431)) (node (lf 9298023808194401697948) (lf 138552827412566) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16577798375) (lf 103366038880306) (lf 16577798375) (lf 16577798375)) (lf 3457327)) (node (node (lf 1564815) (lf 9150449837458353291292) (lf 1564815) (lf 1564815)) (node (lf 8634058124478226456770) (lf 120952655151124) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679251) (lf 9002893904764476096550) (lf 7852679251) (lf 7852679251)) (lf 3318163))) (node (node (node (lf 1597587) (lf 10939433000) (lf 1597587) (lf 1597587)) (node (lf 6863008549520194945170) (lf 819754093865517108) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 8117513223126915891208) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615707) (lf 990907373990936658) (lf 8389615707) (lf 8389615707))) (node (node (lf 13758472325) (lf 688163) (lf 13758472325) (lf 13758472325)) (node (lf 1116998273120780468) (lf 9150666026733141884986) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16980353181) (lf 1044936275599491092) (lf 16980353181) (lf 16980353181)) (lf 17249018049)) (node (node (lf 6107144219) (lf 7527136352371890192400) (lf 6107144219) (lf 6107144219)) (node (lf 12953559225) (lf 9150548943038434689100) (lf 12953559225) (lf 12953559225)) (node (lf 136905372803303) (lf 12348915768) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 1035927981531652258) (lf 1116978477548601372) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6241755205) (lf 13556768842) (lf 6241755205) (lf 6241755205)) (node (lf 68727597867061) (lf 846777892263657528) (lf 68727597867061) (lf 68727597867061)) (lf 3342701))) (node (node (node (lf 2617434119) (lf 878304193998700596) (lf 2617434119) (lf 2617434119)) (node (lf 11363716799950966136882) (lf 138550545711156) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804116164807) (lf 127552744914956) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658419804)) (node (node (lf 1140973581) (lf 1080976073842098252) (lf 1140973581) (lf 1140973581)) (node (lf 9224227823600260169882) (lf 927847081992372288) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 1044950569250865172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 33537319477269) (lf 8855401004873196158992) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953940565911115702338) (lf 1117010363385823316) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15772246187) (lf 13154222148) (lf 15772246187) (lf 15772246187)) (lf 3260743)) (node (node (lf 10994736874783047434250) (lf 864791188308672552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 112713499443340) (lf 945863680263340100) (lf 112713499443340) (lf 112713499443340)) (node (lf 1135043461982863540) (lf 7748515319844572790844) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3375485))) (node (node (node (lf 9731907719) (lf 107214598209590) (lf 9731907719) (lf 9731907719)) (node (lf 93696104730989123407855654) (lf 12214501430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 8117477196528920117260) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056887)) (node (node (lf 14161436819) (lf 138549404860500) (lf 14161436819) (lf 14161436819)) (node (lf 106115557187741) (lf 136353133035596) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 115459861659686) (lf 1876069) (lf 1876069)) (lf 3375389)) (node (node (lf 990895282651873420) (lf 810733700471226396) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 127008023109831) (lf 12818907144) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194319) (lf 14093746258) (lf 16175194319) (lf 16175194319)) (lf 3342675)) (node (node (lf 11142328850567594852366) (lf 13825065000) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302231057) (lf 127550597431391) (lf 5302231057) (lf 5302231057)) (node (lf 16577781943) (lf 7748542345840383574084) (lf 16577781943) (lf 16577781943)) (lf 878307490117713936)))) (node (node (node (node (lf 1138821) (lf 963877533110681628) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 102266258800686) (lf 1466419) (lf 1466419)) (node (lf 64327403610195) (lf 9127690248) (lf 64327403610195) (lf 64327403610195)) (node (lf 136905641238745) (lf 7748542346939895201862) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 9887797112474236461066) (lf 918839888039215168) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 66524279136297) (lf 113262180548666) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 14764703764) (lf 68725718556749) (lf 68725718556749)) (lf 8658067577)) (node (node (lf 14429905047) (lf 9664004112) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 136355548954736) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 118759201898546) (lf 16040911015) (lf 16040911015)) (lf 3375413)) (node (node (lf 4362346513) (lf 10469670940) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 12819185706) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846332147) (lf 6936804527508742930474) (lf 16846332147) (lf 16846332147)) (lf 3260771))) (node (node (node (lf 1409359877) (lf 119857706909736) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273685835922) (lf 9297996781644673400884) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 9395404812) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 1044953868054364248) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301985295) (lf 14631329882) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550600218) (lf 113262583201856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1044938474622779412) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 12550643867) (lf 113259361976336) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 9298276018015710412876) (lf 1597507) (lf 1597507)) (node (lf 131957033582820) (lf 111063291478076) (lf 131957033582820) (lf 131957033582820)) (lf 3506497)) (node (node (lf 31338833174537) (lf 9150666010240467468316) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241755149) (lf 14496292952) (lf 6241755149) (lf 6241755149)) (node (lf 112434528969722038816768052) (lf 7969876246530466807864) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3178869))) (node (node (node (lf 11208302727) (lf 98966985932852) (lf 11208302727) (lf 11208302727)) (node (lf 134702859460787) (lf 963869282075836468) (lf 134702859460787) (lf 134702859460787)) (node (lf 1108004270018969750) (lf 7231952416195958210572) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 139105067245757)) (node (node (lf 9731956873) (lf 963883583041880142) (lf 9731956873) (lf 9731956873)) (node (lf 68723839311931) (lf 1080969471202066496) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 1098997064119549972) (lf 1876163) (lf 1876163)) (lf 3178765)) (node (node (lf 85837127537679366701088780) (lf 819740897712603164) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125907840311429) (lf 9150566962934502342742) (lf 125907840311429) (lf 125907840311429)) (node (lf 13429788193594314408036) (lf 118760544075846) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244363)) (node (node (lf 15772016811) (lf 1116992771199516712) (lf 15772016811) (lf 15772016811)) (node (lf 1695823) (lf 107759388057668) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 882808888305942588) (lf 2023543) (lf 2023543)) (lf 3506557))) (node (node (node (lf 5033271307) (lf 1116992774085738550) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957911) (lf 138550679928886) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 8560262104693537964044) (lf 121510733439131) (lf 121510733439131)) (lf 974959)) (node (node (lf 10182981046450943836164) (lf 1117010366271782998) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139100906021045) (lf 119860592590926) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852630117) (lf 11140956198) (lf 7852630117) (lf 7852630117)) (lf 3522845)) (node (node (lf 221207) (lf 100066027552796) (lf 221207) (lf 221207)) (node (lf 1035941177349128326) (lf 12818939916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 14496399448) (lf 16040911055) (lf 16040911055)) (lf 3359063)) (node (node (lf 11745452175) (lf 16107044904) (lf 11745452175) (lf 11745452175)) (node (lf 184723188580368) (lf 882780298318872584) (lf 184723188580368) (lf 184723188580368)) (node (lf 66528306077785) (lf 9002920942854914785348) (lf 66528306077785) (lf 66528306077785)) (lf 981891930814890000)))) (node (node (node (node (lf 1138823) (lf 1134996726765027356) (lf 1138823) (lf 1138823)) (node (lf 92487031319405306755432466) (lf 11677630510) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995624981) (lf 7231952413996934955016) (lf 51132995624981) (lf 51132995624981)) (node (lf 136904835801273) (lf 9002956974950468698186) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 9731940491) (lf 1080971125838446656) (lf 9731940491) (lf 9731940491)) (node (lf 66524816023593) (lf 136351925076026) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043788) (lf 882796790993436692) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 8658034753)) (node (node (lf 14564139145) (lf 810727103401459728) (lf 14564139145) (lf 14564139145)) (node (lf 1564855) (lf 9150512914241415659596) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 103366441533496) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473719)) (node (node (lf 417827) (lf 136349911810076) (lf 417827) (lf 417827)) (node (lf 7315497035) (lf 12819300408) (lf 7315497035) (lf 7315497035)) (node (lf 16577880243) (lf 8560118010396182773810) (lf 16577880243) (lf 16577880243)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 11678277678) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864371) (lf 9298023803242437673012) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 93467883945996) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315707) (lf 1098999263142969436) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892722831) (lf 16644595832) (lf 13892722831) (lf 13892722831)) (node (lf 102816351084699) (lf 131954281152576) (lf 102816351084699) (lf 102816351084699)) (node (lf 17181671640) (lf 972885277557686292) (lf 17181671640) (lf 17181671640)) (lf 3227907)) (node (node (lf 12550627467) (lf 131951059927056) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 1135020364117213262) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 127555966140476) (lf 1925227) (lf 1925227)) (lf 3195205)) (node (node (lf 1333096278779019272) (lf 95663149137960) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 59928551661581) (lf 15570108511) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905641320629) (lf 909828287046959160) (lf 136905641320629) (lf 136905641320629)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 981891933230809140) (lf 11208417415) (lf 11208417415)) (node (lf 134152768102578) (lf 102266795671606) (lf 134152768102578) (lf 134152768102578)) (node (lf 1549304248486510676) (lf 9002839847275296391180) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 141304224522429)) (node (node (lf 1543675923) (lf 1135020368882270286) (lf 1543675923) (lf 1543675923)) (node (lf 35738221977629) (lf 8855401031261475225664) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892547) (lf 134148204101652) (lf 1892547) (lf 1892547)) (lf 3293453)) (node (node (lf 85837127663781805736230924) (lf 85767544438812) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125357547602052) (lf 9298276023513268551766) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314358860) (lf 134153707094086) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3178833)) (node (node (lf 1548459) (lf 1116994970222805032) (lf 1548459) (lf 1548459)) (node (lf 131405532717255) (lf 1044950569250971730) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 7969939299124273365052) (lf 7986667575) (lf 7986667575)) (lf 3408255))) (node (node (node (lf 11476770955) (lf 13087752250) (lf 11476770955) (lf 11476770955)) (node (lf 135801968418983) (lf 7896134305132256542774) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126020867820241098) (lf 1044912086612508684) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2105595)) (node (node (lf 10182981059645553156100) (lf 1135026963804553306) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 106115557138589) (lf 14362001492) (lf 106115557138589) (lf 106115557138589)) (node (lf 15638241477) (lf 103365502009386) (lf 15638241477) (lf 15638241477)) (lf 3326247)) (node (node (lf 778263) (lf 7600896313666168111132) (lf 778263) (lf 778263)) (node (lf 50033081294923) (lf 990868890211549196) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 134155183489116) (lf 1974385) (lf 1974385)) (lf 3178841)) (node (node (lf 16040452239) (lf 1135020364117164072) (lf 16040452239) (lf 16040452239)) (node (lf 50033618231379) (lf 91268592222216) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950943320) (lf 945863681135755332) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 810737553593761820))))) (node (node (node (node (node (lf 155653) (lf 10940022812) (lf 155653) (lf 155653)) (node (lf 1974447) (lf 981902372551442472) (lf 1974447) (lf 1974447)) (node (lf 102158438020456222074355730) (lf 107761266884616) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955257345633878072) (lf 9002983993249698086980) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13624369291) (lf 981886984287633466) (lf 13624369291) (lf 13624369291)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 12348489748) (lf 1810525) (lf 1810525)) (lf 2056431)) (node (node (lf 1237139) (lf 1135043458626453624) (lf 1237139) (lf 1237139)) (node (lf 16980091061) (lf 119861129461846) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 11409391658) (lf 7047274535) (lf 7047274535)) (lf 3326251)) (node (node (lf 1564827) (lf 105563585773596) (lf 1564827) (lf 1564827)) (node (lf 120410416455883) (lf 111057050353684) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248952553) (lf 8560118003799113007142) (lf 17248952553) (lf 17248952553)) (lf 3490139))) (node (node (node (lf 1335435) (lf 105564055535656) (lf 1335435) (lf 1335435)) (node (lf 133603213615283) (lf 6863008549512073887796) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672078421) (lf 8560172030501967134728) (lf 64327672078421) (lf 64327672078421)) (node (lf 9445854497302006923448) (lf 972892975481421906) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10537279629) (lf 13691805772) (lf 10537279629) (lf 10537279629)) (node (lf 12953526453) (lf 1116994970223018042) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766861) (lf 882806686598234132) (lf 139103053766861) (lf 139103053766861)) (lf 17249050817)) (node (node (lf 14497022088) (lf 837748701165731856) (lf 14497022088) (lf 14497022088)) (node (lf 96718788228421268288241696) (lf 1135019264605585484) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 118759604551736) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506491)) (node (node (lf 30239724216359) (lf 7896134290838605381660) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625469003) (lf 13154115652) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867123) (lf 7453331383668640809016) (lf 68727597867123) (lf 68727597867123)) (lf 3244397))) (node (node (node (lf 1105927) (lf 819754099167117364) (lf 1105927) (lf 1105927)) (node (lf 64325524332597) (lf 119858847760436) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441748119) (lf 111060070252556) (lf 119311441748119) (lf 119311441748119)) (lf 2072701)) (node (node (lf 13892968591) (lf 112163272949836) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150620029098) (lf 8855355995265201438784) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 1098989367538040852) (lf 942183) (lf 942183)) (lf 3326211)) (node (node (lf 15944730714125) (lf 963849490866536464) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 9298239990318203011150) (lf 1613893) (lf 1613893)) (node (lf 16040943787) (lf 118760409858116) (lf 16040943787) (lf 16040943787)) (lf 3162439)) (node (node (lf 32438747488267) (lf 918833285130780712) (lf 32438747488267) (lf 32438747488267)) (node (lf 121509793800333) (lf 882810542673657912) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664461493) (lf 9003056044246666379320) (lf 139104664461493) (lf 139104664461493)) (lf 3539321))) (node (node (node (lf 1188959098322862084) (lf 918841538581725238) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 30239992635415) (lf 9150449851752004452406) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040025) (lf 9002893890470824935436) (lf 2040025) (lf 2040025)) (lf 1139548161054572732)) (node (node (lf 14161207443) (lf 131954482479188) (lf 14161207443) (lf 14161207443)) (node (lf 11658900734477227950108) (lf 117661435084876) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990851) (lf 107763280150566) (lf 1990851) (lf 1990851)) (lf 3227925)) (node (node (lf 103364630364300) (lf 6862999529118679597084) (lf 103364630364300) (lf 103364630364300)) (node (lf 12027736546106338197510) (lf 107764958093380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449731119) (lf 118761349382226) (lf 7449731119) (lf 7449731119)) (lf 3227987)) (node (node (lf 1433647) (lf 1116998268757737512) (lf 1433647) (lf 1433647)) (node (lf 130855776862350) (lf 1044953867785855064) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577880279) (lf 9003002003250161090620) (lf 16577880279) (lf 16577880279)) (lf 702640711203520528)))) (node (node (node (node (lf 155659) (lf 927848736091652124) (lf 155659) (lf 155659)) (node (lf 1974417) (lf 6863008546213539004462) (lf 1974417) (lf 1974417)) (node (lf 1089990970752647314) (lf 118756383326216) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775456441) (lf 1044942872938086468) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944059559941) (lf 1135014320964337722) (lf 15944059559941) (lf 15944059559941)) (node (lf 66524279136309) (lf 9150449853951027707962) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 13556596756) (lf 68725718605901) (lf 68725718605901)) (lf 1958079)) (node (node (lf 12282159251) (lf 702640712344371216) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 107764085456946) (lf 15638257863) (lf 15638257863)) (lf 3162419)) (node (node (lf 104463940632718) (lf 9298023790048298139676) (lf 104463940632718) (lf 104463940632718)) (node (lf 8043708269824413548682) (lf 7248535572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679219) (lf 9002956955159259398182) (lf 7852679219) (lf 7852679219)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 13086916648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929061901273753084066) (lf 7084387492795500675124) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610133) (lf 9002956938666584981512) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615675) (lf 9003002015344788996178) (lf 8389615675) (lf 8389615675))) (node (node (lf 13758603405) (lf 1335380) (lf 13758603405) (lf 13758603405)) (node (lf 1531963) (lf 9298239979323086733370) (lf 1531963) (lf 1531963)) (node (lf 1135028616763637916) (lf 1098979471933243412) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 2105585)) (node (node (lf 6107389979) (lf 864770298930003984) (lf 6107389979) (lf 6107389979)) (node (lf 17248559293) (lf 9298122895628379537484) (lf 17248559293) (lf 17248559293)) (node (lf 136905372803301) (lf 134152767569976) (lf 136905372803301) (lf 136905372803301)) (lf 3375425)) (node (node (lf 1035923583015338118) (lf 1134992876326518812) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315497029) (lf 14094426194) (lf 7315497029) (lf 7315497029)) (node (lf 66528305913909) (lf 9002857885863061717048) (lf 66528305913909) (lf 66528305913909)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 864790095440904244) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 918833285667848244) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108004270019068102) (lf 9396125708) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 114852675792889672658288700)) (node (node (lf 1140957193) (lf 1135019267223158860) (lf 1140957193) (lf 1140957193)) (node (lf 1548349) (lf 7896134310629814681664) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 115455969345556) (lf 1892581) (lf 1892581)) (lf 3227913)) (node (node (lf 33537050976269) (lf 9150548910053085855760) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512599404548) (lf 1135024762163740756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1126030764498567338) (lf 134153572876356) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342663)) (node (node (lf 10994736881380117200906) (lf 12214255656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 120960038027404) (lf 972885278027612228) (lf 120960038027404) (lf 120960038027404)) (node (lf 1117027414004498612) (lf 7969876248729490063420) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 3391869))) (node (node (node (lf 9731907717) (lf 963877534855512118) (lf 9731907717) (lf 9731907717)) (node (lf 93696104730989123407855638) (lf 117659958689846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 8560199054298754662412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056863)) (node (node (lf 945853788618670227) (lf 138551552344148) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139101174472891) (lf 138552156323916) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 118758396592166) (lf 7315726437) (lf 7315726437)) (lf 3391773)) (node (node (lf 120958896808076) (lf 9297969746852769595420) (lf 120958896808076) (lf 120958896808076)) (node (lf 127007486173319) (lf 9127583752) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194287) (lf 134154512400466) (lf 16175194287) (lf 16175194287)) (lf 3375445)) (node (node (lf 11142328850567594819598) (lf 688168) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583948817) (lf 76974940848136) (lf 7583948817) (lf 7583948817)) (node (lf 16577650871) (lf 8117477227315245695044) (lf 16577650871) (lf 16577650871)) (lf 10939924496)))) (node (node (node (node (lf 1204357) (lf 981874339434151964) (lf 1204357) (lf 1204357)) (node (lf 32439284441139) (lf 9150422825756193669166) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369429) (lf 134149546344456) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905641238713) (lf 9002956972751445442630) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9887797112474035109892) (lf 927848738507571264) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737953542185) (lf 12482936890) (lf 35737953542185) (lf 35737953542185)) (node (lf 51132995575837) (lf 15570108436) (lf 51132995575837) (lf 51132995575837)) (lf 8658067569)) (node (node (lf 12416376969) (lf 918813493921382416) (lf 12416376969) (lf 12416376969)) (node (lf 516143) (lf 138554572243056) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 127555295051826) (lf 16577781959) (lf 16577781959)) (lf 3424565)) (node (node (lf 1335331) (lf 117658213859356) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 11409285162) (lf 1679437) (lf 1679437)) (node (lf 16443662547) (lf 9002839863767970807850) (lf 16443662547) (lf 16443662547)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 131952334995496) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 945832893064839180) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 9003056061838852423768) (lf 16980599003) (lf 16980599003))) (node (node (lf 9731956875) (lf 16107462768) (lf 9731956875) (lf 9731956875)) (node (lf 103916399648939) (lf 12885590080) (lf 103916399648939) (lf 103916399648939)) (node (lf 17248788697) (lf 1098981670956531732) (lf 17248788697) (lf 17248788697)) (lf 3187075)) (node (node (lf 14698127515) (lf 9664364560) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 963883575726997582) (lf 565315) (lf 565315)) (node (lf 136355080093924) (lf 115461338054716) (lf 136355080093924) (lf 136355080093924)) (lf 3522881)) (node (node (lf 57728185999399) (lf 9298239962830412316700) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315496973) (lf 14765514844) (lf 7315496973) (lf 7315496973)) (node (lf 112434676543674628493180980) (lf 8560172056890246201400) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3277173))) (node (node (node (lf 13355786375) (lf 107214463991860) (lf 13355786375) (lf 13355786375)) (node (lf 134702859493557) (lf 1080962874132299828) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108003719927611542) (lf 7453313345080875483148) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139105067049149)) (node (node (lf 9731940489) (lf 981897981551394894) (lf 9731940489) (lf 9731940489)) (node (lf 33539064504349) (lf 1116998268757901376) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 1044956066809085972) (lf 1876131) (lf 1876131)) (lf 3195149)) (node (node (lf 85837127663781805736280084) (lf 837755296490520604) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125358017388738) (lf 9298140915524447191126) (lf 125358017388738) (lf 125358017388738)) (node (lf 13429734148749317144652) (lf 120959567364166) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3260747)) (node (node (lf 12550758539) (lf 864793387331960872) (lf 12550758539) (lf 12550758539)) (node (lf 5302214727) (lf 111057922941002) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 9002893916859104002108) (lf 8121147495) (lf 8121147495)) (lf 3539325))) (node (node (node (lf 5033517067) (lf 1135007172595253302) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669491) (lf 918834385179476022) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 972854492574449676) (lf 138003542139083) (lf 138003542139083)) (lf 974943)) (node (node (lf 10182981059645553156114) (lf 1135024764781297750) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12685107357) (lf 131955220676686) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 134151559610406) (lf 7315693637) (lf 7315693637)) (lf 3359007)) (node (node (lf 221199) (lf 9150404801462079504412) (lf 221199) (lf 221199)) (node (lf 1035945575395639430) (lf 9396019212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 134154915053656) (lf 16040911023) (lf 16040911023)) (lf 3408215)) (node (node (lf 16040452267) (lf 16643981352) (lf 16040452267) (lf 16040452267)) (node (lf 1513271052682756112) (lf 945830694041583624) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 66528306077753) (lf 7969939303522319876164) (lf 66528306077753) (lf 66528306077753)) (lf 1116982327450206224)))) (node (node (node (node (lf 1204359) (lf 1135014318951071772) (lf 1204359) (lf 1204359)) (node (lf 102816619602099) (lf 131953073193006) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327135158341) (lf 8560117987306438590472) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302812360920) (lf 972888577434910794) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537246859) (lf 1116998271643877440) (lf 10537246859) (lf 10537246859)) (node (lf 106115288719541) (lf 138550948364346) (lf 106115288719541) (lf 106115288719541)) (node (lf 12839492372788972978204) (lf 945847186716147732) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 8657969217)) (node (node (lf 12349259912) (lf 100065222246416) (lf 12349259912) (lf 12349259912)) (node (lf 1564847) (lf 9298086866831360507980) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 107764488110136) (lf 1908841) (lf 1908841)) (lf 3522871)) (node (node (lf 1368227) (lf 138548935098396) (lf 1368227) (lf 1368227)) (node (lf 5167996941) (lf 12348809272) (lf 5167996941) (lf 5167996941)) (node (lf 16846315731) (lf 8560136024794692288562) (lf 16846315731) (lf 16846315731)) (lf 3309929))) (node (node (node (lf 9463472261) (lf 918841538044854318) (lf 9463472261) (lf 9463472261)) (node (lf 33538661834773) (lf 112162266251316) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151174) (lf 97865930522636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846250203) (lf 1099005860212736104) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222795) (lf 16912769148) (lf 11745222795) (lf 11745222795)) (node (lf 138001260109995) (lf 136352327729216) (lf 138001260109995) (lf 138001260109995)) (node (lf 2097372) (lf 990899676335603732) (lf 2097372) (lf 2097372)) (lf 3252619)) (node (node (lf 14698111115) (lf 136349106503696) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 8043744299713359953998) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 12617351228) (lf 7315742795) (lf 7315742795)) (lf 3227973)) (node (node (lf 1333122668064743462) (lf 819754091852234792) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 59929625468941) (lf 1564780) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104664576181) (lf 7969939296925250109496) (lf 139104664576181) (lf 139104664576181)) (lf 3375481))) (node (node (node (lf 13355901063) (lf 1135006073083625524) (lf 13355901063) (lf 13355901063)) (node (lf 134153036538034) (lf 9150422830154240180278) (lf 134153036538034) (lf 134153036538034)) (node (lf 189121973370964) (lf 7453367388276404027404) (lf 189121973370964) (lf 189121973370964)) (lf 139104664395965)) (node (node (lf 3422724115) (lf 117653516222499) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311925) (lf 9298239982621621616704) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892515) (lf 93469628776486) (lf 1892515) (lf 1892515)) (lf 3326221)) (node (node (lf 103914386186381) (lf 1116978477548240924) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026932878448541828) (lf 9150666044325327929434) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1957999) (lf 118760812511306) (lf 1957999) (lf 1957999)) (lf 3211601)) (node (node (lf 1400973) (lf 1135009369000722472) (lf 1400973) (lf 1400973)) (node (lf 113813078204559) (lf 115455969452114) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 9002956967253887303740) (lf 16712130803) (lf 16712130803)) (lf 3506559))) (node (node (node (lf 13624254603) (lf 918836589504331834) (lf 13624254603) (lf 13624254603)) (node (lf 7010591510958326464662) (lf 9298086854736732602422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990912328639266970) (lf 1098955282677858316) (lf 990912328639266970) (lf 990912328639266970)) (lf 2105591)) (node (node (lf 1237015) (lf 1135026965952036954) (lf 1237015) (lf 1237015)) (node (lf 139101174472885) (lf 14630469716) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443547845) (lf 108863060230186) (lf 16443547845) (lf 16443547845)) (lf 3424553)) (node (node (lf 778255) (lf 837755298235498524) (lf 778255) (lf 778255)) (node (lf 99740291233317385855918146) (lf 76973062479884) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211053) (lf 15570141288) (lf 7584211053) (lf 7584211053)) (lf 3211609)) (node (node (lf 96218744414351) (lf 117653516222504) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033483997203) (lf 93467615510536) (lf 50033483997203) (lf 50033483997203)) (node (lf 113643749955258445950943288) (lf 9002956971651933814852) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 819744752848519196))))) (node (node (node (node (node (lf 286725) (lf 13087506460) (lf 286725) (lf 286725)) (node (lf 16174817455) (lf 1135043453861691432) (lf 16174817455) (lf 16174817455)) (node (lf 1089990970954113218) (lf 108860778528776) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554777) (lf 8560280149878373056580) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 13624500363) (lf 981891933633462330) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 7527136375461634375738) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 12616957972) (lf 51133398294605) (lf 51133398294605)) (lf 2056383)) (node (node (lf 1237127) (lf 6862891436130552741904) (lf 1237127) (lf 1237127)) (node (lf 139100905971869) (lf 131955757547606) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 134151828045866) (lf 6912794663) (lf 6912794663)) (lf 3359023)) (node (node (lf 1237135) (lf 864776895999770652) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 115455096930324) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541480) (lf 7748515307749944885286) (lf 140753663541480) (lf 140753663541480)) (lf 3539291))) (node (node (node (lf 1597579) (lf 1335336) (lf 1597579) (lf 1597579)) (node (lf 102816619585683) (lf 7084369478396991160372) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076821) (lf 9002893888271801679880) (lf 51133264076821) (lf 51133264076821)) (node (lf 9445854496202495295672) (lf 9002984000946279481426) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 13758505101) (lf 13825761358) (lf 13758505101) (lf 13758505101)) (node (lf 16711622837) (lf 1135009369000935482) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 945857082320945172) (lf 16980353229) (lf 16980353229)) (lf 17249018097)) (node (node (lf 1269787) (lf 9297996761853464100880) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 8043744298613848326220) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004648) (lf 120958627840056) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3244349)) (node (node (lf 88859811120682653817520134) (lf 9150512887853136592924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688525) (lf 13289119814) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727597867109) (lf 7969840217733447778360) (lf 68727597867109) (lf 68727597867109)) (lf 3260781))) (node (node (node (lf 2617319431) (lf 878301994975412276) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 131953475846196) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 115458116829196) (lf 135804250415303) (lf 135804250415303)) (lf 68727329366109)) (node (node (lf 7600842263877932630150) (lf 963882483530252364) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227824150620029082) (lf 9150503900445091135552) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843811) (lf 972892974139195412) (lf 843811) (lf 843811)) (lf 3350935)) (node (node (lf 33537051025429) (lf 1116971880478834704) (lf 33537051025429) (lf 33537051025429)) (node (lf 55531042086981) (lf 9298276019115222040654) (lf 55531042086981) (lf 55531042086981)) (node (lf 16846250187) (lf 120959433146436) (lf 16846250187) (lf 16846250187)) (lf 3211591)) (node (node (lf 58827831894059) (lf 98961684070440) (lf 58827831894059) (lf 58827831894059)) (node (lf 120960038027460) (lf 1044940129259290680) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135043461982863588) (lf 1098979471933669432) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3187075))) (node (node (node (lf 9740061023700435124228) (lf 927848737836482614) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 65424633258023) (lf 112162400469046) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 7748542315054057996300) (lf 1794139) (lf 1794139)) (lf 1153060609204125884)) (node (node (lf 12013756563) (lf 136350381572180) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187765) (lf 119860458373196) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990819) (lf 108862791794726) (lf 1990819) (lf 1990819)) (lf 3293461)) (node (node (lf 120956816408716) (lf 7084360458003596869660) (lf 120956816408716) (lf 120956816408716)) (node (lf 12027736550504384708614) (lf 115461539487826) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194347) (lf 120960372670546) (lf 16175194347) (lf 16175194347)) (lf 3277139)) (node (node (lf 25841409253391) (lf 1135012667535654952) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071970524325265550) (lf 118754504335448) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880247) (lf 9003056046445689634876) (lf 16577880247) (lf 16577880247)) (lf 810737552788455440)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620667334684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174817425) (lf 100067235512366) (lf 16174817425) (lf 16174817425)) (node (lf 8929206034056095482002) (lf 120955406614536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283609) (lf 9003056050843736145988) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 42333143965709) (lf 12886237248) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558569) (lf 9298023806540972556346) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398229021) (lf 14093533204) (lf 51133398229021) (lf 51133398229021)) (lf 1153058960071049406)) (node (node (lf 14429642899) (lf 8855139796094808195088) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 136354072559706) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 108863597101106) (lf 15638257831) (lf 15638257831)) (lf 3309875)) (node (node (lf 2214830097) (lf 112160655638556) (lf 2214830097) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 12819152934) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7718199347) (lf 9002983976757023670310) (lf 7718199347) (lf 7718199347)) (lf 3162467))) (node (node (node (lf 1089541) (lf 117658683621416) (lf 1089541) (lf 1089541)) (node (lf 8929043885775664726162) (lf 102266661453876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045637) (lf 8560280116893024223240) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 9003056058540317540434) (lf 8255135803) (lf 8255135803))) (node (node (lf 7526974222789667537028) (lf 1597524) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33539064487979) (lf 9298276008120105762874) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 882808885621522452) (lf 778331) (lf 778331)) (lf 17248952513)) (node (node (lf 10537361555) (lf 9298023783451228373008) (lf 10537361555) (lf 10537361555)) (node (lf 17248559289) (lf 9150666036628746534988) (lf 17248559289) (lf 17248559289)) (node (lf 1117024664621465828) (lf 107764756545596) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3408193)) (node (node (lf 1035927981061849222) (lf 8043744272225569259548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5167947789) (lf 14093639762) (lf 5167947789) (lf 5167947789)) (node (lf 68727329169461) (lf 7453367412465659838520) (lf 68727329169461) (lf 68727329169461)) (lf 3482023))) (node (node (node (lf 9597689991) (lf 12080930868) (lf 9597689991) (lf 9597689991)) (node (lf 103916265447603) (lf 9298077846437966217268) (lf 103916265447603) (lf 103916265447603)) (node (lf 972895731106496662) (lf 134149814779916) (lf 972895731106496662) (lf 972895731106496662)) (lf 114852675792889672121417788)) (node (node (lf 10035172900632860393480) (lf 1135019269370642508) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35738222026805) (lf 9150512907644345892928) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 1098993765584617492) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 51129237020685) (lf 9298122862643030704144) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940565910645915652) (lf 1117024657037197396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722712141) (lf 111063962566726) (lf 62129722712141) (lf 62129722712141)) (lf 3162443)) (node (node (lf 12550791339) (lf 918834384642424872) (lf 12550791339) (lf 12550791339)) (node (lf 990904631520952460) (lf 990899676537126980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135041812513980596) (lf 8117450201319434911804) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 3416479))) (node (node (node (lf 79174032212100) (lf 981884785264377910) (lf 79174032212100) (lf 79174032212100)) (node (lf 93696104730989123407757334) (lf 131953610063926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 909804097791148044) (lf 121510733439179) (lf 121510733439179)) (lf 1007735)) (node (node (lf 46732801187861) (lf 981902379597906006) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107381) (lf 13825114190) (lf 12685107381) (lf 12685107381)) (node (lf 7852597349) (lf 120957419880486) (lf 7852597349) (lf 7852597349)) (lf 3440925)) (node (node (lf 270363) (lf 6863008536317934354460) (lf 270363) (lf 270363)) (node (lf 1035945575865442498) (lf 945830694914506760) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943823) (lf 120960775323736) (lf 16040943823) (lf 16040943823)) (lf 3424597)) (node (node (lf 91277957943849737030778894) (lf 14362001448) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583932433) (lf 6789032397843495747592) (lf 7583932433) (lf 7583932433)) (node (lf 9150697582724241866934) (lf 8560199085085080240196) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 918841536031588368)))) (node (node (node (node (lf 1335429) (lf 1080971123422527516) (lf 1335429) (lf 1335429)) (node (lf 32439284424723) (lf 864786791604420654) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995625029) (lf 6789149491433807593480) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641107641) (lf 9003002008747719229510) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9887797112474236461060) (lf 105564055699520) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 66524816023605) (lf 117660227125306) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556701) (lf 884756) (lf 68725718556701) (lf 68725718556701)) (lf 8658067521)) (node (node (lf 14563860617) (lf 79170474672144) (lf 14563860617) (lf 14563860617)) (node (lf 1581247) (lf 138555109113976) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 11946262578) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 319523) (lf 119857237147676) (lf 319523) (lf 319523)) (node (lf 5167996997) (lf 12819251250) (lf 5167996997) (lf 5167996997)) (node (lf 16443662515) (lf 8560262121186212380714) (lf 16443662515) (lf 16443662515)) (lf 3342691))) (node (node (node (lf 1409392645) (lf 138549404860456) (lf 1409392645) (lf 1409392645)) (node (lf 33538930286643) (lf 7527136372163099492404) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762974726248130400632852) (lf 1098955282677137420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980598971) (lf 1098997064119713880) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956871) (lf 16107724912) (lf 9731956871) (lf 9731956871)) (node (lf 103916399648923) (lf 117660629778496) (lf 103916399648923) (lf 103916399648923)) (node (lf 17181671640) (lf 909834881834975252) (lf 17181671640) (lf 17181671640)) (lf 3195139)) (node (node (lf 12550627475) (lf 117657408552976) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 1080977167783460942) (lf 581699) (lf 581699)) (node (lf 136355549880550) (lf 118759872987196) (lf 136355549880550) (lf 136355549880550)) (lf 3547567)) (node (node (lf 57727112241161) (lf 9298275991627431346204) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468997) (lf 14764728412) (lf 59929625468997) (lf 59929625468997)) (node (lf 112434676557187076642734132) (lf 882806689282687032) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 3309941))) (node (node (node (lf 11208351879) (lf 963869287243235380) (lf 11208351879) (lf 11208351879)) (node (lf 103366442524850) (lf 1135006070466052148) (lf 103366442524850) (lf 103366442524850)) (node (lf 1777753) (lf 8560117989505461846028) (lf 1777753) (lf 1777753)) (lf 141304224719069)) (node (node (lf 79724123619464) (lf 1080977173353726030) (lf 79724123619464) (lf 79724123619464)) (node (lf 68723570860085) (lf 1135012667535818816) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 1098999263142838292) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 85837127663781805736280076) (lf 864776894657396764) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 112163408068740) (lf 9150666042126304673878) (lf 112163408068740) (lf 112163408068740)) (node (lf 13429788193594314408012) (lf 127556637229126) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3293515)) (node (node (lf 15772115115) (lf 12482723880) (lf 15772115115) (lf 15772115115)) (node (lf 7449731147) (lf 972892974609006674) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 8117477222917199183932) (lf 8121147479) (lf 8121147479)) (lf 3359103))) (node (node (node (lf 9597722763) (lf 864793393975787578) (lf 9597722763) (lf 9597722763)) (node (lf 101717107859607) (lf 7896125297933001785398) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 9002983962463372509196) (lf 121510733373595) (lf 121510733373595)) (lf 909407)) (node (node (lf 10182981059645083369476) (lf 1080983770423492698) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091067) (lf 136353267253326) (lf 16980091067) (lf 16980091067)) (node (lf 7852564549) (lf 97867943788586) (lf 7852564549) (lf 7852564549)) (lf 3490079)) (node (node (lf 778267) (lf 7084387479601361141788) (lf 778267) (lf 778267)) (node (lf 8486466157489704943750) (lf 860288693293219852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 127558113624156) (lf 16040714415) (lf 16040714415)) (lf 3424599)) (node (node (lf 11745419407) (lf 16912449576) (lf 11745419407) (lf 11745419407)) (node (lf 184725470281744) (lf 990866690986377224) (lf 184725470281744) (lf 184725470281744)) (node (lf 66528305946681) (lf 8117513256112264724548) (lf 66528305946681) (lf 66528305946681)) (lf 89620666974236)))) (node (node (node (node (lf 1335431) (lf 107214463729704) (lf 1335431) (lf 1335431)) (node (lf 100617462112403) (lf 136351119769646) (lf 100617462112403) (lf 100617462112403)) (node (lf 46734814781461) (lf 9002839845076273135624) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812360888) (lf 9003002010946742485066) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13758472331) (lf 1135012670153392192) (lf 13758472331) (lf 13758472331)) (node (lf 12416639157) (lf 918836584202731578) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 972868784883023892) (lf 14832853197) (lf 14832853197)) (lf 17249050873)) (node (node (lf 14496743560) (lf 819734302656217104) (lf 14496743560) (lf 14496743560)) (node (lf 1581121) (lf 963882476215369804) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 108863999754296) (lf 62129454243881) (lf 62129454243881)) (lf 3359035)) (node (node (lf 1400995) (lf 7896125283639350624284) (lf 1400995) (lf 1400995)) (node (lf 51132458688581) (lf 12819333180) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315699) (lf 9003001997752602951730) (lf 16846315699) (lf 16846315699)) (lf 3342697))) (node (node (node (lf 13221568645) (lf 927848737299611694) (lf 13221568645) (lf 13221568645)) (node (lf 64325524299827) (lf 113261777895476) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 101164465455116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16846250171)) (node (node (lf 13892706443) (lf 16913031292) (lf 13892706443) (lf 13892706443)) (node (lf 138001260109979) (lf 138551351017536) (lf 138001260109979) (lf 138001260109979)) (node (lf 2097368) (lf 1044942872669356052) (lf 2097368) (lf 2097368)) (lf 3285391)) (node (node (lf 14698373275) (lf 138548129792016) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 9150548944137946316878) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 134153036005436) (lf 7315742763) (lf 7315742763)) (lf 3260741)) (node (node (lf 10920940896786378440712) (lf 837768490630152232) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 121509793849541) (lf 884831) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104933028069) (lf 8560235107285029503032) (lf 139104933028069) (lf 139104933028069)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 1135014320561684532) (lf 13356032135) (lf 13356032135)) (node (lf 134153036562613) (lf 105565330604086) (lf 134153036562613) (lf 134153036562613)) (node (lf 16711885015) (lf 8117450174931155845132) (lf 16711885015) (lf 16711885015)) (lf 1153060609606975708)) (node (node (lf 5570207763) (lf 117660831105108) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311901) (lf 9298276011418640646208) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990891) (lf 97867675353126) (lf 1990891) (lf 1990891)) (lf 3490065)) (node (node (lf 121506572230797) (lf 1134992876326158364) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 127556905664586) (lf 7584211023) (lf 7584211023)) (lf 3244369)) (node (node (lf 12684976269) (lf 12885426216) (lf 12684976269) (lf 12684976269)) (node (lf 130855776895174) (lf 1098993765584617535) (lf 130855776895174) (lf 130855776895174)) (node (lf 16712130791) (lf 8117540273311982485564) (lf 16712130791) (lf 16712130791)) (lf 3539327))) (node (node (node (lf 11476787339) (lf 927848738104918074) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925158) (lf 1116992771199762486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241050) (lf 11140382740) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2105583)) (node (node (lf 3691175955) (lf 1117024659922944112) (lf 3691175955) (lf 3691175955)) (node (lf 12953559197) (lf 16107044948) (lf 12953559197) (lf 12953559197)) (node (lf 134155989721284) (lf 115460130095146) (lf 134155989721284) (lf 134155989721284)) (lf 3162411)) (node (node (lf 86441664369572614215221262) (lf 8855274910680699322396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99739700883462732043010058) (lf 1564692) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194665) (lf 134155988795496) (lf 7584194665) (lf 7584194665)) (lf 3359067)) (node (node (lf 8781505959233624260750) (lf 131948912214056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 97865662087176) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955258445950812216) (lf 8117540277710028996676) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 878301993364799516))))) (node (node (node (node (node (lf 90119) (lf 918841536836894748) (lf 90119) (lf 90119)) (node (lf 1581201) (lf 6862999539014284247086) (lf 1581201) (lf 1581201)) (node (lf 981902380672499858) (lf 111059801817096) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554745) (lf 990899677409542212) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7453250302387237781643) (lf 1116994973108994106) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737953558581) (lf 864793388674187322) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605909) (lf 13153894420) (lf 68725718605909) (lf 68725718605909)) (lf 2023663)) (node (node (lf 1499287) (lf 7084252365015470014480) (lf 1499287) (lf 1499287)) (node (lf 16980091037) (lf 136353804124246) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 101167015591986) (lf 16040927463) (lf 16040927463)) (lf 3440943)) (node (node (lf 1564823) (lf 8855301932278463594524) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 118753631862804) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 7969876236634862157862) (lf 1990771) (lf 1990771)) (lf 3277149))) (node (node (node (lf 1335443) (lf 112161125400616) (lf 1335443) (lf 1335443)) (node (lf 133603213631667) (lf 100067638165556) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610181) (lf 909801898767892488) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056315) (lf 8560280157574954451026) (lf 2056315) (lf 2056315))) (node (node (lf 10537246853) (lf 13826023502) (lf 10537246853) (lf 10537246853)) (node (lf 16711688377) (lf 8043744288718243676218) (lf 16711688377) (lf 16711688377)) (node (lf 14832738461) (lf 972878680487821332) (lf 14832738461) (lf 14832738461)) (lf 2105593)) (node (node (lf 3959660571) (lf 105562780467216) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 8855401037858544992332) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860028456) (lf 127555697705016) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3326269)) (node (node (lf 819750800901554310) (lf 9298086840443081441308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 13557555274) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867093) (lf 8560136028093227171896) (lf 68727597867093) (lf 68727597867093)) (lf 3309933))) (node (node (node (lf 4764803079) (lf 837768497676632116) (lf 4764803079) (lf 4764803079)) (node (lf 64325524299797) (lf 136351522422836) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441649815) (lf 118756651761676) (lf 119311441649815) (lf 119311441649815)) (lf 68727329366077)) (node (node (lf 1187857) (lf 981896882039767116) (lf 1187857) (lf 1187857)) (node (lf 9224227824150619963546) (lf 9298077853035035983936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 990907372917112852) (lf 942187) (lf 942187)) (lf 3178761)) (node (node (lf 33537051025421) (lf 1134986279256752144) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412128261) (lf 981902372551442516) (lf 46734412128261) (lf 46734412128261)) (node (lf 16846250155) (lf 127556503011396) (lf 16846250155) (lf 16846250155)) (lf 3227975)) (node (node (lf 10994736881380318601250) (lf 837769590141796392) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 990904631520952460) (lf 909834883244310596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298276040563618513076) (lf 7453367414664683094076) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3219847))) (node (node (node (lf 1188972292462395396) (lf 100066497560630) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 93694038668630720082395158) (lf 113261912113206) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104575551798932480008470554) (lf 7969903243938975268876) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1056891)) (node (node (lf 14161240211) (lf 136352529055828) (lf 14161240211) (lf 14161240211)) (node (lf 12953559227) (lf 131955086458956) (lf 12953559227) (lf 12953559227)) (node (lf 8929278100447367282850) (lf 111061815083046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326229)) (node (node (lf 120958896808090) (lf 98966515908636) (lf 120958896808090) (lf 120958896808090)) (node (lf 98531217821735768159698950) (lf 127556167467103) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194343) (lf 127557442535506) (lf 16175194343) (lf 16175194343)) (lf 3293523)) (node (node (lf 11142112669538808283150) (lf 13690830888) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7583948877) (lf 120953527591004) (lf 7583948877) (lf 7583948877)) (node (lf 16577781975) (lf 9002902928456405270596) (lf 16577781975) (lf 16577781975)) (lf 864780748316999696)))) (node (node (node (node (lf 1106053) (lf 107212853379100) (lf 1106053) (lf 1106053)) (node (lf 131954281660560) (lf 7084387489496965791790) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972369477) (lf 127552476479496) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956283577) (lf 1098986069003436100) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9887797105876965343236) (lf 13087801408) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524816023607) (lf 112162668904506) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 14496235540) (lf 68725718605853) (lf 68725718605853)) (lf 2105473)) (node (node (lf 12282159239) (lf 9297861653864642740240) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 138553095848026) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 115460666966066) (lf 16040911047) (lf 16040911047)) (lf 3326259)) (node (node (lf 4362346525) (lf 113260167282716) (lf 4362346525) (lf 4362346525)) (node (lf 8634058123378647646346) (lf 11140849702) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577896691) (lf 9003001991155533185062) (lf 16577896691) (lf 16577896691)) (lf 3228003))) (node (node (node (lf 872488965) (lf 117660831105064) (lf 872488965) (lf 872488965)) (node (lf 8929061900174174208146) (lf 7527109350565335220276) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995510293) (lf 9003001974662858768392) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 1098993765584830546) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154255887) (lf 14362894422) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550665754) (lf 112163071557696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 972880879511109652) (lf 778327) (lf 778327)) (lf 2105537)) (node (node (lf 10537361547) (lf 112159850332176) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231151800) (lf 9298239989218691383372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1117024664621465828) (lf 108864268189756) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440961)) (node (node (lf 8486322024707295297670) (lf 8855401011470265925660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628109) (lf 14497079384) (lf 7315628109) (lf 7315628109)) (node (lf 112434676557187077582258228) (lf 7748515317645549535288) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3539313))) (node (node (node (lf 10134560903) (lf 927840490224205876) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025331) (lf 9298086853637220974644) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108004270019068054) (lf 6789149493632830849036) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 139105067245789)) (node (node (lf 9731956877) (lf 113262784577614) (lf 9731956877) (lf 9731956877)) (node (lf 35738222026781) (lf 9298086860234290741312) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 1044953867785797652) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 85835946946058649289785356) (lf 9150666003643397701648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681115943859833552900) (lf 8855419057754612645974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727060930637) (lf 115462009143366) (lf 68727060930637) (lf 68727060930637)) (lf 3195211)) (node (node (lf 11745452171) (lf 100061195714600) (lf 11745452171) (lf 11745452171)) (node (lf 120960037978252) (lf 1044942872669577284) (lf 120960037978252) (lf 120960037978252)) (node (lf 1135043461982748852) (lf 8560172059089269456956) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 3441021))) (node (node (node (lf 2885787659) (lf 981891933365026870) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 9002956940865608237068) (lf 138003542139091) (lf 138003542139091)) (lf 1007711)) (node (node (lf 10182836931262867980292) (lf 1080981571400237142) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916399665309) (lf 117661569302606) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047258181) (lf 127554489745446) (lf 7047258181) (lf 7047258181)) (lf 3490077)) (node (node (lf 778273) (lf 7084369465202851627036) (lf 778273) (lf 778273)) (node (lf 963883583311200390) (lf 76972189450252) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040943791) (lf 127557845188696) (lf 16040943791) (lf 16040943791)) (lf 3539285)) (node (node (lf 11745452199) (lf 14630469672) (lf 11745452199) (lf 11745452199)) (node (lf 184725470298188) (lf 9126969352) (lf 184725470298188) (lf 184725470298188)) (node (lf 2039929) (lf 909834884116725828) (lf 2039929) (lf 2039929)) (lf 107212048072720)))) (node (node (node (node (lf 1597573) (lf 1116982328255512604) (lf 1597573) (lf 1597573)) (node (lf 92487031301390908245950482) (lf 112161863598126) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045651) (lf 7231889363602151653384) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956185273) (lf 8117513259410799607882) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86321394720907) (lf 981890282822516800) (lf 86321394720907) (lf 86321394720907)) (node (lf 66524279119913) (lf 131953878499386) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718491165) (lf 16375513108) (lf 68725718491165) (lf 68725718491165)) (lf 8658034801)) (node (node (lf 14564139159) (lf 98965710602256) (lf 14564139159) (lf 14564139159)) (node (lf 1564859) (lf 927853679062138956) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 134152364916786) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 352291) (lf 131951865233436) (lf 352291) (lf 352291)) (node (lf 6241755211) (lf 11946156082) (lf 6241755211) (lf 6241755211)) (node (lf 16577880275) (lf 9003001993354556440618) (lf 16577880275) (lf 16577880275)) (lf 3178857))) (node (node (node (lf 4630618117) (lf 878300895061114926) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579221) (lf 864790090139303988) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 91268860657676) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 9003056064037875679324) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745239183) (lf 16644333688) (lf 11745239183) (lf 11745239183)) (node (lf 138001394393267) (lf 119859653066816) (lf 138001394393267) (lf 138001394393267)) (node (lf 1802456) (lf 945863679390810132) (lf 1802456) (lf 1802456)) (lf 3219847)) (node (node (lf 14698111123) (lf 119856431841296) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 1117005965339295822) (lf 614467) (lf 614467)) (node (lf 136355549880548) (lf 120958896275516) (lf 136355549880548) (lf 136355549880548)) (lf 3178821)) (node (node (lf 57728185999369) (lf 11677319208) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458639373) (lf 15570821224) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028083) (lf 9002893914660080746552) (lf 139104933028083) (lf 139104933028083)) (lf 3342709))) (node (node (node (lf 13355835527) (lf 963877534721294388) (lf 13355835527) (lf 13355835527)) (node (lf 1098981675520925874) (lf 7084387493895012302902) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 66526426882133) (lf 828739304498331660) (lf 66526426882133) (lf 66526426882133)) (lf 141304224719037)) (node (node (lf 1204243) (lf 1117005968225271886) (lf 1204243) (lf 1204243)) (node (lf 68723570860061) (lf 8043744292016778559552) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 1099005860212703252) (lf 1990887) (lf 1990887)) (lf 3260685)) (node (node (lf 85837127663780156267462668) (lf 10469310492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026932878448541828) (lf 9298239994716249522262) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788191944845590604) (lf 13288439878) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3342667)) (node (node (lf 8633913991695749628042) (lf 102260219002920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 990907373118521426) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 909830486070214716) (lf 8121147447) (lf 8121147447)) (lf 3383707))) (node (node (node (lf 10403029131) (lf 12483584058) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669479) (lf 9150503894947532996662) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 990868891083964428) (lf 120410684874907) (lf 120410684874907)) (lf 115457138689183988937637950)) (node (node (lf 83418980840616371454885892) (lf 1117012565295038554) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953559221) (lf 138552290541646) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 101166478721066) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 188431) (lf 102265050841116) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 882782499154460684) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 14764834908) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490135)) (node (node (lf 16040452263) (lf 1117004865827602472) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1098953083653881864) (lf 1728595) (lf 1728595)) (node (lf 66527500640313) (lf 8560235113882099269700) (lf 66527500640313) (lf 66527500640313)) (lf 878297595318222876)))) (node (node (node (node (lf 1597575) (lf 107214597963816) (lf 1597575) (lf 1597575)) (node (lf 133602945179827) (lf 138550143057966) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135158293) (lf 7748515291257270468616) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854497302812229816) (lf 1098989367538319434) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86321394720901) (lf 13690830883) (lf 86321394720901) (lf 86321394720901)) (node (lf 12953526455) (lf 9298077849736501100602) (lf 12953526455) (lf 12953526455)) (node (lf 16980353243) (lf 1098969576328445972) (lf 16980353243) (lf 16980353243)) (lf 17249050865)) (node (node (lf 14497022102) (lf 7084387473004291375120) (lf 14497022102) (lf 14497022102)) (node (lf 11806208975238779568160) (lf 981896874993287244) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66527500754985) (lf 111063023042616) (lf 66527500754985) (lf 66527500754985)) (lf 3391803)) (node (node (lf 1466531) (lf 8855355975473992138780) (lf 1466531) (lf 1466531)) (node (lf 59928551710789) (lf 12617244732) (lf 59928551710789) (lf 59928551710789)) (node (lf 16309182643) (lf 7231970454783723536440) (lf 16309182643) (lf 16309182643)) (lf 3178861))) (node (node (node (lf 13221601413) (lf 107214061338670) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412501) (lf 12080283700) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311441748167) (lf 103363488743436) (lf 119311441748167) (lf 119311441748167)) (lf 16846119099)) (node (node (lf 11745222791) (lf 927853686511222860) (lf 11745222791) (lf 11745222791)) (node (lf 138001260044443) (lf 918839882737614912) (lf 138001260044443) (lf 138001260044443)) (node (lf 876645) (lf 1098986069003108372) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 8043618171440365453450) (lf 9298077826646756917264) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 9298122896727891165262) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 111063828348996) (lf 7181262891) (lf 7181262891)) (lf 3293509)) (node (node (lf 1333122668064743432) (lf 864790088797028392) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 112713566560397) (lf 16376127604) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028021) (lf 9002956965054864048184) (lf 139104933028021) (lf 139104933028021)) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 864791194952532022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499191) (lf 7527136373262611120182) (lf 1499191) (lf 1499191)) (node (lf 1777879) (lf 8560172032700990390284) (lf 1777879) (lf 1777879)) (lf 1153060609606975676)) (node (node (lf 5570453523) (lf 119859854393428) (lf 5570453523) (lf 5570453523)) (node (lf 68723570810909) (lf 113263388508236) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 101166210285606) (lf 1925315) (lf 1925315)) (lf 3178773)) (node (node (lf 121508719730843) (lf 6862972507520915324956) (lf 121508719730843) (lf 121508719730843)) (node (lf 56630687883271) (lf 105012488036360) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584210991) (lf 13556875338) (lf 7584210991) (lf 7584210991)) (lf 3260753)) (node (node (lf 1548429) (lf 918839882200645672) (lf 1548429) (lf 1548429)) (node (lf 113813011087502) (lf 1098993770618060882) (lf 113813011087502) (lf 113813011087502)) (node (lf 16712130775) (lf 8560262131081817030716) (lf 16712130775) (lf 16712130775)) (lf 10939433027))) (node (node (node (lf 13624270987) (lf 102265520816186) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925142) (lf 8043744286519220420662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020867820175514) (lf 11408850964) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2105535)) (node (node (lf 3691175943) (lf 1135039058432458864) (lf 3691175943) (lf 3691175943)) (node (lf 16980123837) (lf 16643981396) (lf 16980123837) (lf 16980123837)) (node (lf 1892455) (lf 118758665027626) (lf 1892455) (lf 1892455)) (lf 3260715)) (node (node (lf 1269911) (lf 9150422815860589019164) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 778260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323242088) (lf 16375513196) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3391835)) (node (node (lf 1581231) (lf 136347495596072) (lf 1581231) (lf 1581231)) (node (lf 102158438002440724053245970) (lf 101164197019656) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643491687329514818043960) (lf 8560262135479863541828) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 837759151358033948))))))
set_option maxRecDepth 524288 in
private def p23235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1002783c3171e0d0d6619d83589dc30c547704ee983363ba21adc33b06b53bbe0ce8eee9dcb0c5c7724ed785463b5a74ec5171d393b1629f8ec49d330cfc74c4e9b867e3a6a746c33f1d1939ae1998e6a9d130c3c7444e93867e3a4a743c3351d0d0d5e19d83569ce313e472b41fd863607f271ec33f1c790d4e19d835287230cfc1c8438b867e0e2a1c4c33f071109f618c827c85030c64140428386320a0a202c34108090b2618b82c885870c5c16142c1862e0b020d6c19b035906a60cd81a8835f066c0d745cf833a173a114c19f045108b60cf822c881b0d0420644078682101a0d3c19b034d0dce19e837284f70c6413d427f863209fa118c19f046108ae0cf822a845f067c11741d7833a075a1bac33d06e90dc619e837086db0cf41b6436f867a0dba1c6c33f07190e3e19f838e88170d04205432f862a0cba723c33f1c8d363618c8e709b1336342148d889e2b00e41a64f13985e0d32779c4d70b8d1bee3df86fa9c9b0424779811c8eef1e2c3bb47178f7e1c5a6f9c13102c5327e06d8ef89937326c64f4d878dca1ed205fc19f0c6a18bc11840bb817e02ec015434d86660d326c2c4d9003e06aa662c1391c99327664e84110856109c65b4c9d993a107c20d8cb8993b33142198df288130d042044c999932361c2198c9c993310ac2138c9899373c4c64d84331b093c4e20f841b19313c460c782cf024e054a787c41f1be937de219841f1bed3c3609d8f0b8166062a378c7350de13c26095862d07f211a2783c63505850d6601e83589e0b14342994f038ace15942734f018632041c13d47bd8f7e1ef277fc50d0a5d3bf665f8e03082637ea77dccd51c1210747154ef9866600e407a8c2f069910262cf84089def04bc04d81629deb1a7c32f4ef393a23ba46c5c5e708a1327e64f8d8b083a3622778ccb31bb610746e9440981d21022777c33f0a92139a1adc03f06b50b1618b82c49ddb05fc08d47038e521c0a775cee71dd301440d64ee78a2a14443464aa3839a0b0a10bc199042d26a64d48aa3059e2b4a772c63505893b8e7718c8d082a3242771c42f083a3592770c6a3065d3b7e1a084088a4b140402385251dbb019c366c79b0f121b3276dc1070501379e6f383d31be13b660cd850d03513b5e18a82fb065d3b5605781ea98db13240d286c50f290b1e18b82c698d30c5c31a82c682d304c40b44c5b8d2216a432545738ae615bc27343b5832e01bc0e543a38d5612f21cec3b5073a31741cf8c76873b0ed41d1839d18c10e8e1d183b598da31a41da8c5a9bd70eb41cd8dea9da714f40cb806f1d5e072c768ce590da13b3e34086790c453b36349864a9d9704242274e55866e14fc72a8ec4874b0e941d08e069d9300dc7614ec782fe0472762c19700e6072a761c4f3069d1cfe3c4873e8dcb1e243724ec18b0616043464ebf8cb61722617c7410dcf1ca43734c29985210c420c8c2a985330a420f8c2e9d7b135426b864093a3145c4e84ebb81da054a75cc0b907c13ade18a86af065d3ad635784ba9d671a541914eb186660eac279834a9d5f01bc3d14ead9d2a1a743464eab8d5e12f230bc60b0c2e1a32754c42b01e93a9e03981c88e171f143854ea581720352751cd1b0362338a750cd4909e2352a135c31104d53a7e019834a9d3b09bc4e84e9b80f60e2a74cc133025e0e2a382c7d70e093a5e0c480d48dd71f34375412182120482745c5d71d153a56318862f09cd06ae0cd81aa9d2701ec1c649d183362742748c545071a0e24011863709cd3a3e094846a9cbf030c72f4e8d80f60e3a745c3110346157c0f5817704d93a26316812b055d3a1e282804b06c93a1604084db09b213540eb813500551b263e386c89d07011c03346258c6a1a32310c6250cf61882740c6450776155a3d1c02f0766032c04746bb8e7615f435d87a30aa539fe264879f0f8a1e3273ec645086216ca73dc53b0aa539e629e85529cef0d2c2ab8e758e7639ce3dc87a29cdf191c2d946fd9cde1bf2738c5eb022209fa3a6c74d1cdf1f1439b4e6d803200440364e6b89ea00e4219834e86b70f0c1ad4e69883e037407b4e678bd604442274e658e9a1f143684357807e0d5a731c14d07760252730c6010e2a1f5c3dd45598c6611f22aac33f1cc112fe2ac84bf0aa939862a480850719396e27385770b221a3237bce5b0ded397e2ba83e08ccb15d41f2435586760d52331c6630cf2199237cc107053a046a362c6c50df1394e72986fc9cbb1f143a6474386760d6a359c6b30e85396e3e287968eab0cec3aa4e598f8a1bf23ccc7450e9d001600280010a7a07223b2c10903151af635e87648d6f1adc3cc47458d6e1d1272bc33b06b139561bf86c18d821c02729c7c50f3d1d5627d835a8d831b043aa4e51988213e46244e4f8a061492087c10f021600aa531c105020600aa4f1c13308f9274602e81ac864b0c3419245cf80fa07c40eb45c98b9e133c2e449c993920a54143829313a127264e48a630512278a4e4c28b052e2722723c12f02660e3a722ce451b720ee46d64e45874e0e846da4e439c8639147238d3c9c9b19fc33c81d3058d390e7218243046a345a725c8c707f22312724c67f0cf204c41624e4784723422722cd191c8734ac11e8d069c83015402c818a9c7b00fc71e4e3f9c7e39040178c309c832fbc71fc031006a2faa71ec3bf06b5) (q (ReplayFast.packedGroup 6 0x405e06d80dd172a3f645d54e9f8a7e3a7c76250158dfa0d2a803cbb709de2e827fccff9200d404e1e9836294fb0a3453e501188da1012807c433193d40362f98a46a00f401c5db500b80f2075a804c06f011d401e345867f17422eec2c2857d07562b9a802c3170636400e2a4808503ad3fe65c6831906363fe426581a8a0030e642a9478d8a7a1e327ffcff517193ff637280f69ff714fc1bf4ff99ff22e323edc0db047e3f946c387da9fcb13b411f8fe489870d9426183fe8e930ffc35e87488d6b1d1435a4fe58b163f927fcc31906361d0c00781a69fef145c02e81ae9feb0c6418d8ed89fe700640564ff19ece054a1b0c50106c13fbe2368e8c9fdb10fc7f5c05306e53fa6039853f07013f9e03887a2954b0b3c16e8aa49fcb17c421585b09fc713ec1ad4fe18756155a7efc5930b893f7626b85329fb713e41a94fd9862e0c647ebc0e90b3e08c27eac1df04b90d5e27c83569fa703d46c385b09fa31654115496b859e28c24b2c06f01250ed629e83b492c725944b182d112d53f3e2808fcd808e0d927e5c50b06e53f2610b870d0dca03d27e3c4fb06b13f1627c83589f870c6418d8fc180a2069a7dfc2db0f713ef6187862b0f213eee7dd8a3305a228b27ddc2d505b62a0a7dcc2d102021764109828704d61ee438a872a8b3316742cc464d8c5619327dbc08d031a05527dac109097219ec2284fb382fe12027d8c10902393ebe09e863f08f93eb6353861e9f5702cc05a802a9f5304bc0968fa780d601a40154fa5824e18ac1574c6985ea31a27d1c5e905053e862ec810104d91c8638b87208e3f1c7c3ca4f9f8222114a7cec5d50bf937ae6f5839c81c7039c071818a9f3718a42438ecc9f331a54314848b1e9d3e5e18b813103153e5609882c69f2724ec58883eb15e93e1e2ba80c307c53aee0808f868a6f04a42448eba8a6b14d42658536834b01140d24f918c5219327c7c10b04f505a605582f302d13e3613d85e5045d3e2e1098e889f130444228471b8212114233bc71b0ced11ee1a0833f08f53e1e2ec826a9f0b0e0c23f4e8f820217647474f83826e062a23fc6790cfa11fc0c083e09f033cec0aa47238dde1c8a7bfc12908d13df636d87409ef71afc38046b78d6e1ce26e5cde1195e10cc6e54f79807a0d527bbc107023d3dd626684dd0b953dce27b85ca9ee31ca42354f6f894e3d527b6c29f1d6d3dae1928f6982aa3d9e37787309e331a8478c4f6580d600ac09681629ec7042422942b1824e0ac27b0c12d025e00aa158c2d705613d7e27d85ca9ebb19ec34086608b3316643464f5b806e024a7acc633093e19827abc127059e0552796c2dd1e590ac631582b09eab1aac25d4f5389f6395a7a8c6951e9f0c943268f4d8f661cb2090c45f02413d2e01f83549e431a847904f49830a046a7a3c62d06f211aa7a2c63f09013d0e050809900553d06083827e9e7f153c3498497025218a41bc864d1e4611aa79ec77d0dd13cee37887d29e7304ac2354f37830a047279ac50d1e6701440d54f318ad61612797c50d03553cb634a83249e57145c1b94f2983020352793c129091e3c96314846a9e471ca43e84f21894a12ea78fc18f1e3b1a6c1924f1b894212ea78cc4a909753c260ef83ce9dfb13dc29947af8e661eba775c04f00d93b6e09486291dab0fe42344ec98ac607aa761c50b0a653ace35e873c9d5318a42344ea78a7a0ed474fc7030de9013e026804f03153a4635f86f29d1f05f43c94e8b8ad216123c1c6290f053a065f7841f182539f6074859f045d39de1998e769c9b066c7264e6386323b6a72ac19b1dd52a8e1488e8a8fbb327477e47db80623aa23ecc0351cc51f5e2788e7c8fab13c474047cd895a3c221d2c3a707491f2e1dc8ec88f8f01cc72a47c586263b523dfc31b15451ee61868eb28f5b0ccc761478b86663a7a3c4c53f1d4d1e0e2568e8e8e6b0cfc7484327861a0c9a0f4c31303d1071e0cb81c68397065c0e541c9832e07221b0c33506c10d9619a836484db0c4413641a5832a06920f5c31303d5079e18981e686ff0cdc1bf4269862209a2133c31104cd07b618981ec8433066410c4323861a0c8a190c30d06410c7e186831e86970ccc1a5434986660d221a7c333069d0ffe19c83fe86c70cd41b14367866a0d9a1fec33907f9100e19c840288cf12b4233446b895a11aa399c7350e651c6e39a871a82fb1e2c0be46ef8f161bba394c78b0f051b763c586dc801b1ca400647278e521c9a36dc7290db51b3e39486ce8e1f1ca438746bf8f121afa36cc7890db11d9e3c487668e131eb4384476d8f7e1db2389c7bf0e251dd63df87748f671f343e5477f8f9a1dfa38fc7cd0e3d1e463eb87908d871f5c361477d8fae1df23b8c7d70ee11c763eb871c8e2b1f5c38a47ab8f561eca3c3c7ab0f0d1d763dc875c8ea31ee43a847258f721c9236ac7b90da91dee3e3877a8eb71f1c3ad478d8f8a1e32358c7c50d611d863e287608cef1f7433b47958fb219da3c9c7db0ced1e463ea867689931e44264478f8f1e13223c6c78d09911bd63ca84c88de71e4c264417d8dea05f2361c6f302f90036361800c8d7f1afc00646b98d72003235ac6b500191ac6358800c9e2f0f3c1c742af861e0aba158c30f056111a62568468887712bc21d443d895e10f21bec33706f90e0619b838086f70cdc1bd44018672) (ReplayFast.packedGroup 6 0x35f46bf8d79177e133427484cb0a4e35841c7838d08ea16c40db81b51a5633cc0d681ab04ea030c0c545b18766279a293cfe70db61ea42d8408f80e20e9c04743fb99260fec5f74403822e062a1fdc4e9099630c41fd8c95192e13342658417191632441c7838d08ea119436c83d10b12132c35a85270f3e100c3d346d996fa06dc0da8c8318fa06b40d581f504ea062a35ac3d10f2e1e6c201c6b30ec21b643708c8906e610dc3e384028a4f13a41d9857d097e169c2934007800e1e8a1fdc3fb19290dfe1cd837e87f70fec72e879f0b610fee1d3853b00e20ce428f838107a20fe41fd8371191214040238365113e1ad22d8c53b0afa4002200c9c7080230c44af8c948a3f01c429d8a0a880300b40098011001e283c2008beb12be3042200c4cf09d2132c28f84010996257c2d846e18a02011c1b145b18b12037468a823f0dc216c237ac5011ff11b860da8cf1035a097c7e44401899610040db81b512be34a45188cf08a9b091c737814b0f6a1b947344401899613a42c480dd099e133419c86e10466091c122822d045e1c0c3a587690f3a0ffc200843708ca0dcc1c7870f0a02011c1b1852311522b841bc86f50a9a357a387c2ab1a3a34bc6ab8d4d04de0acc1d38ce519f623042818e9e8e070aac12f87030d8a0694387826f1a5234641da82b319ed1c3e1558cf1076a33841598cda8dc3132c06e85b1937a162406e83ff086e0dcc07a86e10d92257c7418d568a3f147c19c85890e1e312c51185b0946309bc0d645b18b121edc2d88e6f0be630fc61e824d147d288e19c85890e1e03744b64a138c6a197a0d2c50303491c3e1198247048a08b41178c4b187e30f412f826f056630dc61c81950a0606d4022853d18d9147e28f823f1875147e2c480dd067227ac0da8c371876312c0d681ab0332097c0f7821718721c2c387853d0f621bd428f85b0941f31344af8d7e94170e9c1bf4a0784de08b24ecc54f15f9271e6bd895f1ca126f63b4896d8dce03d24afc3b315c11f1e00587a28f87042422647a587720d2a39fc6810cf61c962e1865e8e1b17ac7cf470180320e32371c1d302720b02342c6990b0f0c8c0a485fc8a73094c2e4434f9e5a1b0c395433384a6185475f430b831e3daa132c18f0d363daa131c39f0a76155a10cc0db01dd05f630a85c882931ccc3e140438d0a2e545d08b711fb22e647f0804316fa00e40a4841d086610bc2148bab177e2ecc5d785930c2a172c2e484e9099a190c80581e517762e445d3853d073e39da0a4cb9d04762e845c6831706320c6c0be8b91055a281c0a48a2282fb2e7411d80db069d05260d189bc8087010c5be41458f561e92021c233173a2e645ca818301b600e412d81450282059c15280ef0dc6010c73987250c862eec39f8b91055a0b8a021cbdf177613cc01c80db06662e340ca82ad0a7a05242e284cb099a13dc5db850302fa16345d581e5174e0e7c0398ec50f8e1c041e886bf0086012c1b88ba483cb0f047f7417d84321c3c37a41498072036c2c3859304322eac386841d1ff905162d08039173a2e64518841d08522eac5d785930c2a05145c8900520162e9c5dd8539099a0e7c27985c50c8639da0a2cb8d062e0c6418d82ad028a257c4b681a312a505161568b8d062e0c6418d8315029205140be8a0b141e284c13286990bfa1f0c399832682fb2ebc5cc8b61171a0c5c18c831503ca05f452b8a5b0d32046419389c716d21cbc0da87bd0c0505f65c6830b04c6068c0be8731062e0c544e989d9205b1a641934a3181b608cc81684c709822eec5188b9ca05b2e7411980db069e2e44156803904321c3c816434fa00a402c5d38bbb0a720e7c279834ea05b1d045dd83ab0f593f860ef8b709fb32dc45ca828503be2e7412a8235171a098418b831914460ab40ed8b9097bf2e448058a87899a13742e2473f89e640148058ba70a720e7c2ab46859fb240b45d08b7117561a14119873f177e09445be8bdf083a2df45ce81db17222eec29e8a3187560d3e01c8317062a0d3c3a0873b0dce39cc07b855705ba1d9e16b8a868e7f2eec7ec8bab205a2dc43428233174228c45be8317063208c406b801b0e7e39bc3b3473f8836162419987b10f6a1eac3b083ff086e3f8439f8bba9fc32e340ca853909aa13241b98505174928c65dd8a31202e2df2518cb7d09ba3f645d5841b0b1208cc39f87b5146216ca39fc5890e7d28c6323876783be2e72342cfd917562e8418b831906360c54114822b01ae00845be858709ba16540eb8bbf17221a14518830902c21d9c5d98645177528c65df8bab17422df43218767977614f4518873f8e7e1d9c1c98e6a94631e9c7f04767883a1d9c39f84011cd611941cf8e8d174d1a165df8bab17422df45ce868514622eea342c6850cfe197a518c43300720c5c18a82470c8e39bc5188a390f6a0b3c7fe502d974213cc5dd5013802600840564fdd899e3f725efc0d717bd39be20f85891cdd402e18b831b20153ffe18d8315041d3fe60239012971b3fe45c6868b0cfe3ffc2c2831b062a40a2815c0650d9a148a814c0a5041d409e2808522a04b1e9c36c9008a0471e641bf4b8d971a3ffc7e1868b0cfe0c6c18a8e9720431614107501f86360c5474b820ea03b164c76f4ff9971a3fd47fc501b89ba075a80cc6110a592f7e06e831706323f64118859517bd))) (q (ReplayFast.packedGroup 6 0xe761ce8deb074a0eec1db8dee950b1a541688e811e4619324c5c2d51509247e25283ce920f05242ff4905920a241c16b891e8e330b4c16a898a8e131c2438c5085807602b2482c2d105ba24127dfc5a90d22064414a8fbf210705247ce508185da0b1a82fc68320be41e4781507f81d2102a83ec49f0cb93f661768fd884ff086c13f82c4a0f7175c1478f46a0f30c0c3924e5b8a86396a83bc015004602b27f9c00f1fe541d629e8e76a0e70b4c5415059a0e63702785c68b20b241c4785507398aa0ee46d95071810241622bbc4db09c215da837c6990645418e19e9062a0db0b3c550506b85a225da834cfa1160d419e2a78e3886eb143c1ba50658b2a08b2831c33f207a418605c83de9e8f1a647a340b5816a017a540c5d50bae2a0282cc54303ad2b6e287836c9513132c82c498795b6261c16b8a88a0bf0c0c2dd8ef493030b3416c82db1301417634c869b1621416e55a8abb08ae2aca82cc4cd0aed410e0c782d91ed2410a82bc5d50f7140f626c903ca0ab15041c650538d3240fa828c5d7207d413e03b80750315413600780110189412e272840a84ff05fc13f5049833e0a0a823c2d90a6d41162838530a087063c16c8322843f0a7410f47b9831e0b743dc814920650c1625483050cc1410626b84dd0aed40fe2588e810c5a1e527decfbd0e553cee24a8f3aa07b137c2bb42ef82620bbc81dc21b058940e63e4864aa06f12bc73986290f2b1dfc3ca4a0f8ae2283a81ac223058940ce34885a70bf940c604a82b30241112e1a0833d089519a60cf83410b3e139a10fc21f1e81180e316812b08d117fe30186690bfd40be168862b204f169c325500b818a062a802c5ad01da10d2800c5ab0b5228027fecb15160216ac5244b31966216ac5264f3b8c963cec0a94ff98b5a291a387c4ad0e1d3fbe010801b01893f9e08882829fc3040421e470f86221c3a7e1cc931f8635f27ecc23104b13f2602983de9f8708fc68946778622176433b8fa09f6b05fc1414fa58e2e09b2032c04700ca409a722ce4518ae31441cf8c529f3f04f409a840a9f3304441404e619cc23e82795c0e51e553e260c782dd0f713e167188c71077237fa7c1c77f0e5905b6071840a82b3186429a415782ae05b40ac47258d0619f4392405980b206b27bec2a70a693dde1e183549a1b08fc63f4c899ab2322411f8d0c9ee339f41414f6b9a92312c1d08d5e9d4f3a9c6a483ad18953d5e09e82c89e9f01740d546f78dee148a07ac0f518253d1e1918f2d82921802223c05b088e0dca795c2b5045d3c5e65e8a5b19ad3c3663e8edb847e337276bc39f0f15025622f871a812300c460140658d9a0192000c09500020242621c3c11d2531066218d3f074e3102621c3b9073e310a753c3ab07663102159c05306e103de159834a812703dc005809292db1a544b64753883e1d4a74fc5411e2d39de2798e768f4b00dc3d24e83853a3dda72acfc31ca9295e0728a5686bf0c5c1af426389e6098a740c12b1e8d39ce2448eda834b06d40d24e6f88be3ed2734c2d71f4939460c78f2c8f13065c3c44d878d463b5a444cd871ca2222416788189ca30b4416e87fe9b0f21d444e82d710013536037853d039133ee236838e99a717ac7c44c8b89ee18447824c6d8a0e14243464c398b2a093c2e546b58a1a1ad2617c5d704d52f7e0e686b6977f12847aa4baf80b60dba5d5c17f02c92e562a0839096c3143c1b84b4980ae062a52dc42d0866334a52bc183146316641174a238172062a507c56d09cd282e24e8f850975271e0418475071d26f67868f831f4d25b624586291f223e643e8816d1ee125960c78f56842f162c10b495f849e08b2460c7710f750f5e1eb8792913f073463447d7859e03da3e5c26f05511f1e02887ad8076034c03647a7807e395a35dc6bb06951e8e2088b488f1b065c275878c86c70f4c1b1479d9efa0d2a3cdc04700c51e5e4b28f7d0f590d8e025850506c51d4e2c487531cd11e3e35c87510a3d1dee4b687408a9302142a483908ec716541174757806a037419c841d01e21f2a3a9cd870b6503c661780f08e971dec39c471f81ba1624748470f8c5a1c7c7c547038d360c8236fcf4d0c951af6029836e8d6f18fc09e82c68c4b1a543148f4e8a9b017479544c985e23b921afc69f0c490ace35b852281eb2ff411f8bee801b00f40068c12805b142c1b8400d8e06107c2c480dd07f600f401680130672003426b84ff182213c42a68c01056603d41ff87630d7a1d843a887b10fae30341de8c070a76147c26483d3032a301428b8bf881eb107c2c480dd007a00b4007843701ea1ec43da8e5d0dca39a40a68c0d077a0d7a07ac437007a00b400787d701ea303436f83bd1cba0d7e603851f07a20f4c1b78c04856713c4119823f17fa08bc15582b317f6065c753400d807a30442788703083e162406e83fb007a00b400783390e1e1e5c60683bd180e01c43a5851f0eae1d4c3a886bd07fe10dc1b988a9180a00341af878e8f2f107c06e814d0faa1e9c37280f08e970f441e9837118091c3e0168703007a14f45fd84f10a9a07646004703807a2fba1fdc3fb06a51b66352861b0b631a1c2c245278c6611e2200c549071d0fee01f803d068613ec1a884f908023a040078011005a0fec29385b08d6b07bc0d545b1883e3132293c00f002200b41fd8419083e) (q (ReplayFast.packedGroup 6 0x43c6375872d063d43be2ee85db09cd43b608382a1023d04462f5845f012a04447a7829d1ec943ae1508e629ccb023c732851e9a1b343467a4bc380460e3a5bacb75075a2f0a874c05b06e5439e2ef84508f2f0ee43cb50e5807e39c2871c5ab0b4e2922870c36d15b6437e289868ca1ab31b42965001a0022812869cfbb21a5281652389ff0b5a281263ad0d5040231d286bc19b03f931d62538eb518e9432e00a801d00d931d686a80ab094e3dbc865846308be12ec78c867d21ae05a40b5816503b20604099812f025a07f41e584070a9a0f8c1c884dd045e31d4796ca45122e35961f58a3c98eb172429a84551f86418c83d90dd21be359463a8aff0d263cb2831d06313e9437e2908c74a1bb2c542908b12a197129c25b4e358996395a63acb1115fa2c1422b90ca8eaf334463a8e351c4a1d5c70150db80ae0dba86ac0ab094e43540b581651e123ca419d8fa909a60d6286cc1910649435e180816aa1ab3dbc868820ea1a72af41668a9aa1a302ac25382fd02d5433e24383f91c554336083811aa1972ae45828939148a3efc58950b9a07a0f7285bc593080941ee576893307d62bf2831d063138141e6036804d00a60f8a831c9ed13e624447df89dca07b0dcc02b83e09ee3014c0364f2d9e5a121c49b8b0d13de2adc58581910b4e2a0614c8a809e5b2af4589893d13ea2c545848191053214842ea8f239e5a0c9a770c54507110abe17c82a3065d09ae397872b0e2e1c74157826a9cb71a0c33c8584822304446698e671e9e3dc26dfc2ff1dc12796181866293a714ac2948e949367041c14140f988c603ce35384bc800703e400180f292a70b444a9472593aa255c16789dc8aef25544f282d713a50c1616889b285f719f425e820b1cb61a1c1828069216e36fc731820108aa41e433e86830606197c1ac85a10cc2297c79182fb20c61c942bb8f99094a3c2c62b890795d22abc4f38ae7131a14844834f999f52058a3d2c4f30f493dae0e990b8843f179410f4f658bd63e627a7c5171e9d29de0348f6494bf1a0c33e85071ed6197a4e6c9cd14ee297c5624a77851a0a6453b4907831e241a52fc29114bd3dae2e1907a9e173c2c7b58291053229727b5ca6f051a2aea742cd6f036633aa629c3b30732314a620cc411ed5315e62b83ab0766314262bcdb5075a315a6d6c3991b59396e10583050d0619f418190790cbe044c865867d00d201ac345868701a6034410081e1031640f42bb8e851cb5432e2ba90630e4b0c14181872501a643260ce81e0837b06f437d872ea18f23bc47a83f911c543162a08388a187020415c80e5027d2d860298b60a183044c0c550bf8fba3274214840f19990ace28783d9056542f6028909ca177020c23b813ea17304e4840509ba172426c64b50b9883610cc64650b781a60c1285ac3031de9273e14789ce95232a4454783e7152d42ce4c7899707ce2632264c14b19250c16182908f060a42cc181830503c21a0c33e865f049e080426450b39baa0472856d0ad1819144628881a88aff15fc8434f0b93ba27cc14789ca8993045c7858f29099142c614e8230939b27dc4ef828f13993b466948c11036233c2633c3b30732319a757ceaf1da235323d7d0a7182115fe3d7857e9ff701cc7fd42fb85f63b82748c04b1d2142be62481b5186d42b66ba81b519d935966b28c91083e35e2855ca63023542a66ae81b519cd429e67881b51af53396022804719c942966518cab08363292851c0dd083a3be237fc7ab0dfd42868508c0f17f206cc5ff50a1a14206dc0d88ceea143337c0da8d26984f0e541d58c26a13f13cc2778d7aa13b14440d54dbf8a2207dc0d54c25984a10cc20e8dbe984b36dc20f8dae983f012c0ca80731d212fc660f8bf117e6106c5fb4c1f983e10cc20e8c2a983f309420f8c1ea13710746b550999a8e338c0da8c02a12f300469c81b519c1425664d81b51bef35f46fb8c92a11b3504643841f1a9541ee2df8532a0a3063c2ea82991e8d2a062908906860b02941824a6785322aba182c20b060919de167908c860b080433e84bb093e120c25e8455060a1a0c2ad9063040e0c0c0ed90790142026432f845f212a425c2bb8a63023616fc1428c39053a3c1c8288a8114ce12c41f38ae5142e2ba45328ae3155e2a3c31681a30d3219da533cab1131e2bd45338a91031e1484167907a95032a0455c505193ce27cc4db89dd13d227544e589ef0d320c4c82850978ada3a3483050958a1e2b6c1b9801d0e49388e013819f1e0e04fa700cd01036a336a6fcce231c02383c2088df89c47388c20784271c5d388e71a841b1c4541fe2cf907ea127095432d8258a0a713cc7504a81861a2c445408af315ce2c2c8298a96a12315f457347258d0619f432f87250b76283a847cdd502354236093830aa117315c1cd8db8920f1a644838326a113038c20343058d0619f41824cc7998e106c65d50878d360c9a7ecc5d704d115fe34d857e9e4719f434385bf0c393a2634d857f0f5e3c726eac18501a937362ea843a872f37341d483971b8d37366ea83951b9937be05283c8950b122c54244698c5204a42478468955b08c412d49b586061a0c33e865f20f216ec2b9497f936a0b4416e897e936b26d41678aac9bd73f6412e492d8cfa1c8e22f84bc87770b4c74487230a6d0ede482892c874b30bc157c171055d) (ReplayFast.packedGroup 6 0x2f42049c37b097a0dec25b837b06fa024c35086ab1d56079433a84b102de1274250817915922ce459a89a1162e153c10b417986fa128424e848301261a8435586a70cf20dec7558bc10cea12c40ba817902f619ac159873b070a153c1d98acf168a269c18585ab05960b3c5278aa1027a0b1410d86b717be084453d81c114420a3c617870903d10e162588bc10d4e1a8404986ab0e760dec75581e5070a2b3c5a289f90cea05bc14c857e870b12c45e086a70d42024c1be849d05661aac39d84a106f63aac0f283848e772d0c2d38b40897f0e641d58bc6870b19d4258816f0b4e153c56689a5042f0b74744409381260dec1be84bf0cf6112c1c286ab0d4e14b410b438589ae136c1b48384842f024c355837d14161a845e081e506f612fc33e86a7042e2fa431dcb0113b22b8210bc21707ba0da41a9852d0c7512fe1be837b178212c425784bf0e7619f435386ab0d422cf45ac8b5514162ca41f6854f12963ae425b846d17b61e8c5f2473b86f612f225fc37b097a2f0458c85a70e760df41bd84b1095e1aac3508b3f14162cac25f82171d712c662578af88e770dec33e84bc897f17bc2d384bf07da2d5a24dc2a7041d085e24d873b08da085c215841f17a9085e10b8b86826f04dc01547a1854a048a31dc63b17c50e1650783dd07c60e140c28d8b09cd1e1e7d9844e890306041ed84808ebf14cc2c2475d9ece0c8a3adcbc309cd1ce616e808d06150df62568bc106f612f435386a106f918ee2138bce88a70f741ef8687030a114a23fc13d1e890dee07c845f095e0dec1f7849f15f218ec5e085a708fd18ee2578b0688ff12bc584437b88be12b42578b0306f618ec23f84ba8c77117c39c46378c6e18ec27347598ad20f821bdc45f06f51cf65e683ab17cd0dee2578af906f62f04257873d0e9712bc07c8b068e7b169c25d86a116111ce625884af15dd126605c83e286f72f0425684af08be0dec24e84a5168e2d4c2d380f916a10dee22f84ad095e2c0c22f84b1095e2bbc22f837b08da024c1a98499178211cc259849f0e7215a48224739895e0f8c0c4868d0c122be458485a7160d12fe4a685a7129512660f28bc1095e2f645e7841b15f10dee24c847508e611b422f81e501262f042598353097e0f6c1ec8739088e3fac0c58b6306f600cc5af47398a16144c5b3868c897f0db4870850b16cd126622f83ef895a12bc581437d95f62c3c2d38b0c86f713d47598b6486c30eb45bd42b39636169c58c41e597822ef40f282b317450d260f78f4e85670acc5de809306a60ef42be837b17510ace5de809306920acc5da8bbd0afa2f0425883ef0ebe1e1c24c843116fd0d265e08bbd03ca2f345e084bf17790ace1c983af07661d0c01f8b78842f10445c241e58afa13b428d83ab06fa0dec0f287590eb61acc39c83611cd63ac401b8b6f17062ec41a4841b085a1e2c5c0821717ae2db41e082b2842f10fc10b84ad095e0f042368b248e772e242158be08937108c2188b8687fb1d743a343f18d4212f20a5c6a10969024e0498bc107e2052c1fe849b1e96052a1bdc4b107320dec1f7870b8eb61d3a25fc57d09620ebc32283ef0eb61e8425f449b8afa12c41c983bf07de1d6472e837b17511166352858487fb052c25884ad17163d2c1e18be708622bec5058aec829713e425884ad177a2dcc2be83b307de1d643af8e5d0f0e052c5d483fd077a2ed4322849b029a2dfa1fec4b122010fc604984f917710ace57382b309661612049c09317450ed61d78bd086fb12c41d5857d07dd085e10b834883cb12bc21385f106921d2c22c414b896212b41be40939782024c1da814b16d61ce43ad87371cba133427484b100663acc5de83ab06f60fc40658b73175a07945d443b589d22dac019878b1d663ac4884414b8296085e21684331711052e39e8787177a0eac24c8bb481272f045de83ab01261cdc7358b7e81271d84049841b07f9024e5de83ab1cba0dec39d84cd09622ea45d68b7f086639ac01c87410e7a1ce437386db0f0e1d6c1f78499176a07945b98217076a2e7c0a5824701250ed601c8e7703b214f45c942178af21c2c72c84cb0c8e2e7c0ec8b931a9a0ed40f182ab041e3ccc17b8329171e39f45cd8b97048a036c1308216893312b424c510987524422759c41b1d651cee39d843316fd44261d6839522111cee06384e90e760eac5de4eb3869a3acc1fe5109899a2f9c5bd8bd303ca2f6a1fec4ad095e16241fe473b89620fc439d8348a20f01ec015407980f200aa882c01b1dbd12663228498970310cc5c0510380ea01ec1f0437b896212b429d837a86c312c4257836086fb01c41be510195ce2b7c87fc6ab1d15178e238840b080e178c38d43818a760e02873c46121cd43f632384f10aa143ee80183e0a1f3127c75a50f58b6e16f45074401863217843464085810a100202ec05d21e914a6295852909cd43de72081aea1eb145c1b850f3990e08fc6854ffd89aa133429949038b3208aa473cffd1ff228fc2d48afe90bb239c47589030b562172473cff911ce16a44294ff98b4e3fe22cbc59b0b2e1a32648c42d08663242590cb23149616a459043bb84260eea1fac3f50e771d7439d45918b22163c346508383221a6484183269d9318a42438648816302c47644a7781463bdc0b18a771e5136363508d8d08be399c25c849f20fd)))) (q (q (ReplayFast.packedGroup 6 0x9a40bb867103d9092616a8248929b1784311479d88de10123cbcc2521491e1e2b88fea8cdf19bc63d83ab18c51dfe5908ff916610ec619d8c40875f0ec41d78c608cdf0eb41d98e0e8a6f0eb41d98e0a897f1a1c85e828084af108412b4451875614da225c4bf097a19ec035866f0cfe0424225844f08a2014c339877381ce412c7b0475789e613bc27a8e3a80031e74000474b9b6236ec20e8ca68e73319c639839b1c351ac626d84d30a5d19ce068818a8cdf034c03584bd0cfe12dc2538eab074612fc0798f190ce6416c337833f0d62172421083011f311ac6068908906ee3de485f8ae116022bec57e88ab0a9e1ac4165896c8cdf3de4620866e8d6301a419f858e8ce7080433981d9033a3e640b18ef709be04c40eb4673896e129c03584bd0cfe19f41d184bf01e63c647bc814101a214d4339873921121ac239cc5c90e230c040f046b18d622b848488df88d6338cc6388dff1c623654710803708361e5a339c0d11ef205046208f85067e1ac426584d509ae136c1c48e47080a17141f1836b1446153408986730b1d1ac67bc8c41067e3e14068820102823fac799849907163a641c480210046062c26684dd080e29dc08985c50ce70c043ab8c570be63a14502466f95c62ba422b8ae08cd7067486b45a989f23b0a2c7cf6102c5161e04481e08a6f0eb41d48c76896b184477e44b1820e0c643468e6305060a7415e8a56832f065c03786b08903065474843a58a1a14c21c2c0391901092614582130c5616a41c2871104910e1638a871d07490d8609984a102cd0ace24387cc842f12247bf4179891214dc79e87cc82eb1dfc3b9416f8a160db209dc6a10975024e049845f095e12c40ba8aee812705e425b849d02f212fc1b08093027613ec75581750cde12c40b7866b095e0acc56589a3096a085a159c093027613ec0bc8743002205d425e82170cf619e426e8593071a1e1a0bcc13b012613ec25b84ad096205d42578b3b02f21d0c01e8fb082f3129425e80f30cf60acc2e2413b82ea12c42568af1070a05d425884b7093a2b7c266817502f2310c09d4385897e0d847558175012619bc258816f0cd612bc2408385159612d44d144bf894212da25acb3f1666168424a82dd01f2172459e821f0f460a3c53c4385870a024a240c21701250d86350849f0969085e25e84b701e619542e2413b842e0d845e84137827604da1f7c03b220d0ed615285cc870b164c2c78eca842f0ecc1d58b7683cb04cc0b2417b9f02192a0bac481076a024c35386a102ea12cc0bd838509f617120bdc17b02ea117c505874a82eb05ec50584af07de2b8c1f7817b076a1abc35086ab0d4e120404984af0b8a13ec27b8179070a12840ba8b4b16ae079410b417581260e1423685a10cde05d40b7866b095e2c6410b854f075626bc56c8bc917960b742098f3a87df05ec50583b50d421aac3538481012617141be83ef15fe2c445748b150a9e085c0bc43ef87de024c24083b50d421a9c0bd867b0b8a282c35785a10cde05bc33584b71d96120c250846d02f226345578aeb05ba1e8a1f7c2850e7105ee1da86af02f6161c25684af07de0a144a4417b8b0e12bc1da86ab095a05ec5a786af15ae12fc049894d09ee2fa42908a0282f70ed435584ad1616117c1da86af0b0e024c2568ab7129a13ec25f817b15f512fe04985a10ce605bc335857d097d25361da86a10b0e17bc24085c50125252622f87398212047a2c3c4ad01f22c32240c3b5012616842ca84810d4e1a84357873908aa117c33d8673095a05bc33584af16a62b5c5a889490b0e12bc256894d15ad1ce61da86af0d421a9c24080930b2a19ec2d0866f095a05bc33584af0e722d4c56b8b51096e120c4a487a3129b0a141478f4114fd252625684af05960b7416889ad1c922a9a3d1c64b1e9a41ba39cc3b50126164c33d8eca89030ed433c867d0126164c24083830e72278c35386a10d5e12dc2e4845506fa0e1422f8673095e2c745958b29133a2b044a5821f14e91ce61da84b30e7112061ee848107c11ce63d183b50126195424185930cfa05d433584af0d561abc50584a1134a0f8c05c894d13422b6459389af0e7225224d0c0930b4219bc0b7866b095e26844ce8ac105ba0c947a68ecc934312bc1f6854f1342250a4a6c94d16ae0fb459549a5876a024c3d1859309ae19fc33e867909020f8423a90e9031526865f28bdb08262e2a3d1c3b50126164c33d84b31d951c8e0ed86b6876b12bc1da872315f10ed625d83b50e4612b4257849f16050fbe56b829914050ed625783b50e462c221dac723095e0fbc78d83b5132515fe3e787bd20650ed625e83ef14160ed424a80930afe17bc2e285c90e461684339866f02ea05bc33584af08aa1e8c1be821f14d6252c55a82a31d6e0b2c32587d10dde05541d983ad17a1252e14787b88f470fbc50587230e9712bc57143b58976024c27b8e8b0e4612bc1f78a0b16122b8c257817908da0ed42a78b04876b024c27d83b487df1c8c1f7473d827a18fc162473b854e0cba384c7d30ceb1ccc192457f8e461d2a25fc327029217ea210c4d309ca17121c2c3850e790ed65ed8bd1083a2e2a1c2c3a907690df627d835286f713dc2e242b38b263b2a10bcbd117ca103c2108bdb08da2f9a0f2c3ab0afa2f3a0bdcbd117ca10a45c54179812613ec25f8bd3072a) (q (ReplayFast.packedGroup 6 0x11e440388b9170e224c46388630bae1fc41eb47d38fa6201e13088048fe32ea40ba82b28fa70cec19f8b6a88f7120c23d8b5288f3083445e43c7878e2332130c20d117a0cfc1a082610906123c24a88df08f217fe33c84ba84c322b427184d1041a171431588b90d220b5c2d3864b0f921c7473487cf0f7a0504155833b06823bc43e98309063a1fa42ff833b06821e5c1088d851e02326c1d88261052e207a2ffc31d0fd22e1c5bb833b06820a1408c85fd0bfe3e745f88d850bae146c84a882e8fa71a4416b862b0b4e192c3e987330fe20a141518f89111d1fc616b85a70d2218ac32587c90e3a39a410882588f2b1e5424b849311d51e564668495118508365b0820c87cb14847a343b1906e21140d1881c842f17543ca87cc841b1a8425d8f19078a1fc445c8483042e08341d888c9100e26040c782cf0cea0f5e22688c48763085c24187f10c5a12b418788b9067a0cfc1a083b107ca1fa434c883b11aa11341bc8e8111de431c39485d507ae384241dc2030763085c2418f190fe20cec19f883b10821fdc5b1883d1d021e1437883b1111e25940448c409077085c2418f19078a1fc418788b906760cfc47a881516ae2d8c4058563207e1a6441d888e91eb083424187f111720ec4447818f059e113445786758d321f3433a878487630f1478c83b0907720ec620420d842e120c1e287f10c5a12b418788b911c6230c4348b63119e3a043948203107e158c3c983e90d3208343f7421789060f143f888b9067a0cfc34b821710d223d42ad855d07ba233a434c8b9067a0d0443448f591860c3c19e833f207e234e467906107da1fba10bc8b90d2e120c1e28f190fe218b4256830f067a0cfc1a08217100e2d5c3758793207e1ca440587cd08a62042375c33d067e156c2ae83dd1015085e1e28f190fe222e419d833f0dd6223c41d8c41078a18b4256830f042e1fb241dc025002e2e4a3f6c697067a0d0441d87930baa175c5af88c48dd722e434b83c51e321fc431680250676005c19f82cf0dd602b462087ed11a64362375c2cf0fe218b43758f1f11a71cc410bc7291706085a375c33d067e4184167818f09061fc445c8b590112259437486eb0efa1cb474087cd20de0a3c43247f196ce23d41e288c7067a0cfc3f8906107ce234a3f8c8c707da1fc21e2c33b067e0f125b3c33b067e2d9c1e2c4a507892d9e78c80250676005c19f8b67118d2ea61fc8fe090d317542eb886891db0cf41a085d50bae23b25d1c43319812e7e194909697370bb410d8254841b083444748d187260ec60128017067e081c05683b090cb0cf41a088650e1a2342417c33d068220bc386881e96af0cf41a085d50bae2d5a476c8ed0e1a21ba5cbc2dd13392e4e10380ac970f2e1c456845701f222e25c3c455170e22ba5c7c2a31d6d2e2e7f890d882a7063c0948152971318a434a864a970f0cf41a087c284fb178413e4b8582620b025c1cb61089a129472549818412223a4b5c98112d52e060da8cea96ff0cec1a08b2111592dee2798ed69077157c2ae883b07ca22fa3c5c4f30aa639d43c54b798d0219e430f4b7786760d0464e8e0316e7334420e8e2496df1a0432f4b6d88aa42fa5b5c4a7078f02ac1e3444d821211325b3cc4116cb082c0564b63867a0cfc46e47e984021fa25b0c49f0a4d22c613b81ac889b0cf41a0845f089921e619f834110f211fc4584b5f8e1a218a5acc33f07611fa60ff87e896af1ff438688108a4f0cfc1a085269133023439d47e984061fa22d6c0ed0b5a3cea449c4a108f51fa61f2889311320fac3f443e58aea0cf419f80c307c911ee099847a96a7124424288fa96a30fb447148dd8ad20f72332c0c30cc921a6434870d11b92d3e3b18e7d01ca15625a5c6291ce61a442d3877d20712d1e2cd8404968b3d2c0b2498185ba258a4b5c963130225aa11ecb45192e08f46404b458476091c68b4b43995236cc20e8dbc967f117c1d14b3d85e637ca59dc107053e0a04289c5130bd63faa59cc1a31b052cce4ea824913e92cc622f8eaa8c9b0b443264b2b8ad22d82555d0f31a95261e827900a92fb18b410b4305930e0c144be82dd15550c16167830496532c9c6a483951abd2c9e1d583991a7d2c96180825a9643350c6b1841d191d2c6e2c9840a963301f403f854a962f1a1c33e862295e3427c6a484eb1a8d2b662db85bd09cd2a366e58a8d195a109c6594a8d885210ac6e9444f85be2a32086c10d089d284e3518a1295af32fc2118cba959f0eb401b834a80f30674029833d007601e229bc537159e31e2566c3ab15992b3e29b83ab18bd2b361cc8dec959732f42158e0c959300e41a54ac1817202cc1c64aa7806e13bc28180f695433fec360878886eb15a41ba43fb87f60d5253fc1090bbe11842274a258522289253dc54d1f0d0166083805894f33c4c0014a778bd63f9a53ac46d20fd1c8616a82131f161c8475d44738a8a11cc1c74a6b8b2e102a296c4d7099e14b252bc4731dc1293e2c98a2188da102a502c2332001280e14e825493f3178487549e388ae18024bac2cf1e3d155e2ab8e531d891cee09382d702a91aa6354873a92c7258c4c0871912e9276604480428ef700e43bd49af8b3208c24d6c58901ba3f4a4d2c1f50355268e15a823093430bb45ef499d8d2a04a4247830a92db18e481a426989063ad20f6c1a304ce) (ReplayFast.packedGroup 6 0x19ae0cd8cf08a4f0b7416f85268c9b005c27284d309c2136c1e0875a8a4f095c425819f0a4e0952325c85f05ba1fea31bc82305ba1fd2306c2570a0a183432481a30c6d18360cf819d058204c42ef833d10be21b430687fa8c93066c6704637833e06741608131067a208c41887f50c1b161c4ce4605890e20322fec0a50955095e10382568bbf067c0cd819d05860b043408fb48b9b067467c4257904a082412b8eb709a6136c86585cd0a5e186475545c7893a3ad212bc6a904ae139426985c7109a067c11e45cd83362e7c8504257833e0a8c6c382568b1b0a742bfc19f03363c022b7c69f0b09141641c82010a09158e0c890868a0b141441c452b893a0e42282c505040622943f583eb116514a68578bea8a4f0ed412d451389a6066c26d87af1da218642974505818615d4335417582ea1f32271c5d90fe1137e24e84ba89b33c8483b44d1833e067417a8f06895308fc69e44a7891e2e22055c0ab21910cf609e833c8923067c0ce82f11e0d0ed626984e5076a1082242c56f03f9120615382a30b9111ee33d82e5065d11e621f854c88a71814306868c889b15342898e62883715ac25f40f180720374078834c87af32743ee8b6d16e50f1e01e806c878b1a5436f83208763077c0b34379817211841bc90cb1f610de600b818521ce0da453f86a5031215a42ef868d08c202e42c2852b1f6218dc83c801308150d3e056803b1f610d1e0ec82c8868b005c31c863d0a510d062828480867f0b5c51c433d833e067431f82c88677063c0c687e6866341dc86442f9830a047a16ac2d505b60b644d542d594aa0b744b44017970e2dfc2318016856709442e6428b88c643b2130c5d9175105a61868129069d037e2d58295210500a614f86a305d60cba00bc017078a0b52012c5d7051640ca00fc3f9087a05c47544017915a009445c88bd0d220cf406f84e309a217141a08e1300520f4c5ee8017003e0cfc2268879114e201445783dd0baa156c81b40df81be22e200bc2610052138c26885c5067a0cfc1a082f9056612ec33e83dd002e0f4c70984151c29005e00b801f117e05a443e42b385660be625382d5802e228a159c01711720cec19f85a7078d098627184d10b8a22e419d8341004a037c6fd4025803e0092014c4e309a2171419d833f068200a46f48df1083e32d2014c4e309a2171419f82d506820982012c44d115e0fe443c4017803e005c2328878802f00a427184d1002e171445c833f0682009415982d504c3098470c42d5867e0d0420d8ba285670cec19f8df101bf169c45e4025802e00a406f84e309a217145b188b906760e541cc80250b4e383a130c41d1985009647d837911b1005e1308b590952037c1c98025002e2d92130cf5501bd06be31a82f51de904ae2eb828f0bf9037e45a8b5901be04ac19e833f035e41841f388a6835f0e4c0128017095202b2095c0291172138c268833b067e171409585a70a9e387c1ca8e0e8257037c1c9801f067a0cfc1a0888b08fe12ac5ac816107ce23641ee868303b63e5206fc0291172138c268812b0b8a06bc06f88bc835f0e4c3ca849108f6206a095c12b0c6a0cec19f839d03be1a84330412b8a4e00a400f833b067e2214242839d035e04ac106c1df0cc506be19d833f0682385c6fa839f1c5104ae26884e30b9608cc014801f0a4e221419e834107f222040958f5d1ec504ae17a83031091037e2d390668053037c5b188cf041600a206fc8e3067a0cfc1f388d280530fa43f7401f91720c3c13084790d220f5c00f880f10d2224c46f848b01be153c4718b63119e40fc2b1802881bf0f5c23c801f04c2203c44988df091621a445c86910c5608345c380df10ba214c32487cf0f7a17f414b882a81bf203c06f830106760cfc6e88c4105a2028c44787ef04122d4206fc80f1126237c24584ad0c560c3c1ca8f390efa1ca43e487930c9a1fa4447883f0abe08244714029840620fa00fc8b9041a098423c83d70c9615fc44982ab0052138c11884910b4e13442e2801f004a137c198833b09b20cf419f834102560acc17c87e903ae06bc16a8e1d1c56382470a8d9d1b2e363c2c680df068a0d1c282853f183d0b565ac801f09b206bc19d834102c23bc464d82d5076104ae24885a70d2218ac19d833d067e0d042ea85d711da21ac09587ed1bce114c43242f991260aac01484e304620acc44782f904b50ace24885a70d222e1c81787cf0f7a40cc147886f089a0acc435457f89221a445c38b570ffa2344447828f0afe40ba325c8070fa60cf41a0870d07ae11e424888b90d2218ac130830f11262044257864b0f22156c19e833f07ba1bac40588150ac6080c3fb48078fa622e4130889316ad1fb61ca8f250efa1f241d586488fa70f5c23c84911172169c27184d1041a171419d833f0fa63874704839f1c711f4e19e83410e1a11e445c85a707ae0e4c34884e309a208342e28b87067612ac5ac816116ee3bc425982d105aa223c197829b10ae0acc42c464b8b4e1a443158b870f761f247ce902f0c960a1444782cb1d6d0ace248862b06760cfc1a083f9056637ec70c877d073e1f2432443d7917211e4348862b09c6134410685c5061e2e1c19e8341100e224c3e988c3118e169c25683d70e1a23142ea90cf07f20acc71287810e5212cc3de87ed0f2617e4464855b0a3616121ebc7d31186))) (q (ReplayFast.packedGroup 6 0x5d41304017802e2b62282c0171369139e00b877287df005c1f74137802e04da272c0170b1d134600b8f60898f005c4e94461802e43ba1dac01721e90de600b90aa8563005c82f4289802e283a13ec017137909b600b8fa684cf005c7d44257802e3eaa0e2c0170ae5070e00b8f428337005c7814193802e3ab2087c0171d2903fe00b810e8163005c531402b802e00aa013c01709cd00763ec86450dae1b6c3d587a90b66131c3ea40158046144c00e832904ae097c00a825305520a240118253004e02c41da84d1108e03b443f40b1876a008c26883070ffd009e0cd860f0c0e008c1298285033e009c1da83070ff2084c66e402785562e34011814106121944346855b004e212c0768894804f008c1658505031e0c7c397872b0e2e1c140f5817704ce084c42640158a26066c679825704be00740118329004e0aa4176830106060a140ef8513059614140c9819b0b1a005444a88e511d221fc3ef880d0d320c842eb85a50b4618ac397872b04d61c5c382871d01b609b4158817701fe070c0e281eb0ac21bcc35f8035186d00562c68023003a0ca412b825f004e0aa4176830106060a14289841f086200542d388ba802b1414269819b002a226c4808817110e09f4093872f0e621cac38b87290e0a3e8475480b111e223dc46b845f06f1009e12b8023003a0ca414285130596134c0cd8015004e16342bf82a5109621443fc818f063e1cbc38b8fa110aa118472b8c991b110de650587431931009e12b801d0a26008c1838301004e15fc2c6402780460ca41428b8d059614140f184e5004e212c42d869506421cbc39587170e0a3e840588855109e042453f840b02660de43b2458d8a260a221bcca2306f2083a12bc257003a0a84430457f833633cc0cf819b1db50a260cd8c7c84af095c45b427d80460b2c381831f11fa064410587f284af008c00e83290a26066c12b82a90606094c4398cf30b4e219a12bc25700460074194850503c6083c0cd819f020e0a0c33d86870b0a134c26d853284af082c3588513033633bc29088b2803b0074289819b19be09f401182890b1a0a6412b82f70afe210a2c6ca470b1a21c2144c01d0a26066c66f827d052e15fc438427d80460a24148828d148e0bdc44d401d833e066c13e88610a26066c66f801d05120a342fe8207111917f601187e505ee1f9a00ec02303be144c0cd8c37018e032c289801d033600540368bf88a2714140d185130b1a2182289c0230a0a078c32483290c96144c10786ab033e134c0cd84db020e27e432682828a27066c0cf864b0c921394269820b0bfa27e435181190a26172c459884d0afa3f0a351c64b0336067c08382830cd719ec25e464d8d0e1d7a325c50503462182324c505034618de2bf88608c1b077c01146059c022fea2efcb8d176e06cc5cc45cd83061a32253c2dd094d161e18e896a8a4f166c3ce44e181ca268a26cc29f219902ee00b81e30a0a02ea254c695205d11761668718867b063c823433b89ca009c76f83d71155098e3408282833b10a453c40ab8676177a011c0231e3202aa011c80304c6008c1058207033e06740558f071042208c41989750e621ca435084bb097a120c24f882910621f3422f882c804702ac350819d09a6008c0cd90c9011217f406780d3061612ec25e90a11c460d6c021840286171a847ac42638156067426c81e084af15fc42f41cb8ea23fea055c4a90156095c105845c815712a405588031176095c446825704c614140f1820f095202ac0ce81e1011222241c9830b133a0cf42e6853f00e63fa436081ca89530c2c13188bb04ae12a443b82d1111912a6450833b873234ea185c26304ae14140f1830b06762004254820f01562efc00b889109ca134c27084db0eb6181219dc33b002e095c44484a90a0a078c27284d309c2136c10780ab0b0e149c302c4d3002a1d0c6af83ab1a7d177e6e383ab1bad0cee2ef819d0676200a2fec20b09a6136c29845df84ae14140f1820f1006005c27284d309c2136c0558bbf0eb634c22c3cbbf0eb5149e46582d110f512a60ce833b81460782198c4a91a110c2e45d825704c60504444833b0662208c410830b092e117441343318662117628281e3033a40a40f0433189a6066c26d819d066207840698531212d0cee12b814111120cec43a8e510e621ca422e8d370f06220c24e820b0661117624a887e8677095c19e833b0a4e117424a889488bb117469b4527833a161a19dc25704160cea22ec1270e761ba43be8f25112e050424e820b20ee30fa19ec6ab0bfa0c2e34a8127033a161c185426384ae14140cf819d067a0b0c16085df0c4e19e409281310a4e227441a887311f22064146818f0346098c22e85fd08d511763c087850e2e1ccc7d08327210e23cc34c88ff0746117448042638a0a149c41a85df10e6068c12b889d033e0674160813110320b0c33c82ab03360ddc0f0864905b2216c2fe866b19da1a8c72c879f04c6338c7f1825a8bfb120c25d4527833e06741608131058619e42ef82570a0a183431b864b0346149c400828d219219340cf819d05861a0c160813104ae200434a8377067a060430286df0a0a17f4193872b0e0a02c41f088088bfb06442fe87e08dbf066c676464d8a0a0cf40d186df0c9a12ea36fc19b19cd181630288128d47066c0ce8cdb1d8a339a293c5270c19) (q (ReplayFast.packedGroup 6 0x21460d08850895f12bc7474895831a2e2a0b4c4ad02d116b616f85ac8f1714f43c5489189122d2a0bcc2d302f1178e07385e28feb0e4c3fa439587560e546dc47f991221fe456b48919bfa380c2188cb88cd3224465184131b5d14ae29583c886c73f5c0ea866885230d8c67f426b84d629841488ad28b8301f42e04893853a398a448c40f08523292270c25909c2097240ec81d0a6520164028891052a218c4fb489193be0a5c56248059386218c51a4419883220146fd488f87120e2c26a888d803206aa445cad505be26122cfc59f1f3e39f23d1c6910f45154673a8550911327fc4e789e0910f36a41d58d9e910b03940c5488384460b0a440c95713ea0b744ee487d93120a444b745778aee21f243fca3b15d22a3c575824914c91e4e2eb86910f2515de2bb82dd059e276a43ec95d12a6255222ec22105810cfe19f8a2a889f1174227487ba00625b47774879859e2a6a263c4c71de921de04081d690eb17544f148039df6200c787841490e70c04154487192ce28cc16e8a4890df038c535486d83361a32435c4c70c2d21a6041838a90cf39040d545938b26096a432c18f064d218e1498299148d198672d866090c3302c5c08d6e8293175434c83210292278a42fcd191a7206dc600485d9a3233840d98d3890b710cc20f8dc890b31a64190426d826a09b242bc78d010609b23cec3170f3921567518c18812f046c04b8dd490a706840d48851971a3b9a427cba1075a010a424cbaf10910f162d383c4909b18a41e2484b8a1e2052424cf4f1f460db2261c4c314ed05d64ea89cb13de27b40ba89ea908f373c6588de50d7e366a3cec79d0fd1211620483d690870af4072823090830c6407f802b031603941414795826e1e5212ac23104a920fe1ca8c6a907b3ca40b2480d84362032416c9e7105a285a41dc039186120e60d98ce2906f15ac85e4835862e062a3adc9c90eb5005e01180170cbd0a3e4ad8951051e2552419c67f0d16161237bc1b50a061bdc0d245b18cf616c2418c39918d50fd656783ad07e91fae0da87ea905f42a4603470b87661c2a324c4cb09ae171229fc0310c910d8e6758d511ab601ce29f807307a6408c1b1482d83462992415c04500c520a65748a6713cd0d0619a83408e170f4c1f9c51f0e160fca413cc5321151d6e3ad8a4705322892412c5090bd9208e1e7849d0a9120862f28282850f10cc143481f830e046a40ecf051f45180634b860089eb13d48298d7e903718e4164454b8d02152a230c4610c35152e2a585e48c7f18fc7ab4819826a062c07082c8902f165c76f481580b60dca409ce41034d19662eb894a8ca7194c32c48119a56341c11f8c82901f016c1b7419d80720672406c29d1e81202e4048d450862352a404c42f086635e2403ca85126d20162178414900710542198efa9003251c48c8945123a092449147ff81ea3f0c0328c888fef13543fb47fd8b2e1fee0718ede8cb3196434647f9885210ac2128e088bcb17a42f280268a8b151434647f789ba17b2303c6070c1e1a32387cd430beb323c2178d6c8abb157438745f38fee17cc6f285f51bbd17ce2f985f71bc11fde6d58da70be236923fac55518811fce28a88b08fe306040b3461d8d0219e430e46e182ba062a1fec6e107fa0fca1bfcd310fde01c41bf419388c2064a3f7cd3107a634ba07bc4ef01ed1fb6089904e8fd70114281902a8fd304540c547e7848a34f23f2c0cf031505ee094862902f51f860268fc88fbf02c408f47dd95620fac55c47d98bae1e4a368d009032e1b4215ac2b5057207823eac59904591f4e73189f90a1214ca3e7c54507211eae4fc878d0a66142425845578a7a155a0dec1a30d2a0a340de8326857f0afc0eb47a98a760cdc27885891cfe39ea3cfc633027d0d1618b83450d191e7609c861f826a00aa2edc61f0bb608b23cac083071d139e09984e68217042c075479383460a44730478d8632041c0c547878d6e41fa3c1c0b703150cc61988c8485cb126483c427f85ca09fa25cc6a1094a12e23bdc4950e7d1de61728b8e838b071405d81fc8ee7060474c8e470ada0f8a35ac6b503c103a6074859f140d1d9602381b70a251d862768e4e8ebf3d9420444158ebe1054666842d196d105620a8417197d1d7e6638cd48ebb02040c5475b939226ec523828f137d1cfe34890268e77049c315817a8e3b063c167875d1e211c660c782d921e20cf2386c57d1cf114c626b84cf0a611bce0f781e08dd70f0c1ab46bf89ea1afa36fc0dd032d1b5e2c4878c8d83135c2e546bf847e403a358c0db050d0d1e1a383088c97192c4cd42878ef639aa135c29914f9084e2ec8287042609ac191445b808e116a351c28105060a74117437186aa0d4c00784cb06e1193624f84ba8c9741ac4c1447b8fa21ca43e78775003d09fe14d847b04fe19e419745c1810243022dcc5c10b72009a261cf4f19a5116e21c80dd08b61de435987610985192612289ac8bfb08c411682510d6d15fe247857e8b67005441445a5802a20922d1c18d092e22622c7c0b10239016e02d8b48817302e47528eb90f0e0f7a268c13d0c7e0bb481d42ef89a20592131c2ef043603fc131458d9dda058a178c0c10055027e17881d50e7e009a04bc097013e02c22bfc1291d523e0c7c445738406400a2b0c6870cfa1872289c03100cd143e28790de82eb) (ReplayFast.packedGroup 6 0x3e7a0e2c221038908b611681030239221e07390ba907f304c6be81b519e502ee05d883e910717c4624440d91061032072c0e5045921f67c389d10ae91e7e53f8fea8743311c6a183a11ab519962ba89d10cc91e1e3c38fd68b2734dc642814d187d102e83f859308151c0610d880d0d020b0a2a9c15d130d0d2e1a585528cc306a4428863503422e340d481a71026214400c801b0f3d19660db8d7481ef03dc118c463024503de2d282310cb208242c680f712a61d6a147c69f0cc103de11890a10cb21694380823101ed0a36146828e84d709ac444481f8302062442546598462254c32c45978b2e3c2a32cc2091e161962291c0450a06148a32cc887103e1964118891f11c50a3643e8299051a25ca40fc8cb0412207a465c2310246115410490a1024227b44f989f512ae277482b89ea910f08c4850465983be1962356c9f5112227ba32cc6590d5a207e8668f0a8ebb260c55b8ab511222af232cc23121421d74356865900f623ac4f389dd0d3e23cc4434659872a279a2dbc8cb09691636380858c821f043c32f458d860216322cbc5e51cc50b1e4ee89f3139627d44ab865913d508c61638121041608241188597219a1d6c62b83f48b2f076c1188ffd04120b1c09085811dda207c866894d12961d6c749839500e508c62c184bb024208c21facaaf15c224bc5748ae301be28ea162c8e70cdd08c62c18581103e433408d810304620b1432785910b2d0b1e7ee8f2106f608247b785790b6e1d741fa8863058d0fd679081d910c60fd24a6ceed1e9225323aec5a5013a02a41bc45b78b063c847ee837b1ffa12ec24e81210b6e1d740f082ed0c82165e40f90cd0b2d1d760ec825c8b6f3f74790837b1fa908c62c1858104ba09642cc85b704611c06053809b06f101f603e875c8b7b0db41b784d50e0115ce1848572858f239c16343f587ea220468c45b7904a0adc760419b8d4a16942db85bd03361612438c60f10e1244e03f838e81ef082c2bc8c5701ee24421a5ce750695238e62b820b0af203dc489478b8b4a1a7c47140f78f1603dc0658c19154e305207bcbed18a200cc07b8c4e8f17306c0658c5481ef140c62a80f718a11d4e1238752858f37146c98db7183a1e2c62c40739a3a33dc66f80731a3d017e7b582c304420b1c015817f0302017a480c2031e9d148e76e8522821b08c47eb810c90ab413c056481b9b22368c6c080731b410fd642a8ed1187a13cc48083f48b2f209476045518b2e1012162c59106f507560ea908083bb206c0ee82c4869b13cc2a8834c92cb003c1b9486390c627744e08295852a27ca4afd03d02dd1d4e3238752872b0e546d68db482f306340bc495d922227a41f589f092b727d479f89ee92ab1aac79846ad8d5a0cba4a9c5b11cc5254627d8fde929b0f8c4a5c50b1029218e4318abb052e28ca060c3e301823cba491c75f194610ac6db491998da009a2bac5751231247606589109233030c0fe490181962ffa287c68d0a1e17b20d8cc0d036233b247fc4ef09e637023afc427085232aa2dacca91b66370c35f8d988b5f1d7c7eb42b9857204fa260c5b5098216ba47ece411e5d23ee070822e91f31adc746488b85120f72228c577060a1144290888a91ef262c56348d5859a0b6c54f488b91aa2a2c16b8adc85ab0b544458a368c1f23dc55e82df1305181e30785910c0d23b65758aaf05ba2632455cabb0a422ae23b3c8ed11561d9c56a48f785b60b644cd48d391a60dca47ac63f03b21cf2479c9f505ba255a478cfbb21a629222bfc3f90afd23be5598b0105ba2642441c883027d208e41183c888a315dc182852112fd0ebe22883ae91db2a9445543af875e381c1d98c5c91d71614745905491d3426c84648e591ca38b42098cd691cb10442158cc891c70ac42c2483f8d0607f2242c4d51dd2121237fc2dd20d90dd61ba85848c0f190430343319fca1bfc6a6423d847a0cc21d6c3ad107d237e64288d9885234b246bc521135123564bf898891a73af428748d1810a397a467c17f02c515ce2b981e0919b057c0c5456d87be12642b689c691971944636461b8d1219fc30d4885863203847c7454b8d0e152a401c4cb1de5038607088848833272c59989f2882b200c20a84310831232635386a10b91231e353894c918b343468245458a8a0e2241accfb09ba2882072c0e501c220d411548c3948e27042908a44917715141c748a59e2e22ec45248bfa08216422a2c5410a891f3e3e78b9508010076218801c917b1af47f585711d71150e2a385430c0d22ee78b8a5b085e38da45cd05508e711cc346423f886608fa45bc2b9203608c245ac5e91e6522ce6ff8ccf086638ca41dc037107522c609888768a57021439e9002868314f41a043cf8a560f3a457c9e114020b744ac48ad85ba2a0a3fcc7f91922202464b48ab92f626ac1688984914f279c574852115cd229670684311c09228e75e88509143267c59782dd158522766f08caf08623772386cc8f006a311a1a2c6a506891ac6275870c847f08fc358453f883e14fa44dc49520091a8e08386a281bf115c06f447b890e11ea078c41d01e105a60c781688f170ee43c544e580461392095c699025517f62ca85fc8a0b169428248838c72220a44cc03f1eed210e2ca895e8f070c6c3c1464d8d4219322cec59d1085225e23683bd099a0e3c01084cf0815))))) (q (q (q (ReplayFast.packedGroup 6 0x30cc1d98cca801b0b24165802304160464052901f08be045c30680d51e423a9410380e10f0614d40638e3f03c2208c19f88710c96220414e825b03aa088411188130812095c29487af1aaa0d440068047004e018c28c86cb09761b541de808f105d0cfe10585350c1e230c14e88131102258c2be87ae8593082c08c80a5203e045c790820701c21e0c29a8455059234e44c382d5067e230c14e881314110cfe11980ed11ce32ca164c0a5023238fc105901f022e3c841c9820701c21e0c29a8455018e0764164833f053a204c62482c70c0a402436986c919de20ac607433f91ce35f2164c1d904160464052901f08be045c3068f210726081c0708283023238fc08b8783041614d422a829d10260b2429482c68593082c29a80c7058e1ebc302902509210a0e10582d5130e14d406388c306120aac14187cb01da0b242948a0518690b2647382c885ab255c4cc8521132d0b265fb8ca11da63362141ce3f059203d44628c890c7e1e6c4738335008e2d1c3638d6b192e1b7c626410f81123d2c02187e481ff082c29a825b11ed03861008a250302060c42380e1041614d407f829d05460934257859d03c21e1c7a588e9130e34e4087813b11dd043e259865f128d03fe423859f144a06040c180e1033e04941058535022e046410387cb055209cc1418ea5011202640508f4b0386076c0ef884109fa0dac16a8483096612c4087828901fe0cfc13242d5841614d409d841505aa0e5e4c38d388507211c10382a904e61f2c51281810416045c08c845f1e5202640508f4b03b6077c42085bd050612cc3508a2905aa0e5a423ca2514563d2c1058535040e076c0ef825b047a230c42388791e0e21c2515c18102320352514c535114e22945704a258302046405280d4940f27b44f789f3140e255a4c3c98713d5288e1058f21027623ec510cc41114d05b613e816c942716ec5094265a12e27744ab826513e1284e32786550a1d283e32a864f0b99206e4e089dd12ae27ac38c89ee872b0e5440d44f589ea3a823ecc7d9148d210605a88409413425c1634a07912227d24fbc1a1171a433477690f693c7184429a463d8c7a3492360c4cb0d8123de10588f6917f195c45f8f5e9083412442049dfa0e6260a2abc39f0aad1e567f588bd09aa136c3ca49db81a21e324e9ca5914222a645518a96939f091480642879b66370c6de8ca901ba0a1a47dc47510d1203e2a681fd0aea2b6a306cf291d2e203a10ec21d10ad0ae618c878d01c20ae20b3c60d038504b67cb89cf02ce060c09690b111f5273e126815b0f1a08aa4c4c4ed1af613c46be44ed89da13ac6bf42b981020ae230bc6170a69161e2c3883e803b13c400e495b8afa35fa3cdc0f50f36322247bc23d118634e2043c3bd03b2021a136c9e913e2255c4ad89e6827304e413648d5820e04723fbc12f1c8e1fdc45d48b7830a03ac178488391aa23da405cd7f1a2a1afc64a47d5873e20ba371c80b190d1ac64418c4c8d3b169c841465993121f52207c40f1919146633d85188c3f0b04371861e875b37846ec841f195d0af61d682bc8c7b19646064639966e25141f58b4c88b7104c22d43ef9fe60fba0eec63903b912be04088b689230ecc35841fb80aa07ea0eac63d03a90bae0518b3c859b0bac509417b891e05ea109c2cd0425027e248809e86230c4425740178d3a005a02cc059023527263cb8df70366326a0e2c223038923464688574938b293451a82d1145d1f9e4e282430fce3212121c2430482325a4e2cd19048f34ac1238c8293873ccc73149bf835642824dece430dc60cfc2f98a4693770384114400d807a00346044925807a20ba482c3eb15610ede1db8905124a0b3c48749b587ba26ce33e84ba935b004c55649ab96b60fe45aa49a983121a2c1f043df87c20f7c2b88372878f01441e3498f83021e541ef494f9212265c1f5898e928325041f683e9168125064a783e71281268e209842b1bb507ee0fd81a6933f017472f85e48b37166c154461b8632186c15447578eae352c2768d46933b2ecc0a68b7c93170a7415085c893130c5c114498795fa148457f43ef8b4a404c1f7480f9446203a113c4b3117d03fe11380fe88c31a9c2304985951a260611e8a3e88e712cc2394033806600e45f7497f91e2239c778409b8136029c2c748ad917e172a43cca2d14660b3c4b345e58a9a399c7fb459b8bca212a16ac2d5067e166c20a40ff8dc603fa424c18102c50a0e18c836d109243845d7836f09ae015c141427184e209cc14185cd0315192e3258879115a0aac16b864a92c72ae458982dd132d161e1238c92889f34e469a85f11a790cfe19f89630b0e113a19fc587067e258a178c0bd05e125ee166897692eb3c1c6348135108525ce55782d91319146633e8518909726cc154481f9332115c4c947d9938a29445048a530fb228a2293c527103e212c4b7c471211125b6522891707da28ea4b5cd0b055a380460b47d98d2e1f624b4caed07d624ca4a3c9690955242e495894705ba242a4b4c6b70ecd254e0658b68857b37b41cd8c5e8507062c15e88fa81ff03fc141494d8c662d1a48fc93d16260fac57b48f3927a0fb458948a3914606aa471cb011322123c57d45ff819630fa161c5ff058521e643c8abc8ccb199410748cb83fa083a444cb23157e0b4454e459b8d6e41fc16182c10b36) (q (ReplayFast.packedGroup 6 0x1cac38b86ef0e521c140a989d3082625f205ac207001a03cc0b380991ef20294100835909a6133400682a9016a04e443b813d03c102d64ed81668133059c069809905460a74152820102ce01ac0348061001a089c2d281370272087412b81e1030202d212bc00d04020a9414e82a3043a0fc425b84ab1046078210ec20b04a60c0c0de83d7110e37bc25587f8837b27ac5598a191322261c5808a69031e06f204cc207013102d683890fa81330874011820102ce003404c82a1044e060409c89bb016a07844c2854310ed02660b38201041608740118113001a0aa4068818b04fa04e404c9089016a0fc44c588e707ae261c6f2421d840e0034079821c844f059c0898672843b059c006821d0b4a04e409e421d82ce276c15441d59ade15f46b84167801a0474081810502ce375209ec3f10611043e31a80fe81eb27b422b89f281c303d47e181b51e1a20fa067ce6f0bc61f0a05cc98705aa03b446140b590f2277c16c897a8133399c2cf84c2802b14b47b9400d801a033c00a8187027a026410580d308c6028629a80e1178a2dd4453409993b23a5a00ac463040200540698015001a028404c81df00460de200ac45f001a081c0678227016a3de408a806b00d2082c29a80d1002a062c3ce827d211202e44348257021e3c2c0ea84ab043a12ec324867b138507560068115097e082c067845f00d201ac05c886904ae081c7bc8535027607545118a0f057a17a44028f330b8609ec15c854a84af3de429a8e4515c2229c5a140b98f2a02e41728541131d089e067800d040e115411382c7001a033c113820708be423c034806b022a03440c587950416097c25f86370f3a09f42bb849904d9089e22f908f00d201ac08a80d103161e547bc820b0a6a04ec2b688fb14460af44f341d5841614d45108df6827b3de408d40cf88c60804067813d001a082c29a85de827b118c10080cf06320c5422a8f21058d038618c83151e15033e2318207014a00341058535019e01a4035811501a21fa422f8f2101c200543ce827d211204f40ea82651bee2d0c3248f330c963c2c12b8e63157626645888b15143a2c1c58685d1044d0996035806901a200543ce845f041614d4103800d1f8e0d6426584cd099e3ccc43b81e105960c242708e631a4e359c2e88257157626644d58b15143a2c1c58682278abe089a12bc2990eb9089e186869b206d075622f8f21027a01ac03480d1002a1e741058535040e003416a88ab08a2075410e85a10c923ccc1138f0b110a215c6f74227831e0c7c39687b3044612245c490dc84472c342908b0a843b10544e484b311450756035806901a200543ce8207072600347e38359099613342678feb1e6621dc42e830909c2096410e8073036633cc63e841f19d104f6103820b130e14d40068d27021f2bfc14c8ab281c33c8422f80cf01a2045403580690416081c0708093027a043c210879d04fa15dc503410f88be03443f4820b0a6a043c6fb896f1149043e06882070b4a082c16a845f022a01ac034879d04fa15dc087413d8b6627fc4f089b912b227ec4fe88af14021e7434b818f0abe175478e8fbd13ad043e4f986ad13d90386790845f019e03443f4811500d601a41058535040e02940068fc706b2133426784d30ff61e7413e857710ee0784184825909c208741e5848313d6038416a89d513e627744f689ef031e19d2070cd7d1ace107c64940cf814a02d6006908e81674284163400d88c60032040c0810b9a151c15f408f86de0db40078e34801b0034047837d022e046422a820701660224067809903b6077c087845f016a038414e824f027a12642b689b2827b0494021820b0a6a1534111848303aa0994255813d0c95088e105853502760b0c110c221058d075617d8a1281c30494021820b0a6a0a1415485c90d82232409d864d090615b42a68373003604fc78382731176206c13287af164e25cc51d40b588be045c059808f021e04940ef8023001a0df4044804303b602841038201041614d408c845501c20a7412781d50c920db40d480b5058e187c110c64b212d0756127820b0a6a190c09d86a112ea120c33082650e4a18143d78a910a7a25ac15683ab070a39da070c125041614d415485c9119204ec45684830c9e2a242e6827704e6099478390b315220b4c43c40b3840e082c006808f06fa168408c828508aa3a9405981e10aaa310448340b384a60ccc09d85c8811f046405282011d4a0034105808f03c23c847948823203e172432484fb10f6171411383ca811f081c08c80a504023a94006820b04a60ccc15485c9063222fc784400d801a117c10380e1041614d408b8119021e3a9406a808f029207840ea8d3901661fd447641d58d42197c2a386350b9d052608b810f0416117c1038535050a0b2c059853715c22ba4557814915c502ce1aa835307f6004c2678edf1acd023e105800d114e117c103811701c21e0c08c8ea501aa407c04781e10fea0d4c1fd84cd0166173c19f8ee5057603fe350865e816703fc2048d32811f046406a80b30416407c22f81170c1a3a9416a800d114e261c10380e10f0611540ec808f03aa230c14e881304420ebc62084ab08da23a2110c20b0a6a0d541a984cd15820b1c294839b124907561198282811f082c45389870606193435088c3071603b4620835506a60fec0098a89102e) (ReplayFast.packedGroup 6 0x154a178c3bd05e109962ab8b9d0aae276418b831b1d4e078480183c904c9155e4ec8ba103b220ec0008fff0af2213c5d08b91177614f41a543159fea23f2085c0411ffa1a2434086870cf6082c2d282a902da1e342f585510216042462083f484cb0c5416582650559154e3a48fcc8a97193c32a88508a8f31b43114543887e40722a0c69b10c9144e02285130be21b340da87608a5b13cc2ab4525813215ba28cc52113e9145e4d382d112f105160a284c08a17216c77844f580023dc42f18eea89d3227421584251bc5018e48883e913d1001e065802f0d9e1b6c003806284eb09d440944e79f4a1c1a272c7050e2a2a8a0f5c55f03d5029633380a489a703e4523406d807a01b2261c35909963fb2159c5950cb60aca178c8970e8600440098834821301fc178838c81cb08cc072400d8212413c00644b187262b347a583b3106106f624481bc895f0c5c40c40cf88be033a248c6a10921117602a89a4826b04d422e440d8b4a06845c6869f10d9017e011805e81cf039c20641c5833e07121a7c6570b6d0d2e279834a801b00341a744ad8a16257a24dc883138912661f683e915e51246319907c89170c0c185444b8c521e8a221c8870799106620c89c088431a5c3498b14882f105c5f9416995f62c04559816913210dae07c83698ae20f741b584cb06b20da43d683c886d3132c2b88eb907ba0dac1ac83690a16145c4d48e5f09ae0dd421084431882083c75586af08aa05244538b3b0cb2205c2e58fc31bee1f62221c57107ba0dac3d644218ae20f74285836b06d20dd475c8e5f041e103e15182f71d6d0dd6355837487df3aac10743a5960a2b8c2a78b08873706dc2fb8524870b01ec2d2803b07de02c4370406d80a201b21bcc03d00d90d460c08e4707bd0cfe4bf8a3e867715342ba90db101d0ce63a68b7a86430c6c18a83198002083a187c0010291026e2d2809a860f2c8c58f8a9d14e61c8458e42fb8002126a0e9c1d316410bbe2d282f3167a3bdc05380b085d700041758131062e2cf40538eea85d7118c172c5a501362cf2164caeb155e0b6c51d42c39072346a15fc6b1188d08062cc8200857b15f469342bb8fce291a10bc30f042d0ae61eb8afe81a31a0433d885101a10ab64c68a8f059e2aba150c69905323c8a148c30f0912085e31684ad042d0a1e27d87a6850713dc80c427d80023dc213bc6fd1a9901b6000806c8087032c021408381061fa2138c4f70c2208a41bd40a38146154a136c1db1195099e33d8b6e84cb060c0b142578caa193c2df90d48453195432785911231089e0c880cc84470d4c1aa84cb12c908764978ae321062ba20b9c4f90749055630a8c38819305cc0648154840309c407241d383a610a420741d39a82104c64341c386721b5a0dec1291da9061e3ee892682db1a34139890282cf2b9c497815187d62b7a0a4c013003601b209ec04d018904e64cd80b7131903d60c088b681ab24c44908927127a201c49740d184ee06a2063c18d011a054205bc49709162652050c3c30cc5025e3228b00810f19b4819406993322aec5868b971629010e2be87ea806f110c3fd40158c220052000c0690306003400080a302c500060348187010e047408f8319062a00340a080c706020aa404b8fc70c26010c5d09007006e213c000409780d2061c08f811d062a00340a080c70c363f145d08043109e00dc27a8000810f021c069800d18ea021c7bc80690232082c07c80a0810f00340518e9700d301a4105806b81f214d2034c09701a6025c0358069001a1394180809700d2003403584e5016e03541ac8f7909a6099c17780d10fd2021c3ef40d5812e0344034800d00d6139418380d501c303e42e440d5812e0034225809700d601a400681150fd2233413384e7082a16ca05bc097001a044c068818b0b4a099a04bc097001a02dc37c82a50146003406a80f5109102de00680a3016e03546ea8f3708be183204bc5a5012d02de00680a31baa046c0068c75001a0bac09c80d51e6e3ca405b835506a6004c26584e9099e219c1178463001a03547948163060e38fc41e8f370666082c063814911860384502895b0ffd04e606a8f3708c6003406a8f2902c60c1c41e8f370666239c3378c75001a0354794816304163cdc453814881eb0ca443940998cfa1a0c32f4097812e003600680990cfe12f205ac103023d026604c800d041603cc29a40a58cda17ea04cc201016a00340b3806b0132029407a83591f8e133c26987df00423a0c6f540f5801a059c0358099014a082c10380f50b4a1f7c010811f1d0604247e08f0b203a04e4334874a827327ac50c8987167229a207ac1670132029403480f4826f09ec45a8f4081eb081c119800d0416047c741810302123c2c19d81c304b21024422898720b20a1a052c0a5016b003407940a5840e0264006816700d6029407a80d30b4a02d43ef40f5801a0fc42e440b5801a047c0838109020605fc030820b016a3de41ac84cf01ca0fc425b8087137902d63ad80b5045221140e98c69037902d62da88c3130e348c3af8aaa814b03440b3409982ce02647bc80a506b21334100820709963ccc27d84d3099e0e4c089828500c2003410580b5054a0a74068818b02da09f409c887703c20b2c18181bd097a12dc347867b09060ef476588bd0522416c07a88e5103e0c84111872f0e62))) (q (ReplayFast.packedGroup 6 0x14e420a40578226045c25d867d0cf63d5422f854d08c63c6463a80010426006c02d8057026204cc0ad85b5043e0f8472384dd150e04b4351841504b6200457083ed15f9087e089821300ae117c02d815b022e12ec33d8eb50a9a118c78c836d09ae1924096825b1095084e089845f18ea0dbc1b984d506a20ec20f9c4bb0cf2044c22f8c7502363d247768105088e2eac5d784d509ae0f7c01b847d1d1907462d28ef70b1d047e35782ae8227074418082fd0426047c08984b70bee000415c8e6d050a12841458f1918ea0e8c10780c3071603e4620821e83a3084c00084b7057207840f981d107460fba0f9c001042612dc15c81e1023e2cf408984a11e3201f410181f30482185c29886408483000410984b70572078408f8113167a01f40f781f303fe128463a808502920a14241828b1e32090420582c90b42074c6208b1f16462afc444884c8593084c08f84b7000205242508c751e320a2c15c8b3d03c20214089807d03fe07cc0f7824108160b22120c5a5048213f4230859b20fe0b261eb8c4115c10ae601d815d0b31047e17c821305721eb425b811f02fe058c4a482c9020e12842da82fd05de0c041d182cb096e128414580f90aba3afc1eb42c9896e0ae408f8107129231d400083a309423aac1ef820f010a21f215cc5a5001e00643ef426d8f5a0144136428b842631d47bc421f95d62abc1648ae50efe2b84243884c842712dc7d880f904260ae410f84a109063c64000809b11aa0a2a16dc3e915c50a2e18e88e70eb60a2c22b8b09126a2904581819105b6112a145ca47161a24ec58a82db03221a541918f4d1711084e57c821305ca2a4a109c28b15fe3c6458084a115f618a410f80011266064418e848305a2084c37c886311ce1e8a109cf191602128457d8629043e000449981910d2a29a4109809b147d0a2e10f80011266064478c8b0105d60a2c5498a691f721e8451f42b981f21284330821f1e3231d400082b901373b1c180809b02c50ae647385c91c4a0fec1eb82b916022be44998fbf147d087e2508f19043e3aac0918fb1023a0a1408384e395662ad455e8ab714ba098427185d90ee22a0c3dd82eb20662aea10fceab043d199e02d836e8cc33cdc2da421f9f6203e482d417b831a05ea04fc303043e1c0404f880c860f0c1c52544179852325c20b8bf48abb28fc5348aff15662bb457d8afd1526175c34c855c89931af47f584d506d6271c1ed85c485870b0c6a3402d9892132469c400d805a003227ac02d09e909d601682748a8f00b42a34653805a43021c2c02d0709193601687ec814700b40514083805a020a114c02d045109c6016827084af00b412b416d805a05b2100c02d040100de01680368c7f00b44dd4637805a1fda30bc02d0c2d189601688548a4f00b42934473805a11ca2a8c02d0aa10d3e016834e8c4700b4370461f805a234a287c02d0a1d186e01688168c1b00b44a54607805a22ea2fbc02d1199178e01687fa8bbf00b445c4545805a15122e9c02d10dd1746016886a8b9f00b432945cd805a20522e2c02d0fd117060168812832700b40c9405b805a016a2dfc02d0b81114e01684528b7b00b45354403805a100a2dbc02d135d16d601690888b6700b4518459f805a413a2c8c02d0b21167601690e08b3300b47754571805a31b22b7c02d1d81038e01680e2809f00b4027456d805a1a320c5c02d031507de0fb90bc8abf00b43fe44df8d56137a2abcaed12660fa457044f384063cd2256cfdd06f505a6217816883af16ac64b407d805a01f40eb433f847a0cfa216c8ab13b9109e01687ed21090f56211871c864306340c7800112510c6e1ae8dcc862f00f413e4313884e10a464b423f877208fa120c02d0c0e1722060c5691f0e030211ac4f3073e40543c44169885a325a06cc23504823202045cf211602012410180491eaa127457d804901b2022c0b48f5509060e8c22f86ab0af203e4000809307260c4c2c2855b126606345598aff0d2218a416e8e511ea21cc4395872d0e521e443d98f2708d217542e984a711b61ea2189c16901b201241d1845f08aa03e47908c750002146c189894512862454495890b20a10c4e07c8aff00920e8c22f83130baa2be2189c169031a146c06c8049074611544f582a115650c462b484ad11b905a663a899081b30824024c0d903fe012206ccc7513223c8458080d91ca22aca06cc049072605a457e80d914162bea0b4c72d0f661cc4394872b01f2000404981290c52123c792846906ee397c31c869101b223845688b35061a0b7425383d51f221e442e987a881b300044b4404980920992045c30d06262852024c0f91e4231d40008b011432264457f88a915fa0c4c057855f031a1a444b483eb1416238c57d81290c520c44559816911de3c7c5cb8625112a1cc4395808b01b21ca43828f250f8a012418d431181f22bfc348809316622be42ea83110f2229a43e48f6d05960bdc62d8a3e84cb0004499418985ea043a056c0010159060e47c81e0805b0c844198557062e3a5c5dd83170aae099427c8b8d032a1a2c0c48e5703062df471f8b7116d2003c1f08ba7202e0114016831b07a62e9218dc33700e21e3a18bcfc504c9060e18d83172006155c1328b8d03063f6c5b8895316d22e445be8e3f07260ef4022901702ca26743f186d08aaf439413245538872) (q (ReplayFast.packedGroup 6 0x3d2c1a9835507f63f6c7bc84cb001e0dcc21f8c451812359c1d980cb0afa2b9c105892e82f30f24620898c82eb1bd41e981cb0e8d05b62d284c682cb193c32a856c82c306cc679415f83b215d20aec5010aa5056e0da8512828b0acc3c341318c8e051487e412d8faa426208fc5b704b5031664784331ae502d664581190416184427b84b51fba052425685670a121b043e9834f06be0952010c25102b616541288021023e09cc06282f5016a08ba010c15d000204c40ef8f190b2a0944795865b0812156417a8595045e008409683cd073a2a3c4978ae3131a28ec572817915c1057606282511cce0bd473e40c58002165412882f5045e006c01082ff1e56195c328815d018a100a0aec59504a20bd4117801302ba3cac2cc90cc82bb09440adc2f51fa10506222850e8263077c128865b0b2a067c27d82f5045e08ac5a780130042172c3aa83cb0cae194420083b50f9d04b62ca819f1d3e2e5427d8288818b05b40fc820f0ad20312049c0930d85047e32b86510ad904566bb842f1929044e2dd85c3051101de100823c804f13dc2c8802680eb01d403b85c4821715c4299408380fe020a011cffd1fba008c1bd84f71ee6297c11440f189ce1f1206acc8513460eb202dc4e91909015e085811301aa046402d84631e32000402b811f01e204542e440f18226035408c80571faa044c231805b0a6a0004089845f01aa03c40a4840681e331d408980d51ef2000478c846300b6046402b812d0eae05044738c9712da1f9c6a58161075203c4715412d98ea044c06a805708c6046402d845f0002047c1fa811586020ae425d87f10cfa09b202bc11301aa046463a8f7908be118c78c800100ae04541fa81311d6d047e17e8eb6822b31d408980d51ef23c6423180570b920b1202bc11501aa31d47bc80570602058c3b98c40822b047c63a805b00ae00041078f8702cd035602d811308c614d406a810b89420d840ef81e481ab016c089845f08c63c6463a85a5025a035420485b5080e101485b8181030a008426b84dd099e0e3c22e882102162c940ee8b2910fd042e089845f00b631d478c8463025a03542da80010262212206ac11502b631d40898f1908c62a1c74685c9023e1be42d0805b08be115400085a503b6077c2c68285049e138c3328b85021603540a8c49902a22b9a085c3a50216420c5888ae907ce2bd20adcc751e32044c231845f00b604b40ad88e90c75056e08a800118ea044c22f81db1e32118c02d812d0282056c37c811f041e21f4474907a82b71d5c47381331c5e03c4707411598ea3c64089846308be015c02d812d000204543b9816302630c0417e85c911ce19bc1fa411598ea3c64089846308be016c0968c4115c22b8c57283f9022a35a2096cf4b06aa0d4c1fd8011002613341c784071ad218ec1d28115967a04545738aeb15ca2ba454784210af6121c10b411587660e64632410b927a24bc2a7893881470644150405b98ea044c23180571eaa2efc355812d0412120c22f84551e32000408585b10b0a255472d85450ace1594098811500b60614826845d1e920d54142815b02c2028c7ca801b080e057444984e302ea1ebc2ab88e90b422c9c10e415da0c623c484b415b9092310418083f480b70454355810b0b0a15944aa81310ace31d408984631eaa16c478c815b11320d541a98b3d001e004c0f084cf213a057c18086a30806016a0adc11302b6045c31185f703c1056e4fb80f6822b1aac08585850aca08244aa813118ea2efc089846300ae3d5409685b10a8a3c640008119022a3de420d8e6d057220dc09e8b3d188217dc4e68a8f072a2abc1688aea821731d4089846300ae3d545df86ab025a082478c80011fb612b47fe83890216056c08c811505723e5c2fb8c4104ba1dfc402849b1b55056e08984631ffa31d47ed82030262056c0af815d03c1056e201831501ed04c60ec81db1162058a085c20303022efc63a811308c6015c355812d08be16042a88f19095a3f6c28d84550002169482683150b323d2408582f31dee04c413188e9143227ac5348aff16021e4c57c41318226118c63a8fdb177e015c355812d1ffa0e2422f8209000204be59483f482172efc63a811308c63d543558ffd08be16042a88fdd1e3212b47ed82090c8215b42b885ed0df209cc0858161067d04b62b488dd1d160f8c7fe891280b7428420c40578226117c097860d00b60dd40898131023231d422f812f0b9a132c1a9805709663c64250805b0c3e118c324860d0a9a04b4468852708aa056c17482af11d213644c387d913d6161c84b415b98ea3c64089845f00ae1284259812d0a9a234418c413391ce325a098c11308be015c098818518ea132408d41318226117c097805709663c64250805b0c3e0bbc7cb412f8226015c22f854d094231d478c84b3025a23442318001030204c430f8053025e271c31b83d9099a13643d59020825f05fc08980570966117c78c84a10262187c029811b050a31d400783550a9a04b4468815d0302149c231875918820c6426c8481055e3df44538df7060d04b6333836d0b3a04c475e40578226117c63a812d00ae0dc45a2835506a606040978133001e13341c783de825b044c22f846318ea07cc08a80531fd61af426a835103160f6c1b440578226117c2318f1918ea015c0b5816503ca0ebc0c085b515c2) (ReplayFast.packedGroup 6 0x1b9c1358079000605dc00a81551dc61c9c2d782ab0042190c1718d36802b1b3c37381770006107401c80ef0012035c135802b00f2005405a811504de165401b811a822b1b3c37381770006107401c80ef0012035c135802b00f2005405a901d0e4e0d0c08a8f65037a093c199817d212e1d8c32182ab05c502d658d846f0686210c2fe814503de14440d484530439005603c802b04d600e437380ef01ae0024001841d02ee1b3c36280b51086058c4e88595181234846a787651ace005411586111db23c64102828c82c70d0c0a2c115214206f205ac34304be02d408a8c0919d206946b34115802a13dc0aa80f6816b165413c826f1812348403381b71ace0054115864f0add01e63738003083a10a46b1802b04d600e437380ef01ae002c0018b1b08ca10a42fa8a4f1816356c1348d7080a7093c074402b84d600e437380ef01ae0024005800308521b6c1a181eb016a1c3c527802b0686311c1d08f5a80571f1c80e81150076293c58d8465033e356c6758d6f0a06051438d805300f200ac2fe864d1ec9051621b84491aa235c41b2839f03f1045601d84f704fa334c38d81450bce0d8a05ac26b016a0d0c57880390dce03bc06b81eb0a86000c80e8437001205dc0b18d531aea045428083650d661cdc1d58ac882c71b9c01c80ef01ae09ac0f58b1b0686293c238804f0f5a31041e48179147609440b141eb84d600e437380ef0016000c20e84290db6358c05a8d671ad2095c62281eb03b633f20f5cd6903d614f4177426b80721b9c077800b00060d0c13588e884f711bc2b7426ba0fe11942198d7f0072202453a8d61073e0e0472e87371d6109a61cf83390701095e1dc8f5a83d70eac6b441bd8072019c6078c0d181213bc527901d0a8610dc602850106ca1acc39b8c27159105de217800282e319ec25d412b85da073438040a3800224cc142826b000215e40518095041d028e55989eb05320fac59b40959f0e2524226409395760b744cc402581f2024c13480248127025407c812b157a2c2454d8b151336175422b812902e20b2c43880931626028c2a080fb853227d2051c3f90e5e1cc439587750e521c14130843d037a29c40bb80fb0c4e0a7410d827b0f7e06840f58a1e812721c407c8b150baa2af41868001127a06441018881143e0a64051902d015e146c049872a82e32af407c8b150d32266c000893d0252115c2ea830d032205c4589820313ea287c86c80a301be02bc395851b1492024e04985b1101a0404538417188ae17540c882f313e904ae04a80f90002121c095905b103e0b740b88935160e169c1174171856e39ca095c629000205c448489831332264c4bb85a71f7e17544b3847b0e7e0b2c12b897104c223040954171800205c473982830f0a2aec49d87330d2a0b7486c409588be19ac04a42839ce61e043ba82610efa1f242d38891094e0b2c438864b14ba095e10d8a0282e32ad4583818f05ba0ae2012c0011d562cc422a82830c52009449a8a95160e264c0c687790d2204a42d68a40804b18a41fc833f02e204a44cc89770baa1de423d843d12ce1dc412b87bb004a25c219fc3f90c523aa43c0877d0eea1f24130833f04ae25c219fc3f91d521e043ba82610eda226c2078a2d144e0b9c7b642839536266c3bc88e7149217240768c9684af3db410482cb0e7e2c447cd82f71ff1005627b801504ae0a0a191c5a50c160d12141c6110c920a0a18ac36d06de135c882430788be0fc211cc53d069903d602080f4846f204411c8236842b125c7c482dd1ed107462b08458823b3ff4782859681fb085407e8c2e814f04740e880a7119d0bf67c68e62813f027c40640d381a6109a13ac17f04e9091e2ee85468487090c12341f38d3607ca01bc185006d017e176805e85e70a641f242ef89de1aea175c3c107090ba622a83a2819306340644137820e04da13dc21b04f50b0e0b081b308660b0a172c65904f204e211cc239048a32020b0cd2b02c235f20d9cc83192606cc63e4237992e345c11b881085a3101c3cb42bd857a34a2164cfeb0a9a03da162cccb0afa332204fc5e9013d054e2348153083e129a15dc21111e90ae62d38228856f3e0c72842b39ef23f6c35589550b0a159c1aa89e7001e26fa157c8d505510a861738eb68517348c2148c82851302140f0426d9246348a013c581004d025e211809684c71624208843907fd09562b585670ad2223482a42419e5e42742c2422f832208a2115c61106f508a634a87091711088e7a7851107c503564a08b2c80930974024405b84120aa2024c5f30c420aea00bc017023200f41aa8fc701aa016c02440d5807a005c08c83551f8e13d406a80498746012200bcd3b007a395c26582231f8a3f1c310822906aa005c1de8fc51f8e158412e87e70fde0f7451e422989861e7a00bcc851f8e1f9c12e8fc50446187401e8e57099a132c00b8d3d1a6e19142188a5484473f1c69e8fc704ba321411189cf1a31088e7e28d38816b02d44f1421f990a346411b8d08843b152c3244217938e062a021c02f09d6010a109c4f91e09024601c809084031cd4434838b218a2c640c541f98f320e020f9c6990d2a2d720f2c58b01b60d020eecab107d2249a09cc56d056e16ca03bc23300ee1f9a05bc0b70272123c2468aea816f2b9405b8b0e839707740e583fb1ad1077621f82228397)))) (q (q (ReplayFast.packedGroup 6 0x34e404480171802010c67080471a620ef400e81e0808f011469c80171802010c670857d011217fc00a83930e1634bc02e83d107e500560e58045002e022460085ff1a7234bc0178d3b09d6010c2be8ce100ca1c2c42f8d3103c207bc2aa852b04de0052022cfdb023e34f40448017180234ec02283bd0bfe34dc0b585930cc61914000890e808b047c69e8d3b09e2321427c8017180200bc0448d31008a0cdc038853b1a66011c29982130b5213fc6708ce5032a1c7a023c11f1a7a17bc30c853f1a31011669d8d310a7630fc022851f07a2019c1bf4045808a30fc6988071005e1d3c3a8874500a6036c6848409086e10fc6978fcf1a7239c400786b51d0e3382022c045008e338423c8d2e80a734c419b86b9032a06642628ce11a1211e42048d2f086e1fbc1b3401d83de30fc1c990030bfe00741a48d2e803b15f4275851b005e0184032885f003a15241e883fc803b34dc7d7873d00a603a469e801d190901d62158ae080e72a044f3403d81f203fc01e8075041601cc7ee81490746117c08f8c831dbe030c6128ae080e700f487f80ff0d5616142b381f70aca156c4aa85b100ea082c73680c91cc601cc1e7892f142e2ba45718a65105a175408080f080e703fc10586ab0976255487f8e6d027a161459581f700ea076c175807281ff082407c80b4810709b4570403d841600f41d18e5709f201d415983c70b62398c22f86ab0976132c7f584cf09be0f0c7e3808b1e423dbc0a48599029637ac15582b5046e0094521407587263de4104820b074601d42b4907901f200ec05a8c5680eb0e4c105808300ea015c842408387261aac62083af01060e342ef8a5711d61334304810a8187137c045894905a1027e10480b480ab000449c839300aa27c482e8b11031e0c7414c8319205a030c39886ef013e04940938f870f1a2a5c4e88038813f030c0008939011a063c10a8b130d422bf424990431f6e19dc52282cb152e073444f8635013e00e478384af02fe395407f88430235031e000820f010f01e40a1808680f32c441038939161627c40a38b131e323c8417f899715ce3adc0ff818d024212341428a1b015e103c7b68afd148a29b407683bb0346031c54b86ed0dd21c5c3828fd900f2079a0a3cb0b028e053e02b8996828f2c4410389390242051c2078a44828f063431486910b5a2bf20a1c207127202342e38ae6810309d4040818a8243049c0948a9716160b9c043814702863212043c121010e049c54b82e70d6e076c61f408793e2081c49c8afd024206342078a4501da053c37686ef0f7a1f4487c8eab01f22c4c22a8b11052e021a090c2cb1d6e0c2c58982df0546291204ac62b0ef501a604a82850242000405a853500d227740aa90a114f62ac204ac095000202d40348186812b3c2c1428094823b0a4401240c9a1fe40c205ac0b5050a169408e84cb09f213dc03489dd1576082c1d1845f15660b24064882903ba03040b140c98746117c55a8ab300ae260c26f8f21156e2af401282d7112102d67858107050a046c083841b01271aac2c2406980ae000410b8f0b050a218c1028069053227d44ab88811ca21cc437786dd0126279c24b808d019202d4113409380ae255c728872d0f66022c24a877b095218a44ea89ef101a12740b840698322015c58a809313321a5419287310e5a1bbc39487b300d22ba404584950432054c58642198002137c5058f9280d32c5434a819100ae024c19287310dde266404685a300d2134454c42179e160a143508f190002041c6c684bb07e23c84241849f040a086457483ed07d22c4457a8e8b00123ff4489821684331a6414c89e712ae018c1f6808d13e219dc745811f035e2752102c911053224ea0fcc18d0322260a06cc21f01b2320c11d8d0683d700044b641bd9f0e00520dbc50b190905a645983131595058e0db80f704160b0c47480c5029205a40b186e282d305a40de81631af106f664881638b02160c30d85bd088209ea062c163018a350a0dbc06b05850696392889f1101067e3ed8d7e8327231c2f080271f5905f62c08583027105e60378f7b1a9905de35283231d15058e1898c870856352a00ec2330039021e043877a829705242cc8e6d027d009e08f80f9074614d2011c6130a6a008c2d280268047058c1298613023e008c0a541638c2613dc61c84f70412184c15481071039009e30984f70c922a1c013852e82ab2ae41f58926828b06440c7890c81230244643411f8c2214d425a86110a0e136c7fe84d704e2160c25d411584f2424a081ceb50cb63ada077c11f055103ae4e389130805035e26b84dd099e064c7ee400d88be003205ac061219901e610881c11e0d019e21f831480ab12640b340278b06009a01cc1cd0ae900de22f8fb0805711541634021820603aa00ac1a700aa088a004c31121fd000e373800300720864004841d1a1e1b9c001803901de035c21982190012345c2148d1108be4072004c0390dce03bc06b8009000605dc367826b005601e400a8021006e3b8c0338595203a2c6c220863300a618f430884f7081a3bfa033c067181900de2ca841d045600dc31e81bc806f093c0be4021802a01e4015826b0b2a00e437380ef01ae0024001841d02ee1b3c010822b006d008600a8079005609ac01c86e701de035c0048003083a05dc367802109ee00de85681bc8043) (q (ReplayFast.packedGroup 6 0x34b20a5c13f08e2110a022c2dd0089024621583d480273c64064809100261fcc0b2813a82870a6c0ff81a68027077c0ed8049081e0c642ba8087002502460248505081e0c62019c0330121021e0a8814307ce021a006c05700190006000818680bb000402e40478002011a021c001008500be000802e8293000479641458002051207ac5a501e9035600080d4828f00047f741138b4a044a084c5a50211050e000816680c70004031413d80022472097c0010c71049e0008624824b00044a741218002421208fc001123d044600088f2821b00041fa41018b4a222a07fc001076d03c6000895c81d316942e840df800239b206ec5a50b71035e2d2858e81a3000483d40cd80024132064c0011fe5031e0009012818700047c940b18b4a02c205bc001122d02be0008920814300044934099800224f204bc00112210256000891a811b000449b4089800224ba043c0011261020e00089348103000449d40798002242203ac001127d01c669c857d1a75019e16587230c95019629483b30f5d01760f780d1041e0a6c19681fb0a220202029c2030b81012602982090091014e01380528093077c0298049094a0d5c78c820b1fe61eb4101869f048203dc80981af02da02641338fdd0d4603ba029cf190092082c252849f21fe3fcc7a58e9b0f5a1e2c0ef820900a6017422f812e80bb0abc091405585260a52029c19b0a49012610681df004e0a3a023c0471279006634f831d0b4a082c07c801900a61614158892d1e42155c02483f507d22bd406f8a3c80a700640c8831d01f202d4193872f0f7a2cfc28d820b1e42155c024887515d20fa457a404985b62bba00cc0f90d3e15a474580490d0218cc029831100aa0f8c7e580191e42181a02acffd1e42244a029c0f903220c7405a8327009218cc31a86810d3e3a2c01387310e52014c331848300aa01743f38a43145a180c1fb845f1d95017634f8e8b004e0124029825c80ab1a7c745802701f2012402986350d0216942b480d700aa0a7422f810d04b5015607c831d009218d415482030221014e340869f0ad2173c25d40498d3e3a2c0138569063a02d4085856d1dea13e402485eb08be014c15481df18ae3c8404140538d3e3a2c01390b480931a7c74580270cba15a42b6810b09f23bd42b88ffd0b4a035c2f683110092014c252849101d5014e34f84bc8093041c34f8e8b04160b2406080f702920c0c17a82fc808f03e402384df161e011c7b7899b009212245804049808e3dbc0c8831d016a0c9c39887290e5e1dd458a808b0746115422f8b090f9a0fe418d8024808f015c575899b008e124c580404795d6266c04686771536064418e80b5064e1cc4377804705960bb40ab8a4901da2c02023c04715d6266c0468191063a02d4193872b0e0a1cc436e872f0f7a1c5c58a89f50e7a2f7c35b8211143e07040f680af03d2079c53880cd0ce213440da88e70bf5011e0c88aeb063a02d4193873113360fa457b808d0dde02dc587867702522a6c7db82cb167e43fc7fe8311010a060a022c5a70baa115c342404395d62ba44978ae315c2115c34e403189d634ea017c859063e064449d401d80ae07e200ac0f9003a000400a8069041d005602b8997003a2ae402a8ae71622005457e8949160a175422b87b91e422c4a00ec057010e265a00ac0f900ae005400e8b1115fa29142d5801305960a144cb80ed010e2ae418488590e321cbc58587130576092a00ecafd002a291400982851e32265c07682ff05ea2ae454b905d0e3a124c7908ae6802b004c1818b11050a004c16580151572216439687b315fa2c4c18082ed132e025454b401585ee004e009828515fa000415182a5053a24e455c8b1114da0644816872f0e5a1dd43d98057132e015457380c7002a2c4c4b184950b4e02541148a9713422c2a00acafd061612e4585845508be09845824013829e291400982d915720b4c54b82df16260b3400a8615010d0056522801305b22ae41698a9705be2c4c16680150b2a081c14f9065029208b200aca4500260b6455c82d3152e1cf4354807880272bf452280ed1909001e69d8007004e34e42758c8509f6004c69980151a6a005c600857d08b634bc00e899f0bca38f4379401d802e30040188d3919c2425c2914007803a34e401786eb0086001a017c015005e34d200ec0131a66146c69e8589002a34d420880171802321400e80dd02ba34ba009c013190900be69e80491a6d004e0178013003a010e07c85a8802713ec1be8f5300262c6c0218d37094603e47ef404389f61e9c61f80151a6a120c022402f990a011c01f8f531a5e010c69c80151a6a13ac00b8c01190a00c41cd8d19005e34dc69e844f0cc61f6c322815b162a342467087a101d101263318096808f30fc69780431a7200bc69b80151a6a0116212814d02d62642021c0271a7a32140218c3f008a001c69b4045890619140a6866302d6266a021c4f9002a0d6c25b402f802e30041788d31005e0f0c61f85ff0afa1c2a017c2f11a62005469a8f4b06fa321461f8d3d074e01d200ecd3d1a72005469a801718023214024815b0fb6338474e8d08800f34bc00a8d35002e300461f85ff003a0bc46998c8501ba009c69e80070ed2098a00ec02f1a621fbc7324015802a30fc7a583c31a6e32141438d3d086234ec32280a11601005669d8015008a) (ReplayFast.packedGroup 6 0x10842eb852111ce17ec0ff87bb09ca287a017c40f149227d4580802f01f22c52017c0150bde0a5c29090e3008e17246e14013802612941be807b1652129424f80130c9e19545728ae1002a3c6407c802f07e20c1c85b8ae307f20b1401085c30b76044c37c8141020101ee252837d1e32004c32a80f90fc20dac18390b907be044c05e84bd0242310408c810c805f13dc0854021931a2b840768a3a802703840098103094a127c0428f190caa03e474d807b01923a3430384d51eea00840174013894a127c07c80e100263dd474640e1894a127c32d8288801300240c44029801200a205cc00901710356004816c80030024000405d8012017200ac009002903460048148819b00240a2406b801201aa061c00915f9030600489f0816b002406a40b1801207ca043c009010d02ae00481728153002416a409f801210b204ec009025d024e0048124811b00240f5408980120442041c00908a101fe00480f080ef0024453406580122282031c00901a1017e004815880b3002418240538012030a023c0090a6901160048aa8808700244d8402f80120592011c0090631008608a81ac80330aac7eb40118012047a007c00905f500363d78647107d002607c86ab001a00247458fdd004e282c04583a308be12ec1888405077a23a2004c6ab001a12ec24184df01f200647ee83a308be10140b7816b1e4212b404582091ede002404f8021001e004401185a71576006c58640239856032c6374021962a2af434c80468033003435585850ab6396c07c82e91ede3c84104808b09be0e8c22f84bb0b3a120c05a800f0022006400d8b0d16061a74587401b804a0aac301864b0f0a1ccc017401995762af44c18ab7156a1a4408e401180222adc1fc8ab48023003c0fc8011161a2c0c4ca8045161d004601283f9055618b45838b090c960f12007c0a100f20264046857f010500361748011001200346208019001a00440e588dd0042046401186ab12aa16141aa80630ace003c0d5801a8033004400680090e71003607c8209155e003434c8ae8801b00341048aaf00320222006c00d004208245578285006e010a011c01100123f6c6208581001a00dc18880210b06008c1018ae1028e23a2010c021001a4334776805280430024008800d02ce209c07b837d1fb608240e880b480230034010805f00b2240402f80c10021017e87f80108043004487f80110ad2002410480570042055c07482a50ae500860088fdd1ffa00342b480090d560e8c25d811708be03ac7ed89c72022062c1c38473104a09cc07a401b80120192008c011003600242aa81e1049a080c1818711054a1aac1d184bb022e12ac47d846d0316008403f80cd02123ff44754049829a34cc8518c8480231aac00680110092003402ccfdb01ed01262798fdb0a1a016200dc049001a017c7ed801b01ed017e02486ab001a004604988eb04aa00441aa80f68037155400480270b02080c0f082090d56015c4478f2f0922006c18482e511e9016e28a8f328093015c07c805b020e01241c484d5099a0802024c049093e3d52024c20901f2016c08380090aaa078418488f5056a0894139817d0d5623ac03f818a80570a2c0c14009801200360b583a2801300ac872820900be002401585830b02077c04e83a30c323ff4011804901523a4c02b80c7001a12ec03b855f02fe03bc325829d015628ea054c05f013a00ac2c085830046137c04585d311d1017e004802b013a0e8c30c8fdd004605dc02b803700be1274045840511d1017e0c2812704060332004c05f0056160c25d80370782002202fc02b0b02440c2c181df013a0e8c30c8fdd004601241048057018e076c0bb800d09563b7c00486b708e603bc3258273053a06dc4c0402b80be3d2c015807b00be1aac475402b81c200ac04e80b100be00cc02b80c9053a15e40548c07180614ec1cf834a815305c43d7402b80be027402b80c9005602c414e820902e2038405487ae81c3015c015820900922202054c12d105e42640ed8aaf131a380416e82cf0a5900ae04e805f03be02c414e82a50092015c0648203034e425c02b820900560e8a02fc09d01620a74152820900921aac02b895521fe396c2c284bd10a6077c0ed80a90ace115422f836d00be0882058c05704120124438809d0412077c07082a904be02c42bc8c85180234e427686f7031e33843e5823d1381063e84b87cb1a7a053435f8d0881c3118c05886d9013a082415740b18092038204ec0f9013e063c01f8f4b013a02c408d418f83b6077c0c781df01ee34641048203009219242e481a91736064602b864a831f34ac641818f0866346a0c7c0330af234a46958d1b19ee34643238238831b01ec05641898a6a0e5a0c3c0df00ae04820c1c1831a3500f65ff8183007a36cc6da857d0029060e5ff8d291f8a349c2be803d002902be12c821b09c102561199064805300540f583ed00f2020c04683f9086a1dac3b787710efa1bc413087cd067a0254057802901410436081810c82ff015c23f8189095505de7aa853482e3080c0d3416d80720c620b5c1190079059e15980f682cb15d418c416391b234d20aec10705f9056e00388de82af15a40bb415584123df202cc05901ed05060a0856c82a70b5c39d415189e21d4a0a3c55f028e186a09cc32b0271021e0438014829f27440de414d800e))) (q (q (ReplayFast.packedGroup 6 0x12c0cb87b0800b002c62380051899002e18b81950016001467f8c8f1aa23444386809e801706546828d17192e356406d8035066a012c0bc40058afa010a001c0810546002c040800503b601740488023039a006407c85290f5e42643d287410026020484b809b010600b40018c928033008c0e6805d054a425c430809b002625440418c931ace104c3b3400b800a0204048805d0546008c0e6883f04b6076c84b87af002638fc14e82a5014e3f5c041802d192605446b3400581020a8c0408091000a093c0058af10032093c76382c100b500660a68d3502b6321464f8d088017001404881e11fc612da002c09100160014600400b8102002c019809104b601340118019072600a474e8f87018a018a014d099214e003483a86048033002c0628ae100a6030a005c0810122078401483c3096d0016040809104b630446078c0b17de304c5fd85f10856191c29e8131098214743d887b50f6e39640e186e50e4e302400281e300460c7414d801905c1001629e800f0392071c00281ff00161f5c00040298052078c03e4029854a003c0ff81e1007e029c0c680ad000e004c0148083198a12f2014cd7b1afa34040148d5d0c8e019455083eb00e90246040824d04a6077c0ec808b03c60244049cbeb1826302c6088c0f17fa2fbc1988bfa8123024c05180911d5e33fc6828c7f0fb633d2051cd7b1d5e3402048cd711a2a067c64a406f931235ec680806f0121028671f8beb037230445fe8bef17f630140ca809f8096036c19a8178812730c46268c3b18921f6c6234091837635f46898c931a0207946aa408b85ee008a01ec3bf1cbe00f4049407f80260b1a03ec2a3004501b6194802100fd011623180b8808717c402280b5008602440454059839a016a027c00101fe01641f5804e80b7004c0c84025863e1c0c066400f804626dc02b805b001e0ca4151808100da258403e8d3905be009204cc163190901f650e8521002901b602d81550045016e02d806d010203e40118dbf143a0a845068a1f04922842036c40f0045016e011810700b60bdc13f832f0cf60a0426c8f3309aa01f43e381e080b7041c6df84d9026e12fc187806d1e66016c09c86a91006021a036ce6302ba19ec173832e80bf103c040404f8dfe145a026c2a3010100f616e80258026006a006c00d212d005e23a90c280130024642801702c5007e04085c9007a349a00ec7c7016d000607c8015017e028400e8ab30026006c00a869300ae260c24a804d156e18a409485ad01022aec2d3801f019600040bd81530c96009406a8f4f0256053a026ca0b0001007e07c8abb013e011c00a805f061e01341a1804f003e02f45578a0b156605a458d81d2803f015c4c180130036005434b809f008e115422f8ab3156a169c24a85d50bf21f043bb8729003e2adc5058aaf030e14da02fc09f008e303a027c9050141013602680f3009a011c04f805f06f20c5c02780cf20b635ba02fc09f008e351a026c01513ba017c08c846308be060c023809f1a8e011c02b830f01be3de41ac8fc706f201b405184cf007a013402781b302c2178c04080af027e107c218849d1c4d017e02f801300362acc24a80571305017e02f8463013d017e06389dd00be00040358c23077a026202fcc21185a017c05581b117fd031e00a80bf955e02f61f680a0816f1bcc01140a5811a3d2431f408f8026118c2e4408d84b208dc0404089a0ca176a043c7e704ba020200fc5d508ae007a040c08100290216767802716f1020626980b707da1a5c2f78013010e359451d801b1482282c2ea8a43010a28cc75590d108aa259c51f88e71ce611ec3c08ec90f7a0202043c5ef1aca0fb451d8a0b148602145988a32810b004c00d831d00ae21c44b3848f11ce08ba040c57d0bf101ce2318eaa805312c46bd402182be008a009cf2107e203e40108013002a0fb404040138d4212ec24f8483060e01cc010845500263c6400a83ed011a01e42d580ed005101ce061802100a70fb413240218d4212ec24f80131e3203e4183804715c2014c0108a3b03ae2ba2029d0b715c200540108ae515c60fe416240139e423c6407c8013131a014c2d0840f07e22abc190845515d201cc00a4053810e0c0c350865f021e3c840098ae11e32103c18382ad129a06da009c013010a014c043c3031e421a8432f862f021e097414e89ad06a9021618186a10cbe18c4790848b010a3a340f0405386061a84009865f1e423c6462080c704b6097414e80be802704ec7908013010d00f664982451af900ae01e88ff190600ac78a402f83be00fc73880891e960efc04c8f4b07860efc01f8f53014a3c841c980110192015c22f84630116076c047840900a6105c2d380bd005d032612d823d01a102f624a8092814b046400b824304ba03444da836b08be3faa04cce5f004502267a583c31d6900be6cb8e371c2a05d470e401b81f200bc55e801b01f62c5200dc0a5005e2af402b899b013200542b1872f0eea004404480f915d62c540458a0b161e12244a48b0908ae0fe42ea843b06ba006a052c0f9162a00bc55e8099002a0a142b187310e521cbc3de8057133602f450f80c907d62bdc0448e5f15d60ddc1c1808b161e1224094846b08ce19b405284110c01032607c8b150a32005205ec02f00f7078c011402f802a27d4207802f050a0a7c1538a71162a) (ReplayFast.packedGroup 5 0x8c8668087011a006408d80e505ce041426b8fdd035a02ca000c0030026017c02b807b0002002c043802701f2003c00d8d271a320b74054400b80d6077c0ec805f00f6000c0058463001e0af400a400b80be0be4091800b002201840158f0b0c423b3c3538247001900ae0158d2919ee09dc61e400380d6000a014c09501b100161198004804b08cc022401f8466007a011c233011d00861198088803308cc052400f80d2003a00bc233068d0046242800e801b0374040400b9d060202004c1fd001d001e02a80008007015c00140058b9204ca001c0030466004c07c85c911ce325c05c8d7c800702040018119054600140018081053a0a9402b845500fd001602b8081000a00240ed8605000600bc019802303c61ebc1529099046a20bc2ba81170b3e001c84b80130022019c0068a87072100260038005212e008c0f081cd0026192a002c081054a000c08b829d000e008c14281a100ba07d43798403005e167c019805703c6000400a8013006e006c002800905ba1cbc2b18078801302040a68d3b19f2002411a80e708ee34c2003c28501020c0400082cb004a1cbc0ec81df04a609340118003053a0a9422f86fb1c7e078c19d80a1000a06840da806f0a51001600a87170df606ec290906914dd000e00180c103aa020400182a3000a0a944f980230002030414e8285000e007402b89cb012e158c397871707d627a401c872513aa03f469c8031029a32140ad8ef8801334e40188048800f03041518001053a0a1416587030e5e1c5c03689cb034239347d089ec800b020404d80031d8e0304011800503be069403840058102008c0f18003054a27cc002824d04a6076415f813d012500160f081cd039e004c2bb80d7000e0102001c08105460204001800500160a94011801915e200842df81db039a07c4329802d00ae002400b824f005200ec0e980e3110e052c01a403b91ae030a00bc25b13ca430c00b84a3006b310403b40098102000c15280050032002c0118021039a0022016cd47005a35bc0ce8c928013192c004402181020a740f0803b00ae004c2ba808115e200841278029009e1efc09a80ba805305346428d090132327a010c57515e2020412d84fd038a013c7eb80488033008c0038059000e008c00081e100ae00f4069400b80a2050c00e40058102000c1528061050a0b2c126825301160c0c18082f703be0764176898903c6000401280b10e5e1bec0dc81bf0342008400280c50032002c4058d48801709340058c471a86323c11f8d108033345c64b8c9f1a95002e12980c5054a17c404e4005862e00146258d7f1ae2345464a8d031aae3f9406d8035066a)) (q (ReplayFast.packedGroup 2 0x1ac00986a708c6015c0c98073162e02140108e5500f600240c08016800f0c3c002800100061aa400e89f9001d00160008003008e004c02b8007003e009400240079d56002c02b8013008e01840008003000e183c68c81df03b20032007c029010d0036003807b0055002e001812308aa3d24000801300ae) (ReplayFast.packedGroup 0 0x6001411880050002000c187800703b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23235 : (runProg 6 (evenMask 217) (s23235,get4 s23235 0) p23235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s23235 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4146,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5297 u84 84) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2108,(R (R Z6753 u18 18) u82 82),Z2108,Z2108⟩,⟨Z3096,(R Z7761 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z237 65),Z4492,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1392,Z5640,Z1392,Z1392⟩,⟨(R Z2347 u111 111),(R (R (R Z7040 u18 18) u74 74) u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z531 15),Z4730,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1543 86),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2597 49),(R (R Z7199 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3524⟩,⟨⟨(R u79 Z748 79),Z5137,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,(R Z6135 u74 74),Z1896,Z1896⟩,⟨(R u88 Z2892 88),Z7332,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4206 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1267,Z5487,Z1267,Z1267⟩,⟨Z2147,Z6844,Z2147,Z2147⟩,⟨Z3121,Z7834,Z3121,Z3121⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4554 u36 36) u100 100),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u76 Z1430 76),Z5686,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u112 Z2378 112),(R Z7081 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4839 u36 36) u100 100),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1628 u24 24),(R Z5800 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2665,(R (R Z7232 u18 18) u82 82),Z2665,Z2665⟩,Z3593⟩,⟨⟨Z917,(R Z5165 u106 106),Z917,Z917⟩,⟨Z1931,(R (R Z6194 u18 18) u82 82),Z1931,Z1931⟩,⟨Z2965,Z7634,Z2965,Z2965⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4360,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1300,(R (R Z5545 u36 36) u100 100),Z1300,Z1300⟩,⟨Z2218,(R (R Z6907 u18 18) u82 82),Z2218,Z2218⟩,Z3175⟩,⟨⟨(R u79 Z344 79),(R Z4593 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1494,Z5719,Z1494,Z1494⟩,⟨(R u49 Z2511 49),(R Z7146 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3326⟩,⟨⟨Z671,Z4881,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5835,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R (R Z7251 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3641⟩,⟨⟨Z1023,(R (R (R Z5225 u36 36) u84 84) u100 100),Z1023,Z1023⟩,⟨Z1959,(R (R Z6231 u18 18) u82 82),Z1959,Z1959⟩,⟨Z3006,(R Z7685 u118 118),Z3006,Z3006⟩,Z3863⟩⟩,⟨⟨⟨Z141,(R (R Z4430 u36 36) u100 100),Z141,Z141⟩,⟨Z1343,(R Z5601 u106 106),Z1343,Z1343⟩,⟨(R u76 Z2278 76),(R Z6999 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u65 Z446 65),(R Z4661 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1522 u22 22),(R (R (R Z5754 u36 36) u100 100) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2536 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3413⟩,⟨⟨Z717,(R (R Z5092 u36 36) u100 100),Z717,Z717⟩,⟨(R Z1786 u36 36),(R (R Z5887 u18 18) u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2824 63),(R (R Z7271 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3697⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z5261 u84 84) u106 106),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6675,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3051 127),Z7726,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4158,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5424 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2133 u106 106),(R (R Z6758 u18 18) u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3105,Z7765,Z3105,Z3105⟩⟩,⟨⟨Z247,Z4510,Z247,Z247⟩,⟨Z1396,Z5660,Z1396,Z1396⟩,⟨Z2355,(R (R (R Z7044 u18 18) u74 74) u82 82),Z2355,Z2355⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4758 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1549,(R (R Z5778 u36 36) u100 100),Z1549,Z1549⟩,⟨(R u113 Z2622 113),(R (R Z7216 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3540⟩,⟨⟨(R u79 Z754 79),Z5146,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1918,(R Z6155 u74 74),Z1918,Z1918⟩,⟨(R u49 Z2920 49),Z7361,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4226 u84 84) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1282,(R Z5514 u106 106),Z1282,Z1282⟩,⟨Z2151,Z6870,Z2151,Z2151⟩,⟨(R u63 Z3127 63),(R Z7838 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z292 86),(R (R (R Z4561 u36 36) u100 100) u106 106),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1442 u84 84),Z5705,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u112 Z2390 112),(R Z7115 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z622 15),Z4850,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1643 88),Z5805,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2678,(R (R (R Z7236 u18 18) u82 82) u118 118),Z2678,Z2678⟩,Z3613⟩,⟨⟨(R Z965 u84 84),(R Z5176 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1935 40),(R (R Z6203 u18 18) u82 82),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2978,(R Z7641 u118 118),Z2978,Z2978⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4376,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1310 u18 18),(R (R Z5550 u36 36) u100 100),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2229,(R (R Z6914 u18 18) u82 82),Z2229,Z2229⟩,Z3198⟩,⟨⟨(R u40 Z357 40),Z4612,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1499,(R Z5725 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2524 49),(R Z7160 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨Z683,Z4891,Z683,Z683⟩,⟨(R Z1733 u36 36),(R Z5841 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2745 113),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3647⟩,⟨⟨(R Z1046 u22 22),(R Z5236 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6547,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z3014 u106 106),Z7691,(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z3873⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4444 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1363,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1363,Z1363⟩,⟨Z2318,Z7012,Z2318,Z2318⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z452 65),(R Z4670 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1529,(R (R Z5759 u36 36) u100 100),Z1529,Z1529⟩,⟨Z2541,(R (R Z7182 u18 18) u82 82),Z2541,Z2541⟩,Z3451⟩,⟨⟨(R Z721 u80 80),(R Z5108 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1808,(R (R Z5962 u18 18) u82 82),Z1808,Z1808⟩,⟨(R u127 Z2840 127),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3706⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z5269 u36 36) u84 84) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2034 40),(R Z6703 u118 118),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3062 127),Z7742,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4168,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,(R (R Z5444 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2139,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2139,Z2139⟩,⟨Z3111,Z7770,Z3111,Z3111⟩⟩,⟨⟨(R Z271 u22 22),Z4518,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1403,(R (R Z5664 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2365,(R (R (R Z7049 u18 18) u74 74) u82 82),Z2365,Z2365⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5786 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z7222 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3563⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R (R Z6174 u18 18) u82 82),Z1923,Z1923⟩,⟨(R u113 Z2943 113),Z7423,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4234 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1287,Z5531,Z1287,Z1287⟩,⟨Z2155,(R (R (R Z6884 u18 18) u74 74) u82 82),Z2155,Z2155⟩,⟨(R u127 Z3152 127),(R Z7846 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4572 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1471,(R (R Z5709 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7125 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z647 79),(R (R Z4860 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1659,Z5816,Z1659,Z1659⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7240 u18 18) u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,Z3618⟩,⟨⟨Z978,Z5190,Z978,Z978⟩,⟨(R u40 Z1939 40),(R (R Z6215 u18 18) u82 82),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2989,Z7647,Z2989,Z2989⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4394 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1321,(R Z5566 u106 106),Z1321,Z1321⟩,⟨(R Z2240 u111 111),Z6972,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3210⟩,⟨⟨(R u88 Z385 88),Z4628,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1504,(R Z5735 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R Z7166 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3372⟩,⟨⟨Z693,(R Z5060 u84 84),Z693,Z693⟩,⟨Z1757,Z5855,Z1757,Z1757⟩,⟨(R Z2775 u22 22),(R (R Z7260 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3665⟩,⟨⟨(R u86 Z1053 86),(R Z5245 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1977,(R Z6563 u118 118),Z1977,Z1977⟩,⟨Z3018,(R Z7695 u118 118),Z3018,Z3018⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4462,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1370,(R (R Z5616 u36 36) u100 100),Z1370,Z1370⟩,⟨Z2328,Z7028,Z2328,Z2328⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z481 u12 12),Z4686,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1533,(R (R Z5763 u36 36) u100 100),Z1533,Z1533⟩,⟨(R u49 Z2546 49),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3458⟩,⟨⟨(R u15 Z731 15),(R (R Z5117 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),(R (R Z6034 u18 18) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2849 127),(R (R (R Z7285 u18 18) u82 82) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3716⟩,⟨⟨(R u88 Z1158 88),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R Z6738 u74 74),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨Z3085,Z7747,Z3085,Z3085⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4186,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1260,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1260,Z1260⟩,⟨Z2143,Z6819,Z2143,Z2143⟩,⟨Z3117,Z7807,Z3117,Z3117⟩⟩,⟨⟨(R u86 Z276 86),Z4544,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1412,(R (R Z5670 u36 36) u100 100),Z1412,Z1412⟩,⟨(R Z2369 u48 48),(R Z7058 u74 74),(R Z2369 u48 48),(R Z2369 u48 48)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u76 Z611 76),(R Z4819 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5794,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R (R Z7227 u18 18) u82 82),Z2645,Z2645⟩,Z3577⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5155 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1927 40),(R (R Z6186 u18 18) u82 82),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2953 113),Z7575,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4330 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1292,Z5541,Z1292,Z1292⟩,⟨Z2191,(R (R Z6902 u18 18) u82 82),Z2191,Z2191⟩,⟨(R u127 Z3163 127),(R Z7851 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4584 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1490,(R (R Z5714 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R Z7132 u74 74),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,Z3321⟩,⟨⟨(R u79 Z658 79),(R (R Z4865 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5822 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R (R Z7245 u18 18) u82 82),Z2700,Z2700⟩,Z3633⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R (R Z5215 u84 84) u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1943,(R (R Z6223 u18 18) u82 82),Z1943,Z1943⟩,⟨Z2995,(R Z7665 u118 118),Z2995,Z2995⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4404,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5588 u36 36) u100 100),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R (R Z2263 u36 36) u48 48),Z6981,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,Z3219⟩,⟨⟨(R u1 Z408 1),Z4648,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1512,Z5740,Z1512,Z1512⟩,⟨(R u113 Z2532 113),(R (R Z7172 u74 74) u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3378⟩,⟨⟨Z697,(R (R Z5066 u84 84) u106 106),Z697,Z697⟩,⟨(R (R Z1762 u100 100) u106 106),Z5862,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2779 u22 22),(R (R Z7264 u18 18) u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3689⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z5256 u84 84),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2015,Z6663,Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z7718,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4476 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1382,Z5626,Z1382,Z1382⟩,⟨(R Z2342 u111 111),(R Z7034 u118 118),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z485 u12 12),Z4706,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1538,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1538,Z1538⟩,⟨(R u113 Z2570 113),(R (R Z7191 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3506⟩,⟨⟨(R u15 Z737 15),Z5130,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1873,Z6087,Z1873,Z1873⟩,⟨Z2859,(R (R Z7289 u18 18) u82 82),Z2859,Z2859⟩,Z3725⟩,⟨⟨(R u88 Z1165 88),(R Z5291 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2084,(R (R Z6748 u18 18) u82 82),Z2084,Z2084⟩,⟨Z3092,(R Z7757 u118 118),Z3092,Z3092⟩,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4150 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5298 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2109,(R (R Z6754 u18 18) u82 82),Z2109,Z2109⟩,⟨Z3097,Z7762,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z238 65),Z4494,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1393,(R (R Z5653 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2348,(R (R (R Z7041 u18 18) u74 74) u82 82),Z2348,Z2348⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4732,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u86 Z1544 86),(R (R Z5774 u36 36) u100 100),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2598 49),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3525⟩,⟨⟨(R u79 Z749 79),(R (R Z5138 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1899,(R Z6139 u74 74),Z1899,Z1899⟩,⟨(R u88 Z2903 88),Z7340,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4210 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1268,Z5509,Z1268,Z1268⟩,⟨Z2148,Z6845,Z2148,Z2148⟩,⟨Z3122,(R Z7835 u118 118),Z3122,Z3122⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4556 u36 36) u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u76 Z1432 76),(R Z5691 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2382,(R Z7108 u74 74),Z2382,Z2382⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R Z4842 u106 106),(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨Z1629,(R Z5801 u106 106),Z1629,Z1629⟩,⟨(R Z2670 u36 36),(R (R Z7233 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3595⟩,⟨⟨Z922,Z5166,Z922,Z922⟩,⟨Z1932,(R (R Z6195 u18 18) u82 82),Z1932,Z1932⟩,⟨Z2966,Z7635,Z2966,Z2966⟩,Z3813⟩⟩,⟨⟨⟨Z88,Z4370,Z88,Z88⟩,⟨Z1301,(R (R Z5546 u36 36) u100 100),Z1301,Z1301⟩,⟨Z2219,(R (R Z6909 u18 18) u82 82),Z2219,Z2219⟩,Z3177⟩,⟨⟨(R u79 Z346 79),(R Z4596 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1495,Z5722,Z1495,Z1495⟩,⟨(R u49 Z2515 49),(R Z7151 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3327⟩,⟨⟨Z676,(R Z4883 u106 106),Z676,Z676⟩,⟨Z1712,Z5836,Z1712,Z1712⟩,⟨(R u113 Z2739 113),(R (R Z7252 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3642⟩,⟨⟨Z1037,(R Z5226 u84 84),Z1037,Z1037⟩,⟨Z1968,Z6454,Z1968,Z1968⟩,⟨Z3009,Z7686,Z3009,Z3009⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4436,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1355,Z5606,Z1355,Z1355⟩,⟨(R u112 (R u76 Z2287 76) 112),Z7000,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u65 Z447 65),(R Z4664 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1525 u22 22),(R (R Z5755 u36 36) u100 100),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2537 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3415⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5103,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1788 u36 36),Z5915,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2826 63),(R (R Z7278 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3701⟩,⟨⟨Z1129,(R Z5266 u84 84),Z1129,Z1129⟩,⟨(R (R Z2028 u104 104) u111 111),Z6679,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3056 127),Z7729,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4160,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5431,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2134 u106 106),(R (R Z6759 u18 18) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3106,(R Z7766 u118 118),Z3106,Z3106⟩⟩,⟨⟨Z258,Z4512,Z258,Z258⟩,⟨Z1398,Z5661,Z1398,Z1398⟩,⟨Z2356,(R (R (R Z7045 u18 18) u74 74) u82 82),Z2356,Z2356⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z550 79),(R Z4761 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1553,(R (R Z5780 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2623 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3553⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z5147,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1919,(R (R Z6163 u74 74) u118 118),Z1919,Z1919⟩,⟨(R u49 Z2921 49),Z7387,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4228 u84 84) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1283,Z5521,Z1283,Z1283⟩,⟨Z2152,Z6873,Z2152,Z2152⟩,⟨(R u63 Z3128 63),Z7839,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z293 86),(R (R (R Z4562 u36 36) u100 100) u106 106),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1447,Z5706,Z1447,Z1447⟩,⟨(R Z2399 u106 106),(R Z7117 u74 74),(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u15 Z634 15),(R Z4852 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1647 88),Z5806,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2684,(R (R Z7237 u18 18) u82 82),Z2684,Z2684⟩,Z3614⟩,⟨⟨(R Z966 u84 84),(R Z5177 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1936 40),(R (R Z6210 u18 18) u82 82),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2981,Z7642,Z2981,Z2981⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4378,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1311,(R Z5552 u106 106),Z1311,Z1311⟩,⟨(R Z2236 u111 111),(R (R (R Z6915 u18 18) u82 82) u118 118),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3200⟩,⟨⟨(R u40 Z366 40),Z4618,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1500,Z5726,Z1500,Z1500⟩,⟨(R u113 Z2525 113),(R (R Z7161 u74 74) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3353⟩,⟨⟨Z688,Z4892,Z688,Z688⟩,⟨(R Z1735 u36 36),(R Z5842 u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2750 u118 118),(R (R Z7256 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3651⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6551,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z3015 u106 106),Z7692,(R Z3015 u106 106),(R Z3015 u106 106)⟩,Z3874⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4448,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1364,(R (R Z5611 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2319,Z7013,Z2319,Z2319⟩,(R u63 Z3235 63)⟩,⟨⟨(R Z455 u74 74),(R Z4672 u106 106),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1530,(R (R Z5760 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u49 Z2542 49),(R (R Z7183 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3452⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5114,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1810,(R (R Z5963 u18 18) u82 82),Z1810,Z1810⟩,⟨(R u127 Z2841 127),(R (R Z7282 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3707⟩,⟨⟨(R Z1154 u24 24),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2040 40),(R (R Z6714 u18 18) u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3063 127),Z7744,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4010 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4170,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1236,Z5452,Z1236,Z1236⟩,⟨Z2140,(R (R Z6763 u18 18) u82 82),Z2140,Z2140⟩,⟨Z3112,Z7786,Z3112,Z3112⟩⟩,⟨⟨(R Z272 u22 22),Z4524,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1405,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1405,Z1405⟩,⟨Z2366,(R (R (R Z7050 u18 18) u74 74) u82 82),Z2366,Z2366⟩,(R u63 Z3266 63)⟩,⟨⟨(R u76 Z599 76),(R Z4775 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5787 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z7224 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3566⟩,⟨⟨Z811,(R (R Z5151 u36 36) u100 100),Z811,Z811⟩,⟨Z1924,(R (R Z6175 u18 18) u82 82),Z1924,Z1924⟩,⟨(R u113 Z2946 113),Z7433,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4242 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1288,(R (R Z5532 u36 36) u100 100),Z1288,Z1288⟩,⟨Z2156,(R Z6895 u74 74),Z2156,Z2156⟩,⟨(R u127 Z3153 127),Z7847,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4578 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1478,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1478,Z1478⟩,⟨(R u112 Z2492 112),(R Z7127 u74 74),(R u112 Z2492 112),(R u112 Z2492 112)⟩,Z3318⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5817 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7242 u18 18) u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,Z3619⟩,⟨⟨Z979,Z5191,Z979,Z979⟩,⟨(R u40 Z1940 40),(R (R Z6218 u18 18) u82 82),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2990,Z7649,Z2990,Z2990⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4396 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,(R Z5569 u106 106),Z1327,Z1327⟩,⟨(R Z2241 u111 111),Z6974,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3213⟩,⟨⟨(R u88 Z391 88),Z4632,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1506,(R Z5736 u106 106),Z1506,Z1506⟩,⟨(R u113 Z2529 113),(R Z7167 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3373⟩,⟨⟨Z694,(R Z5061 u84 84),Z694,Z694⟩,⟨(R (R Z1759 u100 100) u106 106),Z5856,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2776 u22 22),(R (R Z7261 u18 18) u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3666⟩,⟨⟨(R u86 Z1057 86),(R Z5247 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z1978 40),(R Z6623 u118 118),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3023 63),Z7696,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4466,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1371,(R Z5618 u106 106),Z1371,Z1371⟩,⟨Z2329,(R Z7029 u118 118),Z2329,Z2329⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z482 u12 12),Z4690,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u86 Z1534 86),(R (R Z5765 u36 36) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2547 49),(R (R Z7187 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3460⟩,⟨⟨(R u15 Z732 15),Z5125,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),(R (R Z6035 u18 18) u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2850 127),(R (R Z7286 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3718⟩,⟨⟨(R u88 Z1159 88),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z6742 u74 74),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3086,Z7754,Z3086,Z3086⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4188,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1262,(R (R Z5470 u36 36) u100 100),Z1262,Z1262⟩,⟨Z2144,Z6826,Z2144,Z2144⟩,⟨Z3118,(R Z7810 u118 118),Z3118,Z3118⟩⟩,⟨⟨(R u86 Z281 86),Z4546,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1421,(R (R Z5671 u36 36) u100 100),Z1421,Z1421⟩,⟨(R Z2372 u48 48),(R Z7062 u74 74),(R Z2372 u48 48),(R Z2372 u48 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R Z4828 u36 36) u100 100),(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5795,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R (R Z7228 u18 18) u82 82),Z2647,Z2647⟩,Z3579⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5156 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1928 40),(R (R Z6187 u18 18) u82 82),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2955 113),Z7585,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4336,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1294,(R (R Z5542 u36 36) u100 100),Z1294,Z1294⟩,⟨Z2210,(R (R Z6904 u18 18) u82 82),Z2210,Z2210⟩,⟨(R u127 Z3164 127),(R Z7852 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4586 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1491,(R (R Z5715 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R Z7133 u74 74),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,Z3322⟩,⟨⟨(R u79 Z659 79),(R (R Z4866 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5823,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3635⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z5222 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1944,(R (R (R Z6226 u18 18) u82 82) u118 118),Z1944,Z1944⟩,⟨Z2998,Z7673,Z2998,Z2998⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4418,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1339 u74 74) u82 82),Z5596,(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),Z6993,(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,Z3222⟩,⟨⟨(R u1 Z414 1),(R Z4649 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1513,Z5751,Z1513,Z1513⟩,⟨(R u113 Z2533 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3380⟩,⟨⟨Z705,(R Z5071 u84 84),Z705,Z705⟩,⟨(R Z1763 u106 106),Z5866,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2806,(R (R Z7267 u18 18) u82 82),Z2806,Z2806⟩,Z3690⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z5257 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2016,(R Z6667 u118 118),Z2016,Z2016⟩,⟨(R u127 Z3045 127),Z7722,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4478,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1388,Z5631,Z1388,Z1388⟩,⟨(R Z2343 u111 111),(R Z7036 u118 118),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨Z512,Z4708,Z512,Z512⟩,⟨Z1539,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1539,Z1539⟩,⟨(R u113 Z2575 113),(R (R Z7193 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3510⟩,⟨⟨(R u15 Z739 15),(R Z5131 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1892,(R Z6095 u118 118),Z1892,Z1892⟩,⟨(R u40 Z2862 40),(R (R (R Z7290 u18 18) u82 82) u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3726⟩,⟨⟨Z1167,(R (R Z5292 u84 84) u106 106),Z1167,Z1167⟩,⟨Z2090,(R (R Z6749 u18 18) u82 82),Z2090,Z2090⟩,⟨Z3093,Z7758,Z3093,Z3093⟩,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4152 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1217 88),(R Z5312 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2130 u106 106),(R (R Z6755 u18 18) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3100,Z7763,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z239 65),Z4496,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1394,Z5654,Z1394,Z1394⟩,⟨Z2353,(R (R (R Z7042 u18 18) u74 74) u82 82),Z2353,Z2353⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4756,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1545,(R (R Z5776 u36 36) u100 100),Z1545,Z1545⟩,⟨(R u49 Z2610 49),(R (R Z7201 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3536⟩,⟨⟨(R u79 Z751 79),(R Z5141 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R Z6147 u74 74),Z1911,Z1911⟩,⟨(R (R Z2906 u104 104) u118 118),Z7356,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1273,Z5510,Z1273,Z1273⟩,⟨Z2149,Z6847,Z2149,Z2149⟩,⟨Z3123,Z7836,Z3123,Z3123⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4558 u36 36) u100 100),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u76 Z1436 76),(R Z5692 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u112 Z2388 112),(R Z7112 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,(R u127 Z3295 127)⟩,⟨⟨Z618,Z4848,Z618,Z618⟩,⟨(R Z1630 u24 24),Z5802,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u36 36),(R (R Z7234 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3601⟩,⟨⟨Z941,Z5170,Z941,Z941⟩,⟨Z1933,(R (R Z6198 u18 18) u82 82),Z1933,Z1933⟩,⟨Z2976,Z7638,Z2976,Z2976⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4372,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1304,(R (R Z5548 u36 36) u100 100),Z1304,Z1304⟩,⟨Z2223,(R (R Z6911 u18 18) u82 82),Z2223,Z2223⟩,Z3194⟩,⟨⟨Z349,Z4600,Z349,Z349⟩,⟨Z1496,Z5723,Z1496,Z1496⟩,⟨(R u49 Z2517 49),(R Z7158 u74 74),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3328⟩,⟨⟨Z677,(R Z4887 u106 106),Z677,Z677⟩,⟨Z1729,Z5837,Z1729,Z1729⟩,⟨(R u113 Z2743 113),(R (R Z7253 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3644⟩,⟨⟨Z1038,(R (R Z5228 u84 84) u106 106),Z1038,Z1038⟩,⟨(R (R Z1971 u104 104) u118 118),Z6482,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z3012 u106 106),(R Z7687 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3866⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4440,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1356,(R (R Z5608 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2295,Z7010,Z2295,Z2295⟩,(R Z3229 u118 118)⟩,⟨⟨(R u65 Z449 65),(R Z4666 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1527,(R (R Z5756 u36 36) u100 100),Z1527,Z1527⟩,⟨(R u113 Z2538 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3418⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5104,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1789 u36 36),Z5931,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2834 127),(R (R Z7279 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3703⟩,⟨⟨Z1141,(R Z5267 u84 84),Z1141,Z1141⟩,⟨(R Z2029 u111 111),(R Z6683 u118 118),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3057 127),Z7731,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4162 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1228 88),(R (R Z5433 u36 36) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2135,(R (R Z6760 u18 18) u82 82),Z2135,Z2135⟩,⟨Z3109,Z7767,Z3109,Z3109⟩⟩,⟨⟨Z262,(R (R Z4514 u36 36) u100 100),Z262,Z262⟩,⟨Z1399,Z5662,Z1399,Z1399⟩,⟨Z2357,(R (R (R Z7047 u18 18) u74 74) u82 82),Z2357,Z2357⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R u79 Z551 79),Z4765,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5781 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z7218 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3560⟩,⟨⟨(R u15 Z760 15),(R (R Z5148 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1920,(R (R Z6170 u18 18) u82 82),Z1920,Z1920⟩,⟨(R u49 Z2932 49),Z7391,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3765⟩⟩,⟨⟨⟨Z35,(R Z4230 u84 84),Z35,Z35⟩,⟨Z1285,(R (R Z5522 u36 36) u100 100),Z1285,Z1285⟩,⟨Z2153,Z6878,Z2153,Z2153⟩,⟨(R u63 Z3140 63),Z7841,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z295,(R (R (R Z4564 u36 36) u100 100) u106 106),Z295,Z295⟩,⟨Z1452,Z5707,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7118 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z645 79),Z4858,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1650 88),Z5814,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2694 u100 100),(R (R Z7238 u18 18) u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3615⟩,⟨⟨(R Z967 u84 84),Z5178,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1937 40),(R (R Z6211 u18 18) u82 82),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2984,Z7644,Z2984,Z2984⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4382 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1315,Z5558,Z1315,Z1315⟩,⟨(R Z2237 u111 111),(R (R Z6916 u18 18) u82 82),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3201⟩,⟨⟨(R Z374 u24 24),Z4620,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1501,Z5730,Z1501,Z1501⟩,⟨(R u113 Z2526 113),(R Z7162 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3357⟩,⟨⟨Z689,Z4893,Z689,Z689⟩,⟨(R Z1736 u36 36),(R Z5850 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2756,(R (R Z7257 u18 18) u82 82),Z2756,Z2756⟩,Z3661⟩,⟨⟨(R u86 Z1051 86),(R Z5238 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1975 u118 118),Z6555,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3016 u106 106),Z7693,(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4450,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1366,(R (R Z5614 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2326,(R Z7014 u118 118),Z2326,Z2326⟩,(R u63 Z3237 63)⟩,⟨⟨Z478,Z4676,Z478,Z478⟩,⟨(R u86 Z1531 86),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u49 Z2543 49),(R (R Z7184 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3454⟩,⟨⟨(R u15 Z726 15),Z5115,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),Z6007,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2846 127),(R (R Z7283 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3710⟩,⟨⟨Z1155,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1155,Z1155⟩,⟨(R u40 Z2046 40),Z6719,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3068,Z7745,Z3068,Z3068⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4180,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1247,(R Z5457 u106 106),Z1247,Z1247⟩,⟨Z2141,Z6767,Z2141,Z2141⟩,⟨Z3113,Z7793,Z3113,Z3113⟩⟩,⟨⟨(R Z273 u22 22),(R Z4526 u106 106),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1407,(R (R Z5666 u36 36) u100 100),Z1407,Z1407⟩,⟨Z2367,(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),Z2367,Z2367⟩,(R u63 Z3268 63)⟩,⟨⟨(R u76 Z600 76),(R (R Z4777 u84 84) u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5788 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5152 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1925 40),(R (R Z6182 u18 18) u82 82),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2947 113),Z7480,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4250 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1289,Z5533,Z1289,Z1289⟩,⟨Z2159,(R Z6900 u74 74),Z2159,Z2159⟩,⟨(R u127 Z3154 127),(R Z7848 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4580 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1479,(R (R Z5711 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z7129 u74 74),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,Z3319⟩,⟨⟨(R u79 Z656 79),(R (R Z4862 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5820 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z7243 u18 18) u82 82),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,Z3620⟩,⟨⟨Z980,Z5192,Z980,Z980⟩,⟨Z1941,(R (R Z6219 u18 18) u82 82),Z1941,Z1941⟩,⟨Z2991,(R Z7650 u118 118),Z2991,Z2991⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4398,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z5571 u106 106),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2242,Z6979,Z2242,Z2242⟩,Z3215⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4640,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1507,(R Z5737 u106 106),Z1507,Z1507⟩,⟨(R u113 Z2530 113),(R Z7169 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3375⟩,⟨⟨Z695,(R Z5062 u84 84),Z695,Z695⟩,⟨(R (R Z1760 u100 100) u106 106),Z5860,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2777 u22 22),(R (R Z7262 u18 18) u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3668⟩,⟨⟨(R u86 Z1058 86),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 Z1980 40),Z6655,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z3024 63),Z7708,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4470,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1375,Z5619,Z1375,Z1375⟩,⟨Z2330,Z7030,Z2330,Z2330⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z483 u12 12),Z4700,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u86 Z1535 86),(R (R Z5766 u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2549 49),(R (R Z7189 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3465⟩,⟨⟨(R u15 Z734 15),Z5127,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1817,Z6054,Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R (R Z7287 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3719⟩,⟨⟨(R u88 Z1161 88),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R Z6744 u74 74),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨Z3087,Z7755,Z3087,Z3087⟩,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4200 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1264,(R (R Z5471 u36 36) u100 100),Z1264,Z1264⟩,⟨Z2145,Z6828,Z2145,Z2145⟩,⟨Z3119,Z7814,Z3119,Z3119⟩⟩,⟨⟨(R u86 Z283 86),Z4550,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u76 Z1423 76),(R Z5673 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u112 Z2376 112),(R Z7063 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),(R Z4831 u106 106),(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨Z1606,(R Z5796 u106 106),Z1606,Z1606⟩,⟨Z2654,(R (R Z7229 u18 18) u82 82),Z2654,Z2654⟩,Z3589⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5159,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1929,(R (R Z6190 u18 18) u82 82),Z1929,Z1929⟩,⟨(R u113 Z2956 113),Z7629,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4340,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1295,(R (R Z5543 u36 36) u100 100),Z1295,Z1295⟩,⟨Z2212,(R (R Z6905 u18 18) u82 82),Z2212,Z2212⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z4588 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1492,(R (R Z5716 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R Z7134 u74 74),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,Z3324⟩,⟨⟨(R u79 Z660 79),(R (R Z4867 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5826,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z7247 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3637⟩,⟨⟨(R Z995 u24 24),(R Z5223 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1955,(R (R (R Z6227 u18 18) u82 82) u118 118),Z1955,Z1955⟩,⟨Z3002,Z7675,Z3002,Z3002⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4420,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R Z5598 u36 36) u100 100),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨(R u112 Z2274 112),Z6997,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u1 Z415 1),(R Z4652 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1516,Z5752,Z1516,Z1516⟩,⟨(R u113 Z2534 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3397⟩,⟨⟨Z706,(R Z5072 u84 84),Z706,Z706⟩,⟨Z1765,Z5872,Z1765,Z1765⟩,⟨(R u63 Z2814 63),(R (R Z7269 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3691⟩,⟨⟨(R u86 Z1110 86),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6669,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3049 127),Z7723,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4484,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1389,(R Z5636 u106 106),Z1389,Z1389⟩,⟨(R Z2344 u111 111),(R (R (R Z7037 u18 18) u74 74) u82 82),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z524 15),Z4722,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1540 86),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z7196 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3517⟩,⟨⟨(R u15 Z741 15),Z5135,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1893,(R (R (R Z6102 u18 18) u74 74) u82 82),Z1893,Z1893⟩,⟨(R u40 Z2871 40),(R (R Z7291 u18 18) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3733⟩,⟨⟨Z1181,(R (R Z5295 u84 84) u106 106),Z1181,Z1181⟩,⟨Z2104,(R (R Z6751 u18 18) u82 82),Z2104,Z2104⟩,⟨Z3094,Z7759,Z3094,Z3094⟩,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4156,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5419,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2131 u106 106),(R (R Z6756 u18 18) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3101,(R Z7764 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z244,Z4506,Z244,Z244⟩,⟨Z1395,(R Z5656 u106 106),Z1395,Z1395⟩,⟨Z2354,(R (R (R Z7043 u18 18) u74 74) u82 82),Z2354,Z2354⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4757,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1546 86),(R (R Z5777 u36 36) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3539⟩,⟨⟨(R u79 Z752 79),Z5145,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,(R Z6151 u74 74),Z1912,Z1912⟩,⟨Z2912,Z7357,Z2912,Z2912⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4218 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1274,(R (R Z5511 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2150,(R Z6861 u118 118),Z2150,Z2150⟩,⟨Z3124,Z7837,Z3124,Z3124⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4560 u36 36) u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u76 Z1439 76),Z5693,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u112 Z2389 112),(R Z7113 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z4849 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1631 u24 24),Z5804,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2673 u36 36),(R (R Z7235 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3604⟩,⟨⟨(R Z964 u84 84),Z5171,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,(R (R Z6202 u18 18) u82 82),Z1934,Z1934⟩,⟨Z2977,Z7640,Z2977,Z2977⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4374,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R (R Z5549 u36 36) u100 100),Z1307,Z1307⟩,⟨Z2224,(R (R Z6912 u18 18) u82 82),Z2224,Z2224⟩,Z3195⟩,⟨⟨Z353,Z4604,Z353,Z353⟩,⟨Z1497,Z5724,Z1497,Z1497⟩,⟨(R u49 Z2518 49),(R Z7159 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3351⟩,⟨⟨Z679,(R Z4888 u106 106),Z679,Z679⟩,⟨Z1730,(R Z5838 u106 106),Z1730,Z1730⟩,⟨(R u113 Z2744 113),(R (R Z7254 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3645⟩,⟨⟨(R Z1045 u22 22),(R Z5235 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z1972 u104 104),Z6539,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3013,Z7689,Z3013,Z3013⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4442 u106 106),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1362,(R (R Z5609 u36 36) u100 100),Z1362,Z1362⟩,⟨Z2317,Z7011,Z2317,Z2317⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z450 65),(R Z4668 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1528 86),(R (R Z5758 u36 36) u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2540 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3420⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z5105 u36 36) u100 100),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1791,Z5943,Z1791,Z1791⟩,⟨(R u127 Z2837 127),(R (R Z7280 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3704⟩,⟨⟨(R Z1150 u24 24),(R (R (R Z5268 u36 36) u84 84) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2033 40),(R Z6695 u118 118),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3061 127),Z7740,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4164 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5443,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2138,(R (R Z6761 u18 18) u82 82),Z2138,Z2138⟩,⟨Z3110,(R Z7768 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4516 u36 36) u100 100),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1401,(R (R Z5663 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2358,(R (R (R Z7048 u18 18) u74 74) u82 82),Z2358,Z2358⟩,Z3264⟩,⟨⟨(R u79 Z555 79),Z4767,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5782 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z7221 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3561⟩,⟨⟨(R u15 Z761 15),(R (R Z5149 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1922,(R (R Z6171 u18 18) u82 82),Z1922,Z1922⟩,⟨(R u113 Z2940 113),Z7394,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4232 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1286,Z5523,Z1286,Z1286⟩,⟨Z2154,Z6880,Z2154,Z2154⟩,⟨(R u127 Z3151 127),(R Z7842 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4568 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1470,(R (R Z5708 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7123 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z4859 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1655 u80 80),Z5815,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2695 u84 84),(R (R Z7239 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3616⟩,⟨⟨Z969,Z5180,Z969,Z969⟩,⟨(R u40 Z1938 40),(R (R Z6214 u18 18) u82 82),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2988,Z7646,Z2988,Z2988⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4390,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1318,Z5565,Z1318,Z1318⟩,⟨(R Z2238 u111 111),Z6920,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3209⟩,⟨⟨(R u88 Z382 88),(R Z4624 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1503,Z5731,Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R Z7164 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3359⟩,⟨⟨Z692,Z4901,Z692,Z692⟩,⟨Z1737,Z5854,Z1737,Z1737⟩,⟨Z2767,(R (R Z7259 u18 18) u82 82),Z2767,Z2767⟩,Z3663⟩,⟨⟨(R u86 Z1052 86),(R (R Z5240 u84 84) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6559,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z3017 u106 106),Z7694,(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4452,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,(R (R Z5615 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2327,Z7026,Z2327,Z2327⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z480 u12 12),Z4684,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1532,(R (R Z5762 u36 36) u100 100),Z1532,Z1532⟩,⟨(R u49 Z2544 49),(R (R Z7185 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3456⟩,⟨⟨(R u15 Z730 15),Z5116,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),(R Z6031 u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2847 127),(R (R Z7284 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3715⟩,⟨⟨(R u88 Z1156 88),(R (R (R Z5272 u36 36) u84 84) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R (R Z6731 u18 18) u74 74) u82 82),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨Z3071,(R Z7746 u118 118),Z3071,Z3071⟩,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4182,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1259,(R (R Z5464 u36 36) u100 100),Z1259,Z1259⟩,⟨Z2142,Z6783,Z2142,Z2142⟩,⟨Z3115,Z7804,Z3115,Z3115⟩⟩,⟨⟨Z275,Z4534,Z275,Z275⟩,⟨Z1409,(R (R Z5669 u36 36) u100 100),Z1409,Z1409⟩,⟨Z2368,(R (R (R Z7052 u18 18) u74 74) u82 82),Z2368,Z2368⟩,(R u63 Z3269 63)⟩,⟨⟨(R u76 Z601 76),(R (R Z4816 u36 36) u100 100),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5789 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z7226 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5154 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1926 40),(R (R Z6183 u18 18) u82 82),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2952 113),Z7485,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4316,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1291,(R Z5535 u106 106),Z1291,Z1291⟩,⟨Z2189,(R (R Z6901 u18 18) u82 82),Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z7850,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4582 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1480,(R (R Z5712 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R Z7131 u74 74),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,Z3320⟩,⟨⟨(R u79 Z657 79),(R (R Z4863 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5821 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z7244 u18 18) u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,Z3632⟩,⟨⟨Z990,(R (R (R Z5212 u36 36) u84 84) u100 100),Z990,Z990⟩,⟨Z1942,(R (R Z6222 u18 18) u82 82),Z1942,Z1942⟩,⟨Z2992,Z7651,Z2992,Z2992⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4400,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1336 u82 82),Z5587,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2245,(R Z6980 u118 118),Z2245,Z2245⟩,Z3216⟩,⟨⟨Z406,Z4642,Z406,Z406⟩,⟨Z1510,Z5738,Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z7171 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3376⟩,⟨⟨Z696,(R (R (R Z5063 u36 36) u84 84) u100 100),Z696,Z696⟩,⟨(R Z1761 u100 100),Z5861,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2778 u22 22),(R (R (R Z7263 u18 18) u82 82) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3670⟩,⟨⟨Z1075,(R (R Z5251 u84 84) u106 106),Z1075,Z1075⟩,⟨(R u40 Z1983 40),Z6659,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z3025 63),(R Z7710 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4474 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1376,Z5623,Z1376,Z1376⟩,⟨Z2339,(R Z7032 u118 118),Z2339,Z2339⟩,(R u63 Z3247 63)⟩,⟨⟨Z484,Z4702,Z484,Z484⟩,⟨(R u86 Z1537 86),(R (R Z5767 u36 36) u100 100),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨(R u113 Z2569 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3498⟩,⟨⟨(R u15 Z735 15),(R (R Z5128 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,Z6063,Z1871,Z1871⟩,⟨Z2855,(R (R (R Z7288 u18 18) u82 82) u118 118),Z2855,Z2855⟩,Z3722⟩,⟨⟨(R u88 Z1162 88),(R Z5283 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,(R Z6747 u74 74),Z2083,Z2083⟩,⟨Z3091,Z7756,Z3091,Z3091⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4204 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1265,(R (R Z5472 u36 36) u100 100),Z1265,Z1265⟩,⟨Z2146,Z6842,Z2146,Z2146⟩,⟨Z3120,(R Z7817 u118 118),Z3120,Z3120⟩⟩,⟨⟨Z284,(R (R Z4553 u36 36) u100 100),Z284,Z284⟩,⟨(R u76 Z1426 76),Z5679,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u112 Z2377 112),(R Z7067 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),Z4838,(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨(R Z1627 u24 24),(R Z5797 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2656,(R (R Z7230 u18 18) u82 82),Z2656,Z2656⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5162,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1930,(R (R Z6191 u18 18) u82 82),Z1930,Z1930⟩,⟨(R u113 Z2958 113),Z7633,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4344 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1298,(R (R (R Z5544 u36 36) u100 100) u106 106),Z1298,Z1298⟩,⟨Z2217,(R (R Z6906 u18 18) u82 82),Z2217,Z2217⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z343 79),Z4592,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1493,(R Z5718 u106 106),Z1493,Z1493⟩,⟨(R u49 Z2510 49),(R Z7136 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3325⟩,⟨⟨Z669,Z4875,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5827,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7249 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3639⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z5224 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1957,(R (R Z6230 u18 18) u82 82),Z1957,Z1957⟩,⟨Z3004,Z7677,Z3004,Z3004⟩,Z3861⟩⟩,⟨⟨⟨Z139,Z4426,Z139,Z139⟩,⟨Z1341,Z5599,Z1341,Z1341⟩,⟨(R u112 (R u76 Z2275 76) 112),Z6998,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u1 Z426 1),(R Z4656 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1519,(R (R Z5753 u36 36) u100 100),Z1519,Z1519⟩,⟨(R u113 Z2535 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3412⟩,⟨⟨Z707,Z5090,Z707,Z707⟩,⟨Z1785,Z5875,Z1785,Z1785⟩,⟨(R u63 Z2815 63),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3692⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z5259 u84 84),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6670,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3050 127),Z7724,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z3947 u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4486 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1390,Z5638,Z1390,Z1390⟩,⟨(R Z2345 u111 111),(R (R (R Z7038 u18 18) u74 74) u82 82),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z529 15),Z4726,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u86 Z1541 86),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2594,(R (R Z7197 u18 18) u82 82),Z2594,Z2594⟩,Z3522⟩,⟨⟨(R u79 Z747 79),Z5136,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,(R (R (R Z6103 u18 18) u74 74) u82 82),Z1894,Z1894⟩,⟨(R Z2881 u24 24),(R (R (R Z7292 u18 18) u82 82) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3735⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5296 u84 84) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2107,(R (R Z6752 u18 18) u82 82),Z2107,Z2107⟩,⟨Z3095,Z7760,Z3095,Z3095⟩,Z4142⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23235 ok23235)
