import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 7231952416195958210572) (lf 57349)) (node (lf 86441664369572614215221262) (lf 9664200720) (lf 1044936275599753272) (lf 86441664369572614215221262)) (node (lf 1564735) (lf 9297969756748374245422) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 105015306715186) (lf 1925349) (lf 1925349))) (node (node (lf 2885902347) (lf 3293533) (lf 801722102901522452) (lf 2885902347)) (node (lf 88859811120685952352403462) (lf 6715425574329711493144) (lf 108858899628102) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 8265105228598277226574) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7181262891) (lf 111057050402890) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570207763) (lf 963859940656201752) (lf 7453367401470543560740) (lf 5570207763)) (node (lf 8929061901273753084066) (lf 8265060165114212745244) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436448785) (lf 1004384090159480844) (lf 5436448785) (lf 5436448785)) (node (lf 16577781975) (lf 945832893064773640) (lf 16577781975) (lf 16577781975))) (node (node (lf 828750302635278484) (lf 107214866939962) (lf 828755795293700138) (lf 828750302635278484)) (node (lf 66524816023607) (lf 123156980039726) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 1004413778584485924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 909830483788398600) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335431) (lf 3424565) (lf 8117450174931155845132) (lf 1335431)) (node (lf 1318945) (lf 7896125277042280857616) (lf 945859281344397372) (lf 1318945)) (node (lf 614467) (lf 8265123228703135580212) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1044940129259290680) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887797105876965343236) (lf 3178861) (lf 882786898073387028) (lf 9887797105876965343236)) (node (lf 57728185999397) (lf 8043744270026546003992) (lf 115454627168336) (lf 57728185999397)) (node (lf 59928820162635) (lf 9298140915524447191126) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584211047) (lf 127558314950736) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182836931263069331474) (lf 1080971123422527516) (lf 90165859713060) (lf 10182836931263069331474)) (node (lf 31339638464533) (lf 11677319208) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1004423672578670604) (lf 14430134419) (lf 14430134419)) (node (lf 2056315) (lf 765702099425329160) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 1135019269370642508) (lf 7748461271151486107698) (lf 14698111123)) (node (lf 101717040857240) (lf 113261912113206) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709890977997) (lf 860280998456541222) (lf 123709890977997) (lf 123709890977997)) (node (lf 8657838145) (lf 107759924707336) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 1044912086343876620) (lf 2483200005)) (node (lf 15100813457) (lf 8265123208911926280208) (lf 891820485607211076) (lf 15100813457)) (node (lf 1035945575865442498) (lf 1135009369001230394) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927719) (lf 122608163848252) (lf 7449927719) (lf 7449927719))) (node (node (lf 918820095555379332) (lf 3342709) (lf 6936723459416915230756) (lf 918820095555379332)) (node (lf 8633913991695749628042) (lf 981870486713860124) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59928551661581) (lf 12818743391) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510992464) (lf 122610311200856) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 99516339626117) (lf 548928) (lf 8560054953404329705510) (lf 99516339626117)) (node (lf 101716973625493) (lf 1135006070465789992) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 860290892853379092) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366109) (lf 882796790993436680) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663780156267462668) (lf 1135026963804553306) (lf 8560181060790966075442) (lf 85837127663780156267462668)) (node (lf 103916399583387) (lf 14630469696) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 1044957720237375526) (lf 16980353181) (lf 16980353181)) (node (lf 3244301) (lf 127550328799240) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 7231862348601457147924) (lf 13355835527)) (node (lf 98967120789636) (lf 918817891967893528) (lf 107759388000324) (lf 98967120789636)) (node (lf 7047094341) (lf 8855365009061525962828) (lf 7047094341) (lf 7047094341)) (node (lf 8121098345) (lf 1044942878508122180) (lf 8121098345) (lf 8121098345))) (node (node (lf 13892706439) (lf 878301992559493136) (lf 801730898994544676) (lf 13892706439)) (node (lf 16107552912) (lf 138548935098396) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998051014) (lf 122608834625544) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867061) (lf 127558314983528) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282159239) (lf 1008913530592428078) (lf 8560172046994641551398) (lf 12282159239)) (node (lf 135802102669479) (lf 1008919572671741992) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 122605479493652) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 846774590507466760) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730837) (lf 6641530507245635469328) (lf 846777892800528440) (lf 121508719730837)) (node (lf 68723570860085) (lf 123159664394326) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095471648) (lf 122606955888682) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3375389) (lf 7453151215494289850380) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548869) (lf 3244331) (lf 8560117989505461846028) (lf 548869)) (node (lf 1564833) (lf 123154966773776) (lf 7305793462074738245692) (lf 1564833)) (node (lf 516143) (lf 819754092523339828) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 860290895269298232) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3408225) (lf 6936804515414115024916) (lf 11476770955)) (node (lf 819750800901554310) (lf 819738699360550936) (lf 1044943972986585158) (lf 819750800901554310)) (node (lf 129206509478091) (lf 8265123242996786741326) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250155) (lf 122609103208522) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 1008913529116033048) (lf 8560172045895129923620) (lf 10403094675)) (node (lf 1482805) (lf 8855364982673246896156) (lf 1482805) (lf 1482805)) (node (lf 7584096337) (lf 860285394758287372) (lf 7584096337) (lf 7584096337)) (node (lf 66528440393817) (lf 76973061799944) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 101165808427158) (lf 138549404860480) (lf 7453367404769078444074) (lf 101165808427158)) (node (lf 35737953542185) (lf 102266661453876) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555816989) (lf 945860936114782244) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 990895278289027080) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3277113) (lf 7453376395475658784780) (lf 1597579)) (node (lf 6509830173) (lf 918813496874467344) (lf 103361341423676) (lf 6509830173)) (node (lf 1663171) (lf 918834384642506806) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 882810542942093372) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321394720907) (lf 3342701) (lf 909808495837659156) (lf 86321394720907)) (node (lf 10920940896786378424328) (lf 8265123213309972791320) (lf 7248478288) (lf 10920940896786378424328)) (node (lf 42336231399437) (lf 9298239994716249522262) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 12818743376) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321931657363) (lf 327715) (lf 90167738761252) (lf 86321931657363)) (node (lf 64325524299813) (lf 524328) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832787653) (lf 105012756643852) (lf 14832787653) (lf 14832787653)) (node (lf 16980599027) (lf 882795691481792520) (lf 16980599027) (lf 16980599027))) (node (node (lf 8043618171440365453450) (lf 1080977171206242382) (lf 846774592386596914) (lf 8043618171440365453450)) (node (lf 12416614552) (lf 12214796342) (lf 12416614552) (lf 12416614552)) (node (lf 14832853149) (lf 860290894061338662) (lf 14832853149) (lf 14832853149)) (node (lf 141304157569248) (lf 990900775847247880) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 945832894810177548) (lf 11074117765)) (node (lf 352291) (lf 1008885489422041104) (lf 8560199085085080240196) (lf 352291)) (node (lf 8486466157489704943750) (lf 981897974504865856) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 909834889686761540) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154239499) (lf 3449251) (lf 747687704002871332) (lf 3154239499)) (node (lf 11142328850567594852366) (lf 1134992876326158364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793849485) (lf 122606552645640) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194345) (lf 12818677848) (lf 16175194345) (lf 16175194345))) (node (node (lf 6641530511650192507012) (lf 14362632278) (lf 7231952430489609371686) (lf 6641530511650192507012)) (node (lf 846776247694688404) (lf 102258876825640) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553853078) (lf 1004413777510744084) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658288700) (lf 1044926379994693640) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 123158389522528) (lf 97862441107506) (lf 121506572230805)) (node (lf 138001260109995) (lf 16912449600) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 122606687518758) (lf 794719) (lf 794719)) (node (lf 3408145) (lf 115455969345544) (lf 3408145) (lf 3408145)))) (node (node (node (lf 891803995751956615) (lf 3342675) (lf 747678907372978196) (lf 891803995751956615)) (node (lf 1026919682161262724) (lf 83570937102360) (lf 1044942872938086468) (lf 1026919682161262724)) (node (lf 7046995977) (lf 8855401037858544992332) (lf 7046995977) (lf 7046995977)) (node (lf 108807751488355205487820840) (lf 122608700719172) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 82209907356971112272592904) (lf 981874338628845584) (lf 6936804524210208047140) (lf 82209907356971112272592904)) (node (lf 32439284441139) (lf 9297969746852769595420) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 14965932040) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 14966227052) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 31337759301641) (lf 1008913530995081268) (lf 945847186716491814) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 1008926169741606952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357961242) (lf 1004393987374891044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 97862440861704) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939732) (lf 7895909104260166680592) (lf 882806687940509752) (lf 8117414157133615939732)) (node (lf 68723839311901) (lf 123159932829786) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564941984) (lf 860290894866645042) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522845) (lf 6125057699778824273932) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 846753701128798220) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 810727102059282448) (lf 8560172059089269456956) (lf 1564827)) (node (lf 11806208975238779568160) (lf 8264979113515059462196) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 1004413779926663224) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3514795) (lf 7231970434992514236436) (lf 11476885643)) (node (lf 8486322024707295297670) (lf 83570937298968) (lf 8560235117180634153034) (lf 8486322024707295297670)) (node (lf 8634058124478226456770) (lf 8855446074954330406990) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630988) (lf 115455096930384) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161207443) (lf 13087506460) (lf 891802892078989348) (lf 14161207443)) (node (lf 33538661834773) (lf 9298122869240100470812) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 1004410478438940684) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 846758097832804360) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6107144219) (lf 981896879892283468) (lf 882798993238163498) (lf 6107144219)) (node (lf 66524279119913) (lf 119858847760436) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057741) (lf 990896932388569124) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067569) (lf 891820483057057800) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3506491) (lf 909804095912099852) (lf 1089541)) (node (lf 4362346513) (lf 8855364976076177129488) (lf 103361878360124) (lf 4362346513)) (node (lf 15369609413) (lf 918834387595395126) (lf 15369609413) (lf 15369609413)) (node (lf 6778560549) (lf 122608163618876) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787525) (lf 3482023) (lf 81371108868116) (lf 112709673787525)) (node (lf 10994736874783047434250) (lf 1008889887468552216) (lf 120954064437328) (lf 10994736874783047434250)) (node (lf 51132727140421) (lf 9298239996915272777818) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175194287) (lf 122609640079442) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312403) (lf 11678277678) (lf 90167738826788) (lf 10537312403)) (node (lf 103916265447603) (lf 14630469672) (lf 103916265447603) (lf 103916265447603)) (node (lf 14765670596) (lf 860278798225293332) (lf 14765670596) (lf 14765670596)) (node (lf 16846315739) (lf 90165859352584) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537319477269) (lf 1008923977362178134) (lf 882803388868755506) (lf 33537319477269)) (node (lf 67624059232299) (lf 113262180548666) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101305037) (lf 909832139229970470) (lf 15101305037) (lf 15101305037)) (node (lf 3252619) (lf 111056043720712) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 8560280119092047478796) (lf 13221798021)) (node (lf 1400995) (lf 85772107743256) (lf 107758045757508) (lf 1400995)) (node (lf 4765294601) (lf 1135026961187029056) (lf 4765294601) (lf 4765294601)) (node (lf 16040911015) (lf 107758515519556) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3219847) (lf 747687705881919524) (lf 5301985295)) (node (lf 16040452267) (lf 10469507100) (lf 16040452267) (lf 16040452267)) (node (lf 112713499443340) (lf 105015708942344) (lf 112713499443340) (lf 112713499443340)) (node (lf 7852679251) (lf 7785406552) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838675991) (lf 15033983072) (lf 828753598149492774) (lf 5838675991)) (node (lf 65424767508531) (lf 131948912050216) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287348761) (lf 945860935041040404) (lf 53332287348761) (lf 53332287348761)) (node (lf 140754468946140) (lf 882798990016725000) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 88521223348365) (lf 138546787582019) (lf 945853786067976242) (lf 88521223348365)) (node (lf 9224227824150620029082) (lf 123158993305676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 1004411579963850794) (lf 1843423) (lf 1843423)) (node (lf 3227925) (lf 1044956066809085960) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2751602697) (lf 3359067) (lf 765693305882492948) (lf 2751602697)) (node (lf 30239321546759) (lf 10201071640) (lf 909835983628353606) (lf 30239321546759)) (node (lf 7047159817) (lf 8855419052257054507084) (lf 7047159817) (lf 7047159817)) (node (lf 15638249700) (lf 122608834707526) (lf 15638249700) (lf 15638249700))) (node (node (lf 10035389081661512712200) (lf 10939990040) (lf 8560118002699601379364) (lf 10035389081661512712200)) (node (lf 92487031301390908245950482) (lf 9297996768450533867548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510223439) (lf 14965997576) (lf 6510223439) (lf 6510223439)) (node (lf 8121147507) (lf 765688905285599240) (lf 8121147507) (lf 8121147507))) (node (node (lf 31338296188937) (lf 1008906383028650038) (lf 91266713518118) (lf 31338296188937)) (node (lf 9076653868811560468630) (lf 1135030259721961512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 1004400584444756004) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 846777889042399240) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 9664004112) (lf 891813886658396216) (lf 270363)) (node (lf 139100906021045) (lf 131956428636256) (lf 139100906021045) (lf 139100906021045)) (node (lf 942181) (lf 1004413779524010034) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 7453223273088327909388) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 7453367388276404027404) (lf 1335429)) (node (lf 1826967) (lf 918813493921579024) (lf 891816086218522684) (lf 1826967)) (node (lf 11806492703664705568800) (lf 98964100087860) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990819) (lf 1004418177973239864) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3260771) (lf 7453367392674450538516) (lf 1155085)) (node (lf 31338833174537) (lf 8043708241229526974488) (lf 111057922883658) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 1135020364117508174) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590604) (lf 120952655151184) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1220629) (lf 918841536836894748) (lf 909817290051633188) (lf 1220629)) (node (lf 64324987412501) (lf 9298167905236374257692) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512451469747699730) (lf 122604942393356) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950812216) (lf 1044916484389896200) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361547) (lf 1080976071694614604) (lf 1044928579018293290) (lf 10537361547)) (node (lf 66524816023577) (lf 138550545711156) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861196) (lf 105014367191076) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658034785) (lf 107758045659144) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 909804098328018956) (lf 4630585349)) (node (lf 10805813393) (lf 8265105194513416765456) (lf 891820483728162884) (lf 10805813393)) (node (lf 5839118407) (lf 102262634971194) (lf 5839118407) (lf 5839118407)) (node (lf 127558718357668) (lf 122608163684412) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 7526974222789667537028) (lf 3195253) (lf 8560280123490093989908) (lf 7526974222789667537028)) (node (lf 837765199679471754) (lf 819740897712603164) (lf 1044956066809086040) (lf 837765199679471754)) (node (lf 51132727140365) (lf 1135030259722158176) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 115461539594322) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537345173) (lf 12215148598) (lf 90167738990628) (lf 10537345173)) (node (lf 103915996995733) (lf 16912449576) (lf 103915996995733) (lf 103915996995733)) (node (lf 14765555860) (lf 860285395295158292) (lf 14765555860) (lf 14765555860)) (node (lf 9298289549712696230074) (lf 90167738400776) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569869) (lf 1008926174237950042) (lf 882803390747803698) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 138550948364346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890863261) (lf 122606687289382) (lf 123709890863261) (lf 123709890863261)) (node (lf 3318163) (lf 111058459639816) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3408207) (lf 76973599457292) (lf 4764803079)) (node (lf 10773348927599102173218) (lf 9297861658262689251352) (lf 107759924805700) (lf 10773348927599102173218)) (node (lf 7047159879) (lf 138546787582016) (lf 7047159879) (lf 7047159879)) (node (lf 1908841) (lf 107764958036036) (lf 1908841) (lf 1908841))) (node (node (lf 13892722831) (lf 3383707) (lf 8560054952304818077732) (lf 13892722831)) (node (lf 16174669969) (lf 119857237147676) (lf 16174669969) (lf 16174669969)) (node (lf 100949364644900102929465358) (lf 107764957872136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880243) (lf 122610311331932) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282175639) (lf 16912449571) (lf 8560136018197622521894) (lf 12282175639)) (node (lf 101717107957927) (lf 1008918473160097832) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 1004423673115541524) (lf 8120967257) (lf 8120967257)) (node (lf 139104999932092) (lf 990885382684229640) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 121506840682637) (lf 7600743184681767469072) (lf 7231970454783723536440) (lf 121506840682637)) (node (lf 35738222026805) (lf 123159127523406) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 122606955724842) (lf 1843297) (lf 1843297)) (node (lf 3375385) (lf 127551134302216) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1006739467) (lf 3539291) (lf 6936777493816350752788) (lf 1006739467)) (node (lf 56628540137479) (lf 123155503644696) (lf 990900775847329862) (lf 56628540137479)) (node (lf 50033081294923) (lf 1008918474770874444) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449976939) (lf 1004423676470984774) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 107212584779800) (lf 846766895805202468) (lf 1204243)) (node (lf 133602945179827) (lf 85769960554524) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750412305) (lf 12818743304) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986798647) (lf 882782497342062600) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054252200188107210760) (lf 1135014320695902262) (lf 1044926380263669798) (lf 84628054252200188107210760)) (node (lf 31339772813337) (lf 102266258800686) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675210) (lf 882810541331480612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 1044936275599491080) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 1134986279256391696) (lf 1044936275599687736) (lf 221199)) (node (lf 138551150198964) (lf 138554572243056) (lf 138551150198964) (lf 138551150198964)) (node (lf 942187) (lf 105015306551346) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 6789149493632830849036) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3506473) (lf 7305739392490930634764) (lf 90117)) (node (lf 1319067) (lf 112159850332176) (lf 101162318233656) (lf 1319067)) (node (lf 532543) (lf 9297978763947629002798) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 122607492759602) (lf 1990885) (lf 1990885))) (node (node (lf 5033517067) (lf 3342685) (lf 801722103438393364) (lf 5033517067)) (node (lf 100617059360903) (lf 810731500105793560) (lf 108859436499014) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 8855401038958056620110) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 122609103142986) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422740499) (lf 963877532842246168) (lf 882795692287361060) (lf 3422740499)) (node (lf 8929043885775664726162) (lf 9298077833243826683932) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 860277698176778252) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577781943) (lf 76971719622664) (lf 16577781943) (lf 16577781943))) (node (node (lf 87971199107220) (lf 1135009371618508858) (lf 828755795830571050) (lf 87971199107220)) (node (lf 31339772715033) (lf 11677925422) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 105014366961700) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 103359462211592) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597575) (lf 3359031) (lf 8560172032700990390284) (lf 1597575)) (node (lf 2214830105) (lf 8043699229632225706000) (lf 103359999246396) (lf 2214830105)) (node (lf 680003) (lf 8855446060660679245876) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 105015709368376) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797112474236461066) (lf 3244397) (lf 909808493958610964) (lf 9887797112474236461066)) (node (lf 57727112224777) (lf 8265105198911463276568) (lf 1044950569250865232) (lf 57727112224777)) (node (lf 44535388921869) (lf 8855446079352376918102) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 12818677840) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836929063844724740) (lf 107212853674012) (lf 990882084149657636) (lf 10182836929063844724740)) (node (lf 64325255864357) (lf 12080021544) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309248211) (lf 1044957718492545036) (lf 16309248211) (lf 16309248211)) (node (lf 8389615707) (lf 801730896981164040) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627467) (lf 963883583041880142) (lf 828760193877082162) (lf 12550627467)) (node (lf 12416630964) (lf 117659958689846) (lf 12416630964) (lf 12416630964)) (node (lf 139103322218715) (lf 860285396503117862) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050865) (lf 108857020432392) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 76973062357004) (lf 4630683653)) (node (lf 1008894837687255184) (lf 8855419019271705673744) (lf 891820486144081988) (lf 1008894837687255184)) (node (lf 963883583311200390) (lf 927853678659469376) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798631) (lf 105015977869372) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3252619) (lf 7231871364596804927524) (lf 1171471)) (node (lf 1433647) (lf 1008892084880736284) (lf 1433647) (lf 1433647)) (node (lf 59929625468941) (lf 122604941836296) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242064) (lf 127556167467096) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10537312389) (lf 1597504) (lf 6936777503711955402790) (lf 10537312389)) (node (lf 103915996881045) (lf 100059853537320) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951430) (lf 882810540257738772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366077) (lf 91264834125832) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736230924) (lf 1135026965952036954) (lf 891810590539431986) (lf 85837127663781805736230924)) (node (lf 138001394393259) (lf 15033172032) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053652125) (lf 105014501408806) (lf 139103053652125) (lf 139103053652125)) (node (lf 3260685) (lf 7248412680) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 738671708118220820) (lf 11208417415)) (node (lf 125356406513826) (lf 963853888912687128) (lf 107759924871236) (lf 125356406513826)) (node (lf 5436383241) (lf 927853681478058060) (lf 5436383241) (lf 5436383241)) (node (lf 66528037642281) (lf 1044942872669577284) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892968591) (lf 918841536031588368) (lf 7748434241857140441124) (lf 13892968591)) (node (lf 16107552912) (lf 6715425576528734748700) (lf 16107552912) (lf 16107552912)) (node (lf 999912930287337614) (lf 122609103093768) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 127556167565416) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429642887) (lf 927840490224205876) (lf 882796793678037030) (lf 14429642887)) (node (lf 135802102669463) (lf 1008923970718318632) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398278219) (lf 105013293514772) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056863) (lf 882803388063301640) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 6862891436130552741904) (lf 7305793459875714990136) (lf 121508719730829)) (node (lf 68723570860061) (lf 131955757547606) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471083827036192) (lf 105014769909802) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3391773) (lf 666609716033650700) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 90119) (lf 3309867) (lf 828739304498331660) (lf 90119)) (node (lf 1826977) (lf 131951059927056) (lf 882808886426894396) (lf 1826977)) (node (lf 1564859) (lf 819754096281436212) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 882810542673657912) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3440993) (lf 828743700665794580) (lf 13624254603)) (node (lf 1035927981531652258) (lf 819738703118647320) (lf 111056580640842) (lf 1035927981531652258)) (node (lf 113813212455051) (lf 8855419053356566134862) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772246187) (lf 1044957722653294666) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 107212585238552) (lf 882795694166409252) (lf 12013707411)) (node (lf 31339638579221) (lf 927827293198991388) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223377) (lf 1004403881369075724) (lf 6510223377) (lf 6510223377)) (node (lf 66528440393785) (lf 76973598670856) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 101165808427156) (lf 927853684363739212) (lf 882798990822244394) (lf 101165808427156)) (node (lf 35737953542169) (lf 12080119860) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605901) (lf 1004418176631062564) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445859000902036996286) (lf 1044938474622779400) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3359035) (lf 891789697402585100) (lf 1335443)) (node (lf 2214797329) (lf 7896134284241535614992) (lf 103361878294588) (lf 2214797329)) (node (lf 1728707) (lf 100063611715638) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1004410481660166204) (lf 7315693605) (lf 7315693605))) (node (node (lf 112709673787531) (lf 3285391) (lf 81369766690836) (lf 112709673787531)) (node (lf 1400875) (lf 981868289704280088) (lf 7785349200) (lf 1400875)) (node (lf 59929625469003) (lf 8855446081551400173658) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194347) (lf 7785406544) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516071190675) (lf 1335336) (lf 945846089486581796) (lf 99516071190675)) (node (lf 64325524299797) (lf 13690830888) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832787605) (lf 122604942688268) (lf 14832787605) (lf 14832787605)) (node (lf 16980599019) (lf 891802890870751240) (lf 16980599019) (lf 16980599019))) (node (node (lf 1286173) (lf 113262784872526) (lf 846774593728774194) (lf 1286173)) (node (lf 1531963) (lf 138550679928886) (lf 1531963) (lf 1531963)) (node (lf 139103053766861) (lf 882810541465698342) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162371) (lf 1044943972181000200) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 945832895347048460) (lf 13221601413)) (node (lf 417827) (lf 9298167898639304491024) (lf 909834884116725828) (lf 417827)) (node (lf 5436399685) (lf 1008919572671742016) (lf 5436399685) (lf 5436399685)) (node (lf 15638257863) (lf 1004413780731969604) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301723147) (lf 3506553) (lf 8117315080136474017828) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 98966515908636) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793800333) (lf 105014500835336) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248952553) (lf 7248535640) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237015) (lf 14362894422) (lf 828753596270444582) (lf 1237015)) (node (lf 846777897163456660) (lf 918836583665713192) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9076798001593970114710) (lf 105013293219860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 91266713174024) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914386186381) (lf 1135030264486920288) (lf 990889780731052082) (lf 103914386186381)) (node (lf 138001260109979) (lf 113263388508236) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 1004400584847409194) (lf 778331) (lf 778331)) (node (lf 3457297) (lf 127550328864776) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666164743) (lf 3359063) (lf 6567806583544469602324) (lf 22541666164743)) (node (lf 1368103) (lf 1134990677302902808) (lf 1044942873474957380) (lf 1368103)) (node (lf 7047159889) (lf 963882478497087564) (lf 7047159889) (lf 7047159889)) (node (lf 131957033582820) (lf 107764958265412) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10035389073414974177288) (lf 1008895936393117712) (lf 7231952429390097743908) (lf 10035389073414974177288)) (node (lf 32439284424723) (lf 8264979100320919928860) (lf 32439284424723) (lf 32439284424723)) (node (lf 5436465229) (lf 122609640030216) (lf 5436465229) (lf 5436465229)) (node (lf 13724936101522781798452) (lf 666609712007053320) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 31337759285257) (lf 1135006070465912884) (lf 91265371340838) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 1135026961187029032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357895706) (lf 860280998322323492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974943) (lf 1044932977064558600) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939724) (lf 8043483056850111528976) (lf 8560172056890246201400) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 131956025983066) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 882810542271004722) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359007) (lf 6789140486433576091660) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3506479) (lf 7748479264659274694668) (lf 1106053)) (node (lf 1826971) (lf 9297969740255699828752) (lf 882808888305942588) (lf 1826971)) (node (lf 11806492703664705601592) (lf 9297996781644673400884) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925315) (lf 105015709139000) (lf 1925315) (lf 1925315))) (node (node (lf 13624369291) (lf 3539297) (lf 846758099175309332) (lf 13624369291)) (node (lf 31338833174565) (lf 7600977376260437671960) (lf 945866979670638666) (lf 31338833174565)) (node (lf 8043708269824413548682) (lf 1008919574282502222) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788193594314408036) (lf 12818514000) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 12013756563) (lf 878301993364799516) (lf 8560181053094384680996) (lf 12013756563)) (node (lf 64325524299827) (lf 8265123215508996046876) (lf 64325524299827) (lf 64325524299827)) (node (lf 63228026216531) (lf 1004411577950584844) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306077753) (lf 882786895388639240) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107127827) (lf 981896882039767116) (lf 891806192492920874) (lf 6107127827)) (node (lf 66524279119897) (lf 123157382692916) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555702301) (lf 1004423674189283364) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067553) (lf 909834881834975240) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3178813) (lf 7748542315054057996300) (lf 872488965)) (node (lf 6509830161) (lf 927820696129224720) (lf 8560280145480326545468) (lf 6509830161)) (node (lf 15369543813) (lf 8265123229802647207990) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 945860937725395004) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479126669) (lf 3506545) (lf 81371645739028) (lf 112710479126669)) (node (lf 10994736881380117200906) (lf 9298167903037351002136) (lf 127550597431376) (lf 10994736881380117200906)) (node (lf 59928820162629) (lf 1135026961187274842) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943823) (lf 1004423677276291154) (lf 16040943823) (lf 16040943823))) (node (node (lf 12147925139) (lf 11677491246) (lf 8560280132286187012132) (lf 12147925139)) (node (lf 101716973740197) (lf 15033172008) (lf 101716973740197) (lf 101716973740197)) (node (lf 14765670548) (lf 1004393986301149204) (lf 14765670548) (lf 14765670548)) (node (lf 16846250203) (lf 990882084149297160) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 1080981571400237142) (lf 7748515314347014651954) (lf 33537050976269)) (node (lf 32439015923739) (lf 123157785346106) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980386013) (lf 105014501179430) (lf 16980386013) (lf 16980386013)) (node (lf 3260675) (lf 111056580591624) (lf 3260675) (lf 3260675)))) (node (node (node (lf 882795696851353733) (lf 3162443) (lf 990868891083964428) (lf 882795696851353733)) (node (lf 1466531) (lf 702645109048705048) (lf 990899676335702084) (lf 1466531)) (node (lf 5973352519) (lf 1080987063388209216) (lf 5973352519) (lf 5973352519)) (node (lf 16577781959) (lf 122608700489796) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956875) (lf 3391869) (lf 7305676355290286866468) (lf 9731956875)) (node (lf 11745419407) (lf 112160655638556) (lf 11745419407) (lf 11745419407)) (node (lf 120960038027404) (lf 122607894986760) (lf 120960038027404) (lf 120960038027404)) (node (lf 7852679219) (lf 14966227032) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838921751) (lf 16107462768) (lf 846767994779959334) (lf 5838921751)) (node (lf 30239992635415) (lf 8053588008) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 1004418175557320724) (lf 8120901719) (lf 8120901719)) (node (lf 140754468946108) (lf 909820588183601160) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 103914654638229) (lf 138551552344184) (lf 1044932977064869938) (lf 103914654638229)) (node (lf 9224227824150619963546) (lf 131955086458956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 93464864358442) (lf 1827035) (lf 1827035)) (node (lf 3277077) (lf 120953527566344) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2751668233) (lf 3391835) (lf 7748398204264028389396) (lf 2751668233)) (node (lf 30239724199943) (lf 112160387203096) (lf 909835984165224518) (lf 30239724199943)) (node (lf 12101532535098593296452) (lf 981896877006602316) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16108036326) (lf 1004418178912763974) (lf 16108036326) (lf 16108036326))) (node (node (lf 9731956877) (lf 13087473688) (lf 828752498637864996) (lf 9731956877)) (node (lf 92487031319405306755432466) (lf 981870486714056732) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7583965263) (lf 122610311200776) (lf 7583965263) (lf 7583965263)) (node (lf 8121147495) (lf 801717702841434120) (lf 8121147495) (lf 8121147495))) (node (node (lf 48932092846089) (lf 1008913531129298998) (lf 91267250389030) (lf 48932092846089)) (node (lf 1515577) (lf 1135039055815114792) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 860288694903832612) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 882806686598234120) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 918813493921382416) (lf 909828285704781880) (lf 270359)) (node (lf 139100906021021) (lf 15033368672) (lf 139100906021021) (lf 139100906021021)) (node (lf 827459) (lf 105015306485810) (lf 827459) (lf 827459)) (node (lf 3178789) (lf 738667310071709708) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 882782498147827724) (lf 1597573)) (node (lf 1564815) (lf 927820693310537744) (lf 8560181066288524214332) (lf 1564815)) (node (lf 1597507) (lf 1135006070465888308) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 105015709204536) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143965709) (lf 3309923) (lf 882786896194338836) (lf 42333143965709)) (node (lf 57728185999399) (lf 8265069170114444247064) (lf 8560280153176907939914) (lf 57728185999399)) (node (lf 1679437) (lf 8265123247394833252438) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314358860) (lf 122610311200848) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 7748542328248197529636) (lf 29139004497941)) (node (lf 33538930286629) (lf 1080949680529866780) (lf 33538930286629) (lf 33538930286629)) (node (lf 12470512453668770955282) (lf 945860934504169484) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643491687329514818043960) (lf 81371108376584) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550643867) (lf 1080976073842098252) (lf 93466273644586) (lf 12550643867)) (node (lf 66524279021593) (lf 102266795671606) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839366271999406604316) (lf 122606553235492) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8658034753) (lf 990899676335603720) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 945832893065330700) (lf 1409392645)) (node (lf 15100813469) (lf 8855401004873196158992) (lf 891820484265033796) (lf 15100813469)) (node (lf 47834057990151) (lf 9298140900131284402234) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 1004423675799896124) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3228021) (lf 990873289130475540) (lf 918813498284261508)) (node (lf 1053944579064422562) (lf 837755296490520604) (lf 127551134302296) (lf 1053944579064422562)) (node (lf 59928820162573) (lf 105014501302310) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040714415) (lf 122609640243282) (lf 16040714415) (lf 16040714415))) (node (node (lf 99516071190661) (lf 12214362166) (lf 6789167522324991524902) (lf 99516071190661)) (node (lf 99517816152213) (lf 837768490630152232) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 1004400583371014164) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 765703198936973320) (lf 2072701) (lf 2072701))) (node (node (lf 85835946946058649289785356) (lf 1008926176385433690) (lf 7453376416366379712562) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 13690830912) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218653) (lf 990896932522786854) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326211) (lf 115454224498696) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 6567779561946705330196) (lf 2617368583)) (node (lf 10773348921001831055364) (lf 10200875032) (lf 945863681135755332) (lf 10773348921001831055364)) (node (lf 5973270537) (lf 7896134317226884448332) (lf 5973270537) (lf 5973270537)) (node (lf 66528037642343) (lf 107758515585092) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745222795) (lf 3408255) (lf 6936777502612443775012) (lf 11745222795)) (node (lf 1425552) (lf 123155772080156) (lf 1425552) (lf 1425552)) (node (lf 100949364644900102929432590) (lf 107758515421192) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315731) (lf 120959097798748) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429659287) (lf 16912769148) (lf 7453367402570055188518) (lf 14429659287)) (node (lf 101717107957911) (lf 1080976068271767592) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288921) (lf 1044940126843371540) (lf 6510288921) (lf 6510288921)) (node (lf 140754468700348) (lf 1044928579017981960) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 121508719763613) (lf 684626316250775568) (lf 846777890384609336) (lf 121508719763613)) (node (lf 35738222026781) (lf 131955220676686) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555800657) (lf 1004423674591936554) (lf 53332555800657) (lf 53332555800657)) (node (lf 3408153) (lf 7785512968) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2885787659) (lf 3178845) (lf 7231925398996240449556) (lf 2885787659)) (node (lf 88858040197222780681601030) (lf 131951596797976) (lf 1044943972181082182) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 9298167931624653324364) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255283307) (lf 1044957722384859206) (lf 8255283307) (lf 8255283307))) (node (node (lf 1543675923) (lf 918823944382414872) (lf 8560136017098110894116) (lf 1543675923)) (node (lf 102816619585683) (lf 1134992876326354972) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434513) (lf 7785406472) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 891789696731021320) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107194376) (lf 102265520652346) (lf 1044926380800540710) (lf 84628054252200188107194376)) (node (lf 66524279136309) (lf 11677466670) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191345281055680184474) (lf 1004410480049553444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 101162317971464) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 98965710602256) (lf 101162318168120) (lf 778267)) (node (lf 1135011022429913244) (lf 16912449656) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876611) (lf 122607492595762) (lf 876611) (lf 876611)) (node (lf 3326245) (lf 747674509326467084) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 828739302619283468) (lf 155653)) (node (lf 1319063) (lf 113259361976336) (lf 101162855104568) (lf 1319063)) (node (lf 516155) (lf 1135002771931004974) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 105015306780722) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3318163) (lf 8560090972305744085012) (lf 9597722763)) (node (lf 127005875364007) (lf 810731503863889944) (lf 8560280150977884684358) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 963883578008715342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 1004418179181199434) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570453523) (lf 981891931351760920) (lf 7748515306650433257508) (lf 5570453523)) (node (lf 8929061900174174208146) (lf 8043708243428550230044) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750395921) (lf 1004392886252634124) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577650871) (lf 990868890009567240) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302635278484) (lf 112161125400640) (lf 8560118005998136262698) (lf 828750302635278484)) (node (lf 66524279136297) (lf 138550143057966) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817037) (lf 90166329475108) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023615) (lf 945859281344233480) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204363) (lf 3424567) (lf 882782500026875916) (lf 1204363)) (node (lf 2214830097) (lf 8265060158517142978576) (lf 990895278289190972) (lf 2214830097)) (node (lf 1614019) (lf 9298167918430513791028) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 122607895412792) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797112474035109892) (lf 3260781) (lf 8117477200926966628372) (lf 9887797112474035109892)) (node (lf 57728185999369) (lf 963853891194765336) (lf 120952453791824) (lf 57728185999369)) (node (lf 51132458688581) (lf 1008923972329013334) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 7248535632) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836931262867980292) (lf 1134996726765027356) (lf 1044925280483409956) (lf 10182836931262867980292)) (node (lf 64325255864341) (lf 12214255656) (lf 64325255864341) (lf 64325255864341)) (node (lf 14698569875) (lf 105012756578316) (lf 14698569875) (lf 14698569875)) (node (lf 8389615675) (lf 828752495148040200) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111115) (lf 1008919577168183374) (lf 7453331380370105925682) (lf 14698111115)) (node (lf 101717040857240) (lf 123157516910646) (lf 101717040857240) (lf 101717040857240)) (node (lf 14832853197) (lf 1004400584578973734) (lf 14832853197) (lf 14832853197)) (node (lf 17249050849) (lf 945864778902454280) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 76973599227916) (lf 4630814725)) (node (lf 303139) (lf 9298140877041540218896) (lf 909834882237677636) (lf 303139)) (node (lf 1035941177349128326) (lf 1008918473160097856) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 122608163913788) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3375481) (lf 7453232293481722200100) (lf 3154255887)) (node (lf 25841409253391) (lf 1080949679992406044) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849541) (lf 122605478772744) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132323209296) (lf 127550328922200) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12147990677) (lf 13691543628) (lf 801731998506172454) (lf 12147990677)) (node (lf 846777897163571348) (lf 918834384642424872) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 999917328870719638) (lf 1004410478975811604) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329235005) (lf 91265370996744) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 1080987066810892384) (lf 909824989048946738) (lf 86322065875085)) (node (lf 138001394393243) (lf 16107044928) (lf 138001394393243) (lf 138001394393243)) (node (lf 9298167940976811278492) (lf 122606687453222) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3293453) (lf 7785283592) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 738671708655091732) (lf 13355901063)) (node (lf 125355399856260) (lf 981868287690604568) (lf 8560280149878373056580) (lf 125355399856260)) (node (lf 7047159877) (lf 8043744298613848326220) (lf 7047159877) (lf 7047159877)) (node (lf 7584161833) (lf 1044957722250641476) (lf 7584161833) (lf 7584161833))) (node (node (lf 1187857) (lf 927831143100301328) (lf 801730899531415588) (lf 1187857)) (node (lf 1966224) (lf 810733699129049116) (lf 1966224) (lf 1966224)) (node (lf 1071978770998050958) (lf 12818448392) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676557187077582389300) (lf 127558315049064) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429905047) (lf 963877534721294388) (lf 909818389563260966) (lf 14429905047)) (node (lf 135801968418983) (lf 117655797940264) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626072694859) (lf 122605479559188) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007727) (lf 891810587452260360) (lf 1007727) (lf 1007727))) (node (node (lf 6936696433977169445004) (lf 702640711002193936) (lf 882806687403638840) (lf 6936696433977169445004)) (node (lf 35738221977629) (lf 14362280022) (lf 35738221977629) (lf 35738221977629)) (node (lf 140752589668572) (lf 122606955954218) (lf 140752589668572) (lf 140752589668572)) (node (lf 3440925) (lf 8559955859918876213260) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 7231970430594467725324) (lf 155655)) (node (lf 1269911) (lf 9664659472) (lf 7748515319844572790844) (lf 1269911)) (node (lf 1564855) (lf 9297978767246163886132) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 1004410481391730744) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3473761) (lf 828743701202665492) (lf 11476787339)) (node (lf 1035923583015338118) (lf 918817891968090136) (lf 1044946171204337738) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 981897976518230094) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722712141) (lf 122609103372362) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14161191059) (lf 1135014318682636312) (lf 882795694703280164) (lf 14161191059)) (node (lf 64325255864371) (lf 8043744272225569259548) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965201) (lf 860290892316508172) (lf 7583965201) (lf 7583965201)) (node (lf 70926621122649) (lf 738671705165299720) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1269787) (lf 927853686511222860) (lf 8560172049193664806954) (lf 1269787)) (node (lf 66524816023605) (lf 112162266251316) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398229021) (lf 105014367027236) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105473) (lf 103361341259784) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3391803) (lf 891789699281633292) (lf 1597587)) (node (lf 4362346521) (lf 8043708236831480463376) (lf 990895278289256508) (lf 4362346521)) (node (lf 1613893) (lf 1135007169977516086) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1004413780195098684) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093899) (lf 3375473) (lf 990873288056635412) (lf 112710479093899)) (node (lf 58827831894059) (lf 9298140881439586730008) (lf 1044956066809086032) (lf 58827831894059)) (node (lf 51132458688525) (lf 1008926171352268890) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194343) (lf 14966227024) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876947) (lf 548904) (lf 1044925280483475492) (lf 10268876947)) (node (lf 64324987297813) (lf 13825065000) (lf 64324987297813) (lf 64324987297813)) (node (lf 14161584277) (lf 860277698713649172) (lf 14161584277) (lf 14161584277)) (node (lf 16980599003) (lf 909817289648668680) (lf 16980599003) (lf 16980599003))) (node (node (lf 15944730714125) (lf 981902379597906006) (lf 846774594265645106) (lf 15944730714125)) (node (lf 33539064487979) (lf 12482773050) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733389981) (lf 1004410480183771174) (lf 121510733389981) (lf 121510733389981)) (node (lf 3187075) (lf 108858899480584) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 1044912086343942156) (lf 11074183301)) (node (lf 1351843) (lf 1134986279257047056) (lf 909834884653596740) (lf 1351843)) (node (lf 5973270597) (lf 1080977167783411776) (lf 5973270597) (lf 5973270597)) (node (lf 15638257831) (lf 107757508788287) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154239495) (lf 3539321) (lf 8560036937906308562980) (lf 3154239495)) (node (lf 11745452199) (lf 100066027552796) (lf 11745452199) (lf 11745452199)) (node (lf 120960038027460) (lf 122606686879752) (lf 120960038027460) (lf 120960038027460)) (node (lf 140753663541480) (lf 14966161496) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1677910035) (lf 14631067738) (lf 828753596807315494) (lf 1677910035)) (node (lf 1499191) (lf 1135009369000722472) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 81370236452884) (lf 6510288983) (lf 6510288983)) (node (lf 139105067049149) (lf 828755793682972680) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230797) (lf 131954482544752) (lf 1044932977064804402) (lf 121506572230797)) (node (lf 7010609527555859234970) (lf 117661435084876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 882810541734133802) (lf 778327) (lf 778327)) (node (lf 3490065) (lf 7248478216) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3424599) (lf 7231889370199221420052) (lf 22541666230281)) (node (lf 30239724216359) (lf 100065759117336) (lf 107759925035076) (lf 30239724216359)) (node (lf 5973352457) (lf 9298122895628379537484) (lf 5973352457) (lf 5973352457)) (node (lf 131957033582820) (lf 122608700784708) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10035389081661512728588) (lf 1008913528579162128) (lf 828752496758816804) (lf 10035389081661512728588)) (node (lf 63225878470707) (lf 8855274910680699322396) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750412365) (lf 12818513928) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724936103172250566708) (lf 738667307118723080) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 48929945329673) (lf 107214598045750) (lf 990883183661285414) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 1080987063388209192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 1004396186398179364) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 97863783038984) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 8264843985735028801552) (lf 882806689282687032) (lf 8117414155484147122316)) (node (lf 11658900734477227950108) (lf 14630715482) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 140752589668512) (lf 1004410480989077554) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440927) (lf 7231862344203410636812) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3522863) (lf 846753703007846412) (lf 1138821)) (node (lf 1237135) (lf 837748699823554576) (lf 7453376421863937851452) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 918833285130879028) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925283) (lf 122607895183416) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3162467) (lf 846758099712180244) (lf 13624500363)) (node (lf 22542605918217) (lf 8265060162915189489688) (lf 945866980207509578) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 9298167932724164952142) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429734148749317144652) (lf 6376063056) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 14161240211) (lf 837759151358033948) (lf 891802893421166628) (lf 14161240211)) (node (lf 29140480991253) (lf 9298140883638609985564) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618214931) (lf 105012756348940) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305946681) (lf 81369229328392) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107389979) (lf 1008918477656555596) (lf 909820588586516522) (lf 6107389979)) (node (lf 35737953443865) (lf 131953475846196) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 1044940127917113380) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067521) (lf 107757508788232) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 909804096448970764) (lf 1409359877)) (node (lf 6510092321) (lf 9298086833846011674640) (lf 1044938474891575356) (lf 6510092321)) (node (lf 1026932878448541828) (lf 1008908577555349562) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241445) (lf 1004418178241675324) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093893) (lf 3539313) (lf 81371108933652) (lf 112710479093893)) (node (lf 102816082649227) (lf 10469310492) (lf 127551134302288) (lf 102816082649227)) (node (lf 44535388872717) (lf 1080987063925211232) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943791) (lf 1044950575089516626) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657349) (lf 12080930868) (lf 1044925280752042020) (lf 86321931657349)) (node (lf 101716973740181) (lf 16107044904) (lf 101716973740181) (lf 101716973740181)) (node (lf 14094467220) (lf 860280997248581652) (lf 14094467220) (lf 14094467220)) (node (lf 16846250171) (lf 1044925280483049480) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 117660831383638) (lf 882803389405626418) (lf 51129237020685)) (node (lf 67623924949035) (lf 131953878499386) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101304989) (lf 945860936248999974) (lf 15101304989) (lf 15101304989)) (node (lf 3285391) (lf 1044946171204288520) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3244363) (lf 1044912086612508684) (lf 1105927)) (node (lf 1351717) (lf 8043483061248158040088) (lf 1044942872669454404) (lf 1351717)) (node (lf 7047094343) (lf 1135030259721961536) (lf 7047094343) (lf 7047094343)) (node (lf 16577781927) (lf 945863686705791044) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3416479) (lf 765702101975515172) (lf 9731956871)) (node (lf 16040452263) (lf 113260167282716) (lf 16040452263) (lf 16040452263)) (node (lf 120960037978252) (lf 103358321360904) (lf 120960037978252) (lf 120960037978252)) (node (lf 7718199347) (lf 1044957723861254236) (lf 7718199347) (lf 7718199347))) (node (node (lf 10268893331) (lf 1335416) (lf 846767995316830246) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 138546787123240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401625) (lf 105013293285396) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606779068) (lf 93463857414152) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506840682645) (lf 83572547584016) (lf 97863783350322) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 13691191372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 122606955659306) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 120954064437256) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79790579942186610048679940) (lf 3473755) (lf 8117333085738890510356) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 113259898847256) (lf 945864778902536262) (lf 56628540203047)) (node (lf 12101532535098593296392) (lf 9298140910026889052236) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16108036324) (lf 108858027212870) (lf 16108036324) (lf 16108036324))) (node (node (lf 10805715085) (lf 878300893584719896) (lf 828752499174735908) (lf 10805715085)) (node (lf 102816619602099) (lf 1008892084880932892) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465169) (lf 127550328922120) (lf 5436465169) (lf 5436465169)) (node (lf 8121147479) (lf 828739301008310280) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107210772) (lf 1080971125167358006) (lf 1044926379995103270) (lf 84628054252200188107210772)) (node (lf 35737953558581) (lf 98967723868206) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 1004403882979688484) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 101160438923272) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 927820693310341136) (lf 101160975990840) (lf 270351)) (node (lf 139100905971869) (lf 138553498501216) (lf 139100905971869) (lf 139100905971869)) (node (lf 876647) (lf 97862910869554) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 7748371178268217606156) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 7748515293456293724172) (lf 1138823)) (node (lf 1826959) (lf 1008885487811166224) (lf 909830484191166524) (lf 1826959)) (node (lf 565315) (lf 8265069185507607035956) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 122607895248952) (lf 1876069) (lf 1876069))) (node (node (lf 9887580933094851559428) (lf 3342691) (lf 8117450179329202356244) (lf 9887580933094851559428)) (node (lf 57727112241161) (lf 8855364980474223640600) (lf 1044946172009840714) (lf 57727112241161)) (node (lf 44535388921925) (lf 8855419057754612645974) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 127550328799295) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 1008913529384468508) (lf 8560199067492894195748) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 9298239962830412316700) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698602707) (lf 105012756414476) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445145505848) (lf 81371645247496) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698127515) (lf 112163273244748) (lf 945849388021465130) (lf 14698127515)) (node (lf 94300641405253634983526424) (lf 12214337590) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12839492374438441746460) (lf 105014367256612) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 8657969249) (lf 1044942872669356040) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 76971720179724) (lf 2483134469)) (node (lf 10805780625) (lf 963849493148254224) (lf 8117459212916736180292) (lf 10805780625)) (node (lf 127008023109831) (lf 9298167921729048674362) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 1044940129527726140) (lf 7047274567) (lf 7047274567))) (node (node (lf 918820095555379338) (lf 3277173) (lf 6272640672762163413028) (lf 918820095555379338)) (node (lf 1053937981793255562) (lf 85766202261532) (lf 127551134335080) (lf 1053937981793255562)) (node (lf 59929625468997) (lf 107764958093380) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 122609640308818) (lf 1974385) (lf 1974385))) (node (node (lf 10268876933) (lf 12483584058) (lf 6936741474914936373286) (lf 10268876933)) (node (lf 103916265447589) (lf 98960341893160) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215052822) (lf 860288693830090772) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 828753594659684360) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663781805736280084) (lf 1080983768276009050) (lf 7748524321546269409330) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 13825065024) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353229) (lf 1004423674323501094) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 5906235400) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 6789140490831622602772) (lf 4765048839)) (node (lf 88255274414891845003001860) (lf 819738698689347608) (lf 945863681672626244) (lf 88255274414891845003001860)) (node (lf 7047012361) (lf 8043708269816829296716) (lf 7047012361) (lf 7047012361)) (node (lf 62129454243881) (lf 122608700555332) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13892706443) (lf 3506559) (lf 7305712384087305895972) (lf 13892706443)) (node (lf 1966254) (lf 131951865233436) (lf 1966254) (lf 1966254)) (node (lf 131405532717255) (lf 122608700391432) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 122610311397468) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 16912449603) (lf 882796791798988838) (lf 12282159251)) (node (lf 135802102669491) (lf 112158239719464) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769369) (lf 1044957719029415956) (lf 66526963769369) (lf 66526963769369)) (node (lf 1056891) (lf 93465736462344) (lf 1056891) (lf 1056891))) (node (node (lf 103914386137229) (lf 702640709391581200) (lf 846777890921480248) (lf 103914386137229)) (node (lf 68723839311931) (lf 13825409102) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555735073) (lf 1044940128319766570) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424537) (lf 6567707499954620760076) (lf 3424537) (lf 3424537)))) (node (node (node (lf 5033271307) (lf 3244381) (lf 7305712375291212873748) (lf 5033271307)) (node (lf 88859811084653856798556166) (lf 10201530392) (lf 8560235114981610897478) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918146) (lf 9298239989218691383372) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 122608834936902) (lf 7315742795) (lf 7315742795))) (node (node (lf 1812111379) (lf 918841536568459288) (lf 846766897684250660) (lf 1812111379)) (node (lf 133603213631667) (lf 7896125283639350624284) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223437) (lf 14966226952) (lf 6510223437) (lf 6510223437)) (node (lf 16577880279) (lf 909804095508938760) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094462613) (lf 963877535123947578) (lf 7231952432688632627242) (lf 101715094462613)) (node (lf 35737953558569) (lf 112161863598126) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 1004411579561197604) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 882808885621522440) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 100065222246416) (lf 101162855039032) (lf 188431)) (node (lf 138551150198940) (lf 6862999539014284247086) (lf 138551150198940) (lf 138551150198940)) (node (lf 106994141370981130044981282) (lf 990896933328093234) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 8560036924712169029644) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 828739303156154380) (lf 286725)) (node (lf 1319055) (lf 119856431841296) (lf 1044936275868319800) (lf 1319055)) (node (lf 516151) (lf 6863008549512073887796) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 122607492825138) (lf 1876131) (lf 1876131))) (node (node (lf 10403029131) (lf 3375457) (lf 801722105317441556) (lf 10403029131)) (node (lf 127005875298439) (lf 9297969744653746339864) (lf 1044943972449714246) (lf 127005875298439)) (node (lf 120410416455883) (lf 9298122896727891165262) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 111063492919370) (lf 16846250187) (lf 16846250187))) (node (node (lf 10134659219) (lf 1008895936929988632) (lf 882795692824231972) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 8265069172313467502620) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418129) (lf 860278797688422412) (lf 62127843418129) (lf 62127843418129)) (node (lf 1112522164304265398) (lf 1044912086343319560) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101165338640532) (lf 13087211584) (lf 846770193803214890) (lf 101165338640532)) (node (lf 66524279136281) (lf 100067638165556) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 122606553006116) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 103359999082504) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335435) (lf 3506487) (lf 882782500563746828) (lf 1335435)) (node (lf 4362346525) (lf 8855355968876922372112) (lf 1044938474622943292) (lf 4362346525)) (node (lf 1630403) (lf 837769594302578742) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 122607895478328) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797112474236461060) (lf 3309933) (lf 8560199058696801173524) (lf 9887797112474236461060)) (node (lf 10920940896786378440712) (lf 9298122867041077215256) (lf 127550328864848) (lf 10920940896786378440712)) (node (lf 59928551710789) (lf 9298167937122211463254) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927727) (lf 14966161488) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836931263069331460) (lf 1135014318951071772) (lf 90167201890340) (lf 10182836931263069331460)) (node (lf 33538661720085) (lf 12482723880) (lf 33538661720085) (lf 33538661720085)) (node (lf 8929206034056095482002) (lf 122604942622732) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 846766893925957640) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 1008919579315667022) (lf 846774591849726002) (lf 14698373275)) (node (lf 12416630936) (lf 131953610063926) (lf 12416630936) (lf 12416630936)) (node (lf 16980353243) (lf 860288695038050342) (lf 16980353243) (lf 16980353243)) (node (lf 17248952545) (lf 108857557303304) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 8560235083095773691916) (lf 10000375941)) (node (lf 319523) (lf 8855446040869469945872) (lf 7748542345840383574084) (lf 319523)) (node (lf 1035945575395639430) (lf 112158239719488) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 1004411581708681284) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301739535) (lf 3424633) (lf 747687703466000420) (lf 5301739535)) (node (lf 61026049810471) (lf 85769960357916) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 105014366601224) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132188991568) (lf 127558314950744) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 12147925125) (lf 13825761358) (lf 6936804525309719674918) (lf 12147925125)) (node (lf 828761849185206420) (lf 100063611633704) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1108007568553951382) (lf 1004411578487455764) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68726792364093) (lf 990883183660941320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186389) (lf 1080987068958376032) (lf 945853783786258482) (lf 103914386186389)) (node (lf 102816351084699) (lf 983104) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 105014501474342) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 1044950569250865160) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 738671710534139924) (lf 13356032135)) (node (lf 1026919682161262724) (lf 1008889885857480728) (lf 990899677409542212) (lf 1026919682161262724)) (node (lf 5973254153) (lf 8265105227498765598796) (lf 5973254153) (lf 5973254153)) (node (lf 8121032745) (lf 107764958199876) (lf 8121032745) (lf 8121032745))) (node (node (lf 44531361882121) (lf 963877532305375248) (lf 801730901410463780) (lf 44531361882121)) (node (lf 1466419) (lf 8264952078723155656732) (lf 1466419) (lf 1466419)) (node (lf 1071978770998018190) (lf 6375997448) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250681396) (lf 12818743404) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1253401) (lf 1008905283517022260) (lf 8560199068592405823526) (lf 1253401)) (node (lf 135801968418967) (lf 1135024762163740712) (lf 135801968418967) (lf 135801968418967)) (node (lf 104575551798932480008470554) (lf 860278799299035172) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007711) (lf 97861903990792) (lf 1007711) (lf 1007711))) (node (node (lf 8117288054694580748428) (lf 7600761199080276983824) (lf 7748515317645549535288) (lf 8117288054694580748428)) (node (lf 68723839311925) (lf 138552827412566) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709958095008) (lf 860288695843356722) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490077) (lf 666609717912698892) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3359023) (lf 7305757406889440149516) (lf 155659)) (node (lf 1269903) (lf 138548129792016) (lf 882808886963765308) (lf 1269903)) (node (lf 1564847) (lf 837768491032854580) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 1004411580903374904) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3490145) (lf 828743703081713684) (lf 13624270987)) (node (lf 1035927981061849222) (lf 1008889885857677336) (lf 111057922818122) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 9298140911126400680014) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 122609103437898) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 10940022812) (lf 891802891542118436) (lf 12013723795)) (node (lf 33538661834789) (lf 8265105201110486532124) (lf 33538661834789) (lf 33538661834789)) (node (lf 62128917192721) (lf 882810539720867852) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926621122617) (lf 801722100888010760) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3959660571) (lf 963882483530252364) (lf 882798992701292586) (lf 3959660571)) (node (lf 31339638497305) (lf 113261777895476) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605853) (lf 122606553071652) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 103361878130696) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 891789699818504204) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 8265069165716397735952) (lf 1044938474623008828) (lf 6509830169)) (node (lf 11953940561512599404548) (lf 8265060179407863906358) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 103360469008444) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720901) (lf 3457393) (lf 1044916484390387732) (lf 86321394720901)) (node (lf 10994736881380318601250) (lf 8855446045267516456984) (lf 120953527566416) (lf 10994736881380318601250)) (node (lf 59928551710733) (lf 9298167939321234718810) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194319) (lf 115461539430482) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516339626131) (lf 123156241842216) (lf 90167201955876) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 14362001448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832672917) (lf 1004392886789505044) (lf 14832672917) (lf 14832672917)) (node (lf 16980598971) (lf 90165322481672) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 1008923975214694486) (lf 7305793456577180106802) (lf 33537051025429)) (node (lf 33539064422427) (lf 112162668904506) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 1004411579695415334) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 108859436351496) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 76973062422540) (lf 13221666949)) (node (lf 1368227) (lf 702645107438092312) (lf 945863679390908484) (lf 1368227)) (node (lf 7047012421) (lf 981902372551442496) (lf 7047012421) (lf 7047012421)) (node (lf 16040911047) (lf 107764957970500) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301723143) (lf 3187075) (lf 747687705345048612) (lf 5301723143)) (node (lf 11745452175) (lf 102265050841116) (lf 11745452175) (lf 11745452175)) (node (lf 990904631520952460) (lf 122606955347976) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1990771) (lf 12818743384) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 15033720928) (lf 8560118003799113007142) (lf 3691192343)) (node (lf 31339772796967) (lf 112155286831144) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769431) (lf 122605479264276) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224522429) (lf 846770192460890120) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730843) (lf 1135039058432458864) (lf 97864320155698) (lf 121508719730843)) (node (lf 9224227824150620029098) (lf 119860458373196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 1004410480452206634) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 7785349128) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1677860873) (lf 3490135) (lf 7453250299084138692628) (lf 1677860873)) (node (lf 25841275035655) (lf 102264782405656) (lf 8560199086184591867974) (lf 25841275035655)) (node (lf 7047094281) (lf 8265123241897275113548) (lf 7047094281) (lf 7047094281)) (node (lf 131957033582820) (lf 1004413780866187334) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10035389081661512728584) (lf 878287699444989976) (lf 828752497295687716) (lf 10035389081661512728584)) (node (lf 92487031319406406334308386) (lf 837755300651417628) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843434573) (lf 6376062984) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 747674506507681800) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846101) (lf 918841538581725238) (lf 1044926379995037734) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 123153356161064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 860285396368900132) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 97864319909896) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 9297861653864642740240) (lf 7453376419664914595896) (lf 8117414157133615890572)) (node (lf 103916399665309) (lf 138553095848026) (lf 103916399665309) (lf 103916399665309)) (node (lf 876645) (lf 1004411580500721714) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 7305649320498383061004) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3162419) (lf 7305793435686459179020) (lf 1204357)) (node (lf 1564823) (lf 9297996761853464100880) (lf 891816085681651772) (lf 1564823)) (node (lf 11806492703664705601568) (lf 1008905279020466228) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990851) (lf 945860937456959544) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 846758101591228436) (lf 7453250302387237781643)) (node (lf 57727112241189) (lf 918817894920978456) (lf 1044946171204403274) (lf 57727112241189)) (node (lf 8634058123378647646346) (lf 1080977168320561230) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788193594314408012) (lf 14965997648) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 14161436819) (lf 89620667170844) (lf 891802893958037540) (lf 14161436819)) (node (lf 64324987412517) (lf 8855446047466539712540) (lf 64324987412517) (lf 64324987412517)) (node (lf 12470512453668972421186) (lf 76972189941772) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66527500640313) (lf 990873288056143880) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 1008918479804039244) (lf 93464394596394) (lf 10537361555)) (node (lf 66524816023593) (lf 12080578612) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718491165) (lf 1044957720103157796) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034801) (lf 945863679390810120) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 909804097791148044) (lf 2483101701)) (node (lf 10805813401) (lf 8043744265628499492880) (lf 7453376426261984362564) (lf 10805813401)) (node (lf 1630279) (lf 1080966172667019322) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 105015977639996) (lf 15369543845) (lf 15369543845))) (node (node (lf 702640716170477700) (lf 3178869) (lf 81371645804564) (lf 702640716170477700)) (node (lf 129205167055019) (lf 810733698323644444) (lf 7785513040) (lf 129205167055019)) (node (lf 59929625501773) (lf 9298240000213807661152) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911055) (lf 1044957723190165586) (lf 16040911055) (lf 16040911055))) (node (node (lf 99516339658901) (lf 12080144436) (lf 1044925281288912932) (lf 99516339658901)) (node (lf 103915996995749) (lf 983080) (lf 103915996995749) (lf 103915996995749)) (node (lf 120960373522580) (lf 1004396185324437524) (lf 120960373522580) (lf 120960373522580)) (node (lf 16846119099) (lf 90167201529864) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 1135024766928781398) (lf 8560172053591711318066) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 12483231802) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218701) (lf 105014501244966) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293443) (lf 111057922768904) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 1044912087149379596) (lf 2617319431)) (node (lf 10773132748219717271556) (lf 8264843990133075312664) (lf 107759387934788) (lf 10773132748219717271556)) (node (lf 5436399625) (lf 1135039055815114816) (lf 5436399625) (lf 5436399625)) (node (lf 15503777959) (lf 1004418178778546244) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 3359103) (lf 7748398213060121411620) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 117658213859356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139655) (lf 103360468844552) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 120953527591004) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893319) (lf 1597560) (lf 8117414160427787976742) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 981896874993221672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 122605479329812) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606779068) (lf 93464394285064) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914654638221) (lf 7526956208386795044880) (lf 97864320221234) (lf 103914654638221)) (node (lf 1548349) (lf 138552156323916) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 105014769680426) (lf 1827023) (lf 1827023)) (node (lf 3326229) (lf 127550597431304) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1138699) (lf 3490139) (lf 8560054943508725055508) (lf 1138699)) (node (lf 56628003266567) (lf 117657945423896) (lf 108857557385286) (lf 56628003266567)) (node (lf 1663051) (lf 8855446073854818779212) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 122608834773062) (lf 1925227) (lf 1925227))) (node (node (lf 87970662170764) (lf 878301993096364056) (lf 846766895268331556) (lf 87970662170764)) (node (lf 100617462112403) (lf 1080949679992602652) (lf 100617462112403) (lf 100617462112403)) (node (lf 62128917192783) (lf 127558314950664) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 846753699786227720) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252196339615170568) (lf 107214598504502) (lf 8560280133385698639910) (lf 84628054252196339615170568)) (node (lf 31339772813353) (lf 100067235512366) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003407790235) (lf 860290893927120932) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 101160975794184) (lf 2105535) (lf 2105535))) (node (node (lf 778273) (lf 1008885487810969616) (lf 990893079265935416) (lf 778273)) (node (lf 103916332548252) (lf 16107110512) (lf 103916332548252) (lf 103916332548252)) (node (lf 942183) (lf 1004418177570586674) (lf 942183) (lf 942183)) (node (lf 3260709) (lf 8560027917512914272268) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 882782498684698636) (lf 1204359)) (node (lf 8191210140627507527822) (lf 1134986279256588304) (lf 7748542341442337062972) (lf 8191210140627507527822)) (node (lf 581699) (lf 8855364995867386429492) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1004423675531460664) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 8560172037099036901396) (lf 81000833945388945089052676)) (node (lf 31338833158153) (lf 927825094175735832) (lf 111058459918410) (lf 31338833158153)) (node (lf 51132727140427) (lf 981902374564741206) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584211051) (lf 127550328922192) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182728842672787832836) (lf 1080953531236483100) (lf 945846087204864036) (lf 10182728842672787832836)) (node (lf 64325524332597) (lf 1134992876326813724) (lf 64325524332597) (lf 64325524332597)) (node (lf 16309215443) (lf 122604942458892) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955257345633878072) (lf 747687700647411720) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550627475) (lf 1135019264605519907) (lf 7305739413381651562546) (lf 12550627475)) (node (lf 101717107974297) (lf 112162400469046) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305051) (lf 122606553301028) (lf 15101305051) (lf 15101305051)) (node (lf 8657969217) (lf 107759387836424) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 990868890010124300) (lf 4630618117)) (node (lf 15100813465) (lf 9298122862643030704144) (lf 8560181070686570725444) (lf 15100813465)) (node (lf 118211393151111) (lf 9298239979323086733370) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 105015977803836) (lf 7047274535) (lf 7047274535))) (node (node (lf 918820095354028164) (lf 3309941) (lf 6789149506826970382372) (lf 918820095354028164)) (node (lf 1053944578863022218) (lf 963856087935942684) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132458639373) (lf 12818571352) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722695761) (lf 120959097602136) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12147957909) (lf 1335360) (lf 765703201487142950) (lf 12147957909)) (node (lf 103916265447573) (lf 918833285130780712) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 1004403881905946644) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 846767993437601800) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280076) (lf 119859854639194) (lf 891810588660383794) (lf 85837127663781805736280076)) (node (lf 138001394393267) (lf 14362001472) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832738461) (lf 1044940128051331110) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 120952453726216) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 6936714443421567451156) (lf 11208351879)) (node (lf 10773348927598900822020) (lf 83567179005976) (lf 1044942872669519940) (lf 10773348927598900822020)) (node (lf 5973352517) (lf 8265069198701746569292) (lf 5973352517) (lf 5973352517)) (node (lf 66527500754985) (lf 1004423676336767044) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11745222791) (lf 10939924496) (lf 7453286336677250744356) (lf 11745222791)) (node (lf 16107552912) (lf 10469965852) (lf 16107552912) (lf 16107552912)) (node (lf 113813078204559) (lf 108858027065352) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 127556167499880) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 918841538044854318) (lf 882796792335859750) (lf 14429642899)) (node (lf 101717107859607) (lf 1135019264605519912) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 105013293449236) (lf 8120901657) (lf 8120901657)) (node (lf 1056887) (lf 93466273333256) (lf 1056887) (lf 1056887))) (node (node (lf 121506572181645) (lf 85771570872336) (lf 8560136028093227171896) (lf 121506572181645)) (node (lf 33539064504349) (lf 138552290541646) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 1044957720505810986) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490073) (lf 7231790286609372577804) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2885804043) (lf 3277149) (lf 7453286327881157722132) (lf 2885804043)) (node (lf 88859811120682653817520134) (lf 138548666662936) (lf 1044943972181147718) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 8043744299713359953998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742763) (lf 122608835002438) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 927848735823216664) (lf 7305793448880598712356) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 8043699236229295472668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7583965261) (lf 860268902083624972) (lf 7583965261) (lf 7583965261)) (node (lf 16577880247) (lf 76971182751752) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715631349909) (lf 1008913531397734458) (lf 7305739408983605051434) (lf 101715631349909)) (node (lf 35737953558553) (lf 117659421818926) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 909832139095752740) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 891816085010481160) (lf 2056383) (lf 2056383))) (node (node (lf 778263) (lf 102264245534736) (lf 990893079266000952) (lf 778263)) (node (lf 138551150149788) (lf 810743594733699118) (lf 138551150149788) (lf 138551150149788)) (node (lf 1892581) (lf 1044957721042681906) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 7305712370893166362636) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p29583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4620583d0968f08fc2f4480d906a2032548ca91072a0dfc5a34a9196a60e0c6154a8b841608640c04a69951629a41be8a90a75b1954328878a85e3092c17853ab846e06029d4c72f07a11aae3d186aa8f7b22143de53a7847a06229d2c24f0c9a0a2a605c23907e6170c60543d388160f4a60cc40b0e5e0f4a605c19b03d52a163458095057d1ad635c86b50c352a0e124807b056517b63d385ec95034b9c3df437986f22a045418c090732302a541c37f070e3062540c379150a2a041c08a82a747056c2a353a1807e10ba9cfc203041a060a9cec24901060aca134c24d04d110be314842ea6431304314867f083a092403d803f2641212e442884aa737080c106818884cf18dc0288266a7330404020832d26224e5e98481228fab22143ea53958d961b243c54261809209829c9c39b0dd109a60248268a72321343ebc8350fad4e3e0288264a5a3195c968538d8efe1dec3bc828506e2085416b538b8f2a10529c4c627006e4cda9c3c07b26854e1631387430d314e0e315867f049201ec99d82b127034b9c3f9537f902e1f3a9bec16d02454dee16b808f01c612529bcc08305611d6e36980ff0dd61d6c1794817919e205a9bbcbd10d1e2fd29bac24d06820134133510d847a43ae06c80f6a18743ac14f8299218543ae8a4829521d5442e885862f0c5649b2885d10b0c4e44320c5c18b24ae18b495b418b8c4e18a492c4187830e08140c55373822e149a1aac40706a947ce20191f2851b093c03382d505194dc61ac92d0a6df4944260903ca6db022c249536b8baa4b5c0178197043d4da641b880f91b2203a9b3c209043603da9b2c8d50fc51ca60ad818881831cac394861a817b02f400a80c0a6c7093c146536181161252968c24f25a14a3e947925726b24912947d28f0952129c821528fa51e1304818535f852a449a9aec1f901d94d6e0c8856aa6b312bc253901a89cb175c07184e4a6af022c24b534f8e62148c2be533f9f2a3f0c2608efea66b1a1c30d5323a646495c25f9042a64712f4261901aa63f40fc95784c124a54c762e4823523e6178498cc83f111f224444752058c6a47fe0248264a3e708d420c51a3808e041c01746ab8d561e2a846c5d10b6a17a2451c04f086907be36f8117060507b60f6820303dd20162fe933f0d311ee618c80ff02491ec6312825c8f5b180c303861d269e480431a863321de480c8f49205048a011498e90070f724cdc8ee93192622097c99a908d06120c5c991804703ba468c4228847060a1eb43d883ab0776201445191830cfe0acc34c807701061d048f991ff099202fa98cd34f2402480c319931f23d11ee69a792010c6647a4901931f269e48043fc87b9109618cc8f48635083a43bc0229318a6474d3c900863323d218d4901841d21de011499142df8586039416f53558e5e1e2a9a9c1e3017d4d463d18750a69f47d42378f76a69b17bc9a5d32b0fe94d2614e914ca68f0a8c12d53458e82130c34c5343806612ec07380a0a68317f499fc8a1119e225299ec7410dd509661228258a677091401e825ea67319f434a5335848a097c9888317266a423299bc2450652097a99ac10b23454cce20e842ea66319fc34a532f8e8617ba0e8c0b7038a074410f532d908e4cae46188a2a653181c30082bca64f0ca4992c7430dd54c8e30e842f263f12cc8fa47b58f6a22f4375531da1de00f490282450c3a181c301841d085a130431c931f263a4c4412f91a3211a0c24194810b060a47741d583bb230601ec33f9321856620143d68845085d4c7e260841d0c3a1fe43dc884b085d4c76125861d0c6a43bc902831704bd4c6e382816506d94c6630e842ea62f18b4021842ea62b1b7439b8304a627040409253118c5e0cb412f530f8e0a05942a3530d88461b44080851aa6170494984c7f70fa722ac3e9485390a6233c3df5307809610d2982c1510dea05e4981c71d11971f7c44888caa603101c0a786f706ae1c7441188d911894bfe396857ca5fb18d413152fb811202da979c5d10bd91a6e21492f28d2f19341af8063051d17be34d85ef0d2d4be697b817f02914bde083821f02fa052297ac67d09561a62979c68b012a1252978c149004a041c07a80b6820f0424083821e8eb7205c46788b689cb1aec27247598eb21dbc3ad52ef80ca00ba976c159073e0602975c5d709c923464688804915b1db436288d711b222b2974c8cf10a54b8e003800506264b8a973c8cf10094b9600380030cfe0ac28c4c15b043d227e33f867d231121963da88648f5f1ebc44f52e3875a1b4c179481b8f6a206a970c24d0682098296fc63504c9201e403880aa5bb1a6442988d1919e228242bc24d04c1201e3dc88568fff1ffc468880684cb093413247fd919e1ff240cc8a30f6222ec37548099032230c40452db849a09a296cc88d0f9722c43e552d782be058c01752d582c2057401752d382ae055401752d180ce0a3a967c5d3090e139220bc403082d4b3619a810b06050e4e1c9838d06ea0e245a34393872630ac1bb8b5287270dec1c88b4286f34b341bc839306f62a221bcd2cd18560de454852cd871a0dd41c58a8aa59712f47df4c6b952e31e42a88c6aa59308dc0ac8188a58f06640ce8496a58b188438986e2a5871ddc3ba81c903aa087a12dc24504b54b063bb876f03360f4262fc50909e6317a95fc2350829) (ReplayFast.packedGroup 6 0xdb2a0ec0470171506e20b93e901d9506610382150305505e0ac836ea6bb4d740df53d58f4e4f52a0ac6b10d99504e3269362a82305440bc540f8f2a105aa06c19d0afd502e03880eea813195c22354078476179aa02c20f01ed500e0c8858f28031c8c2b553ff85463f0a9fec5830bcd4fee11d85b50bcd4fe699d93f7a6961a629fac2370272079a9f9c48b012d4fc624384e4a7df09043b0c5b10bd51b1e0d387370afd1b0636387610d814fb63cf8416a7d7090497953e98f9a20fa9dac5bb27694f9e3d08416a7cb1e849f08416a7c7061c0ac83a2a7c34c642f053df81b24b3a9e6d3cd0d894f7645786c4a7b7022c05f53d98e5a15fa45ac84111694f5e12085ea8fb74d943ed53d5848217a29e6c8b30bc54ed611d85ea8fbf1f7c41f48b3911e22ca9d0c6a905954e66319938b8c9619c29bec86510914dee3918568a6f31af4172535b842a06229acc23f25e54d1642587ee901b20343f8533d8402226a99bc6af09cd4c9e11b93cca6471abc366531f8f264c762ca85dea623045c36f8304a60b1d24313874aa5e3011c97841d1808e07423adc24b0eb54c06214937aa57f155c9824a69806a4df252ec38726012376313933c91b718bc99348d98c4e4d12201c4032639235e991931e8bd317442f442b7881e0ada46ac4c127411aae39586aa91a7093c9da48cf94ba29a2464c4032715230e1229398885f107421748bd8d024de2458c5cb26b522460209310910b18bc99b47b1848a1ec243bc4a126b11ee602187b884af091412b441988061062164c40905910abe12482ae8567092415942b184920ac2242c421090917862e485e086af101c1ab427f848e09fa13ec24704f909ee123827a8503091c14042cb88120b2a240c42109010976122825c84bf091412f42f384960bca177c24b05dd210e20192be882b100c20a44138806104a208c4030821146621185188a2f108c28b45678b96159a2b5c5cb0ad513662e784d88fdb210c3f648419086210240ac8431029080644882008fcf22443f3485d9122217241ac89110ed1f3644887cc8fbf22443ef4011906a00423fdc8350ff51f1e41a87c6903f20d440f47b7910a1eda440c88511011f1644287c490cf221443348af916222ba42dc8b110b52146458885090432324410486d919221b2427c8c9109d22ae46a88d290e72354439482d91aa20b244cc8d911311eee46c87ba90e32364438486b91b221aa415c8d91055208e46c8822913b22ac45e487f915621fa414c8ab105121f6461887c90ab230c42a47c191861f0244ac8cf11291eae46787aa90c3233c430476d91b61db244dc8dd0ed9226646b876c8bfb22642fe4897912e17f244ac8950bf91fc644e85fc8fdf226c2fe42018fde08023f6c7f104011fae3f682008f771fac10040118f7600423dbc7b700211ece3d980108f571eac00847e3845217242f0888911aa1f8c0c781bd11a61c943a4888711b220ac18c83b6a7a7135424b43b7880a0eda1dcc405077115a62e585688a7b173429e44db8b9e136a62fc4ff18bd11fe210847e89071084241447d884211f228dc4230a35177e2e485dea78308d49e053b788164eda97fc5d325fd17b62e885ec968f17445a353a38baa4e8a9d4c40b2751302e0598c0aa6e3195c9b84261849a09828f9c7a123e54e76340939ca6db10a49b653738dbe4dca9abc42926ad4c5e20e9316a67718ac99d53d18476423298ac25326294bf612692fca6c310a49b048a3884a228a983c425260d4d3e2e9934ea5c3013497042d7881e0b5a131c24d04c513a62eb84e88573094415c42bd84a20af215dc251057510d621284348af3174c2bc449988521262249c429092512462148490a59b094c96644e38bae138a270c5d709c1139e2eb84e686d710341b5436f881a0dba1b8c40d06e10f5620583d4879f102c1e743cd88160f32147c24f051d0a2e127828a8523093c14842bf84a20afa17fc25305fd0c0e12983028a4f10ac2934289849e0a22223c427088d152e2ea854a8a9317542a445478baa151a1b4c40d06d10db6206836c860f094c183430184a60c02182c25306090b0612882c08893109c2244445884e1112220c4270881110e2138442892b10a424a44978852125a2a1c5d50a8515162ea8544a59f1abc96745818ba616022bec5d30af915ee2e9857a8aff174c2bf52c788524b1a2f3c5d10bcd17962e885e48bd717442f553c5884e4f12542c2511509099e1268266a61f175498741ef84a607ba98dc40d26351a5e1278696a79f222c3eec8c90fb94f3609c818290032324400486f912221ba412c8c910494f2e37493c9909622fa9e3c7d5117d4f1603386570891037e06f80db005d4f0e00d860504c94f062e487a10bbd17a62d985e8a77f13dc5ee53bd844e0f6c0c781bc8fd3210c3f44c2b846a30aa9ddc23d03014ede39783ce856f0adc1e745e38b92178a5a1c64d0ce12a26206815906d1297e44588c79192231a52eca891686297c1c08a5c96870e641c38b4295130e6c1c2839715113c5e7c58f0703663c62782d3b71e0a06dc0dc8eea9e0b3c5c0d98f04a773193433653b79e223bdc0da8f88a76b0b3415d5039894e130481c538f8c6e4e3a9d9c7710ef21d42534ca9114d14ec621584250a694ebe5db8ade985717243d085df2632105a5dbcbc707b62eda5a9c04725f5)) (q (ReplayFast.packedGroup 6 0x36a45488d6729ba0c246e18c271a0e4cec66587f5265653f49c28dc6a9fb19fca7e8da0984f309c6d45503a6561a4aa7cd4f90141538e0018005056620241794ccb8986540c6dd4c2788162eb498494e295232a449028a9126123684a858da729ba102c2068dbf199634c419d83431b8e368c6d48713275e0eb4613813718720dfc53e4ccb999636fca858da71b8e18843898dc72a16369ca6e83090efe1ddc9c78dab1b86010ca848da3066e36a43a993938e862fea665c1192a16369c10b8209199606040b58a70a613102c20793089523341ca6e8a91068634c401d83371b46371ca858da706125434a849393165154366e3862d2a1d2a466838da92a16369c1048211081a2a4469881e503662b34568837d15692a466e3950b1b4e537402692df1b7e1c4c20593af152204dc53e4a91881a2a42a85d4dd067a0ccc1a08da91b8e368c698950b1a0e5434a87d38f1b5554360d9841d0f721f4c42488d51b85542e3c48777081e4814a7655098da603fca8382f1103a205c3ea88b702460e64374550787020dfca8353938da603fca8482f1103a205c3ea88b72726048aa84c383070a541e09193c70dd130b66d48da71b8e1dfc3bb840d1b861d4c3a18c2d070a3162a82c1dd07ed540e26095018a5e36aaa7fc07b014953f6205840f0cee19f416080951b6153ee1d68a838cfe2a0aa7cc7c10fe94c2604482b88f63048c98487b0a9c3192c22354df8daa041428c54dda9be368ca6e94e0a9e71ba4a75c89d0fed537ea6f8d670816103ca708315061e34c46d483f703ba4d9c16d54e1881a53845c354e3875a3682a6fd4f71b46099c6d594f329c210346e394df1a6253ac02194e318121b4c178881d102e1f5445b81230dd2059c1cc83a11b4d53de205840d29eb0c0417f8603002e4b6aa71d4dd0632368aa6fcdc708161034a4694e329be368aa79cdc70c5e18b46b382671b5553c63178dc6a9df1b4c37454ed8d9a0b72a75c40b081a03e407f82ff1b4553a646094e78ff6097aa72c2170412060aa70d4e1081a2e5c1d18da707020e1459e54e39b8e103402692db0c6a36fc5cb83a30e26369aa70c40d29ba368c6e394df861a0e8c6d354dd8816103418082ff291a180c00b8d3125b6371c1968d66a9b704fc0c254d987ce2322202c4050e4a2262a6bc823106d506e118941aa9ab50ac12d46d98dba1b62845d08b23fa0cb487654d3813608940df53d78f4e4f5aa68c20d0b01513e068944ea99f056c0c1456b911e20d42f081f10ad55336047808509a1532e059823903d54bbe10f811125dd53260d387370af9531e06980d5005d53169f48418876f063c39283b6a9871c0c1b854c18f26161c2f054bf8f4208cc28585e2a97b1fec3f851a3811209448d15377a6ee2fc2a5dc509192d2c2628484f1161152e62848cb0994b0e1c0a786f706ad2a8e6528ab10aa62a8a652c5550abe3292a5bcbf30abe29e2a5acad917de16245704ad98b0e165456c4aa58ab62a92a59c1650a9529662c38a58a96308bc0bc4aa58ab2153455254af8dea1c62635c55d18d5044608a8111043d2c562c885930b0a2c52a56c14503c952ae0cd83ef03c952a611683e70f2a0e2c20a54a78816066c10f54a583360f4aa2fc06f28bd050e52684f9193104c62df8143026200ba64bc4f1192d51f615e86b328f9528e35d80e309cd4fce06e93f2a94320b441c4c1987e630629f3c23527cd527ea4f8a4909ea324aa4fc50b09e228ca33ac19b275119ce33985ff0ce94d7611287cd0fce4d72a4ed2d901d9526e0a986fb0402209c1aa5499825a04f401754978a3a151aa4ac05704fd524e0378178a9231a2415f548f8236088c0de419790b62232098c1970262079aa46c10b05fd522e0b28548a913056c2a45487833607a23edc7db0375217e3f6885ea90b083c9755483808e02da3f1c5950fc55206107857ea86f1474987423b847650da3efc7df083151fe3ee883b083151f634592eaa8f7194c2235479848217b2a3bc7a70bc951d624385e70bca080c3b7857ea8e705640c2547184825112994c85704c60054994546f8482179aa36cfc11e5e0a5c7a1546b853e448a846c23b0f4e42322dcc23b0b7250daa34c41728cf06fca32c7e7107d518e2de84d4a6d702bc9b55439831e50e2a30c197033200baa1cc3e32871517e0a7817890b321cc42c4c1983363062a2ec7710ef21d5aa2dc0a50d3251663e388a8a8af1e541ee941aa8ab1cbc3ab54538dfa1e2aa28c479289f1aa426c46d98db21e2a164c6a90591513602692daa89720fc44785e2a89314742be87790a8d168e39685a30ead511e3f9825ea88b1e942f45443831e0f6c0df540f87d2503a444c3e3111151063c082d6a87f01340c0543d8b2a50ee3c985e0a8731c941dc54378f4e17aa8c4c5d5231150d63ca9433882e1d2e3a59431915620e22b4c8350ad12146428888ca85f04d4094802ea76b1e949da53e5846a4f92a16c23507ae4f920a1c0b50286079a2dbc7a50b6e4f5a0fcc1f9283550ae3fd884ca8534b642f15427842a0602a12c72708f215aaa11c4150fbf1f7c0bc44db81a2136a982c7370b012226392818f080a16543c982290b92221c444882b26ca22ac1dc83b7037a06fc3a58749260a01ec33f86d301fe026c34a88a125ce205c44a82b105e21be43538898a843143c9f2541f82b2) (ReplayFast.packedGroup 6 0x184496e8d6b0cfe30b46c486d106122edc69683391aee1d0c3758c051176219c995851b270a158424d88b8976f18446168d890da20c245db88bf0dd61cec68a4bb78da22eda68ac40b0e861d0467ccd772a1636423d7cc2d0816103417f948d01f21ebc20583f703c614da5dbc84b176e126c98b4c05914e1a64601c4b31b052ede433884b0a364c5c2b088b9894e4d5c6bf47af9b3a36246bc8d2d1aee22e43d78d9891731dfc3bb87528cd3102c206866929e91ebe021840b06561d0c6728c13183622fc1ed8db68cd32edca90951f185a0c2419b833319f219a47058d3d1c2e382467288bf10964c5c2598e128cd333e419b8309176e5484a8f8c2d06a2091c3348d0f1caa38a498484230da233946e688b70cfe225431f92051cc119a61848351048e10743348d5119fe350436893090e8634d4375867f116e2254902863f1ab519a620e87770efe1d4c184840d008619a43d786d10202300c98492051bba38f43a18ce5117222dc5fd951907022eaa601cd0d19ca22fc42593170966345245cc40d081e3014a838c028f5f3ad49028d1a8cd31ddc3bf875306120d44123863f05361c4c33486d1272638ca334c41d0dd222dc45f88b9112a212c3d793170d1a19a267cce6b1a524814771846919f12ede77395212a3e30b42058e671abe349475c804302021b44a7b8e23064a549419b8e3f240a2edc76f552588161034180860304d153de19994f6aa471ff413e55218816103419d948c976f1c4c5db86e9278e0492a8fc8db2a3e18843168e611af24814687551f91b639ac3118d9d1a52481477148db91b618c4a8ec62b1ccd546e00b80250175545e999932d0d29352ea8b84b31a95545e3fc884b2665545600b8025017d236e46d8c2d0a693396368932491b73394616835108161034a6e948d0d9e184418483350672236c6878e551cd6382c71492dd08460a4c6e682590fe61fe43fb87f50f7a22749958cd9006e545c7148e6b081e0b8435e95151ccd545e1a880570ffa102c20680e500ea545ca8c837f07322e6c1ee86e4aa330d44123840b081a2e745d682ad84ea0ab444a551786a2103c13d837f16f554563a1867f0d25236e206840b291a0cd4184804511b623043fd951504b9236e206840b291a0ce419a94dd0c06182ca8b951911b6382438a8e3691b71b3c46d86030c1619c476f55198ce23b8a96ec40b081e4b72a8bc40d0816523418494dd0d9e1ba4767845f1d5154561a88293052a3342727c7130dd13396727846908c23392727ccd908de393aa89c67f11b154462b18482aa1f0964a5ed34b0d290d463c4877706a252f2a71c3ad29c5543631b91fe9adf03fc0808d6f185a3622a84c07b00fa37346e38e48901b1a04406939caa034b9c15954fd870e0e645ce426580260992a78c1050f555376205840d02160c1a9a1c8cb02e94b7604482c09bcf01ec0504dc78816103c6e1c68b012a0b02437c86f1135341e68385189b7f53ac46e4a918cfe22521a8ca9106a136ee00984349b6f1f540924db58d0212026d9c3a51bcd36c63d587f304b936ae07f8319149234c69e38a689493188418c8d30947b155c2ae8a3893b728f44ed85511491359e2e780d104011ec607f83150f6134c636994ec9a0f219c3fc4c7d8f6e1fe2548c40d081e4e921a8d3431b7636cc1a884b71b850d461a88d311b6e36ac54888a31b6e36ac5488db326861dfc3c487770c6636fc3668dc30ea21afc6e38c7c95232a446b3849b1b8618aca7e8dc725ba36dc6d58a911ace537401e8d071b8653f49a184c71b62000c24d8dbb06a236d469854dda9ba370a6dac4830ac614b46da54dd9b6e36ac9a18dbb1522359ca6e830929e2341c2638db11b8e4bd6315825f26964bd26e3d3431b761d046e354f1a9fa2a446b393431b765374184933b0fea4cac46c8dc6a6870d446988db72a0113ee3f987f90fea4ba43e2932b0902028427d86949b6f36cc22f8db69b5351940de4da78ff21f140524da381061a042414da180fa4d0a353c07d01490d466d095090fe6205c3fb889d29ba0c245488d6700821fe43ea8125024653c46e38351044e537418486a70dd61ba41f48795073236a420a8da710760cc44128da3194a0bc2a78ca9129e2359aa85c1e307f954265488d67008253c45488d6729ba0c2412f54ed8e221ba24a0c1ab128152f620794eca7ef1fdc44e86e486a32a446b394f106a2371a665c3e317590d465488d6729ba0c241a8804104be1fdc44e87f90faa368420686a719962e72353c6d30d4e368a6d0c10101fe36d46168da29997537418486e91522359c020812319960e1c6d34ccb9522359c02094dd061210340918cbb82ce0e9a616c40b081a309e08b86df060d250639d83fc8d4f102c20686cf0da20c1c08b8db486a334c46e18a911ace309c6e3862f0d4e0d446658d068d4f371c205873b0e820ff40f08dba86a334c46e194fd29ba309c19c8da31b8e1b4c5488d67067e369c1eb830919761dfc205877708021034207809903ba4c241fe8da10ea2160c5bd8941175a2e7456883b507660d440e087e1178e18bc122870f070a226412c86a72979309e6138da30816103408583070d9e2a446b394dd1b8e18bc19a8da90612370c3a18c2d0f6a1fda616ca911ace371c31794dd061230b412c4ccba9fa2a446b394dd06124cec66593f6984f))) (q (q (ReplayFast.packedGroup 6 0x3b6e76a8ea11dc21d442ed8741194d31ae0b385d10baa31aa4edcec719ee348c08f8167043a17442ea820b1d4203dc07389da8f6721943d94d5d823e14bc763816d1ab93ade1178e7b8f32384e2ef8dff94be1c72635cc6b18cd047e08f8ee69bbf3b8c7634d9783c61d4a08fcd971d6e3b94770811f1d16384c3be87750ba2174c7638ddf0a5e3b543a885630e8232cc2a78cae9bbf3b6c10c820b0305365e76d8219041614b40c147b58f6a21226a8c4a926651f0e999942b1aa1047e2ea85d30bae3c8c6ef8e7b1d6e09a408f8d5d0a5a04342958e650a4e3b5477286110c5a12640458d23007e38cc423932b2a263b82134c5d50ba6175c2498491004a1844293411f9dc2126c1348d2300763c8c6ef807b0baa174c2148e7b1d6e4dcc6ff80ff1b2e39942628ed5036a02943e187d3023d365e1348d23007617542e984291cf63adc9b98dff01fe107477288d5063219a6334884c84d317542e984291cf63adc9b98dff01fe175c9b6808b1dc2126c26384991cca18043148043266621343eb812306120c541348d969e47174c2eb80950d161262773cec71cca3b8e22f8ea09cf7384c763853b1cc239ea76dcedb1d8d3b7e00e80b69db7384c2a68e130ba2154c5584a9f8ba2175c54f4eb9918e1c7254fca9b0a9e2a7a75ac3bb07f13aa62ea85d31bc539862ea85d30bae11042218609003a1262721c77d0eea1d4271fc3bb07ed38f602294d5266538ce25f93329567048c556d3c70dd5295652a8ab3155216545564ab38b12163c55942c981a20b22711c5d50ba6161c2ca8b0c9c2f0cf41ff4e139c26385a704ce09083122ce45986c49c2f3a842e885d50bae385c64084f31945385e75085090baa175c2788c829c271e1c3ba86cc9c134f7441e4e05a8621d22700c5d10baa37f45b1c5530ab22d8a6fecec71be733c42378e969bd304342934de388564dca6eec32d04b936de2348cc28f232f5c5e88587179d07e62cb8507013608943c883e903f251a26d9c6f502a21e6c1cc841910761f7443688c702f236c629e845d0e39369e39b81a707a536763ca87232865366633e8d918c52545a6c4c067281129661f893a894ab295452c8a569aff1e8c9aa4d7781fe1b4c18c81231ad74dfc1794a3d840650124edca3d13b5358e31094ec9a970eac15f4d418faa219c09185570a3134e616693629a6b01f425695109a5b0bcc4048a829a5334a418b83191e1934a6787832d1e4513ee03e867d09f5349632584449a1b0eec5424d098f021b3267fd341181133661dd82be998318bc1948da704bd304615e860926c5303e3458496981312ec35f8694980f01f425780a0890301f433e848097fb0cac67281b3117e1f549894b3b86b20a3a572c63f29291206257848091b70d6418146698fae048a1d2d39726750d4e3bc87710ea50b0638294b2836300f401b8ef8835f35ac12f40c98cd203e466c8d4b0c6201142058209042210341a48d2d19fe03246f48e0504be1fe43fb87d5113a06bc46d8c07181207a42e083dd181906be0d88de91a7206bc0db83e307b637f43768c1b0b6637e42ac8c16835f34e41048211024e06bc57281e90b6a305c2ad8df8835f059c20681ae8363102c5c441af86fe36ca064c631008a10741a8840b0802103c1d28d631c86330407f825f0fe61fe43fd87d51096049499981ab036e06c40d788db1db60d4c1608c0f17fa0fa46928c13019216cc3f68c11112613f43d085e0858306ac46d83ad0582378a1d2c3510816103420783a51a824c2459d8d34874b1b4c318804506a2103407f8d0904be1fcc3fc88170faa0bc4091834f02ce0e947044d0981fe1b4c31880451aee097a67fcd2d0c6201146848cff1a1a34a407f825f0da635de3f987f90fee205c3ea889d1adf0bcc3dc83e30dd5357e3188d51808a097a6a5c66919b203e431880451a5a35446af8d4b04bd35466968631008a35bc6a88ee704be1fe4425933309663aa26a8c0ff0c6201146a84d6f8c6201141a882471c02381444887f910964ccc2598df29a5b34b469c832d1c09336633480f91a863364a8e8e6b008203e46f580ff062a354612f86d31aa133666f583511a8633641a78e0b062a01046b7951d04bd35be6f58d4301fe0c5402087f90faa048c0b3840d06920e8266cc3511ade0a5466c4d6f81fe0c540208e6b0c5e1b4c12e82f11ad7205c3f94d5b844e51a26a8c40b12831fe43fb87d5113a04944a086ea9a7b231c3f24d2d862e0c546b14d258c62011420e824704da09cc6d84d1b820a1b5428d4bff894e19f434c427586a2091c205840f04e90b061a882470816103c17683db17fe09d613a82730fe21eac33b8077058134565c48b8b07b62b2a681c00f05e533e61ee8b8a987721044664b3b875a2ff459d8c0695e330ec61e858915e12cee1368b3a980b2274452481f85e6207c3f84c038f3610625dbc3e9177119a63348d7895c706ac1fb405b848e01fc02d801091b7102c2068c0718120f6c57148b98ac6146a3d7c23128ad19a66c1845f1b1903e646d86691b3a236c3348d9911b630b43348d890da2547c68187af061235e445c94dd1a5a102c2068307002e03e40128bb70dd61cec67288dd19f12ede02188bf0faa212c09293170356126c05f48b99b32184496e8d6b0cfe22e40028d6f1a5a0ce46bb8743180a212c60193329173) (ReplayFast.packedGroup 6 0x14ac72b86d11cd931ae72e8f231bb2107430f82490cfe23544228895181318fc31e85f688f70cec08f8f2308f638424e8c7410dc511ee19d811f08f61b3c6ae8ce318123b4a23dccc10676047c30f877d0eea1d444e88d3708f631aa4e8c67f0492187c5858e5f1cda130c3a089d1100934de20e867f049234da671c67f0492187c671841d199e31ac75986d11a6f4d1446a4ce38cfe092430f8e571616338c72f4cc186763302671c42309861d04368880499833c8c08f8cc10e22376472e8ec1199f1074a89932d11a9330608f8cc11cba113c7308e769983047c604c4651cd90cee08f86370a5e0cec7698c0926ea217a604cedd023e1e1c3ba85d10d9a3ab435f85db19690cee3ba877d0a5e1d44791811f0ba20cec6ed8dd90e821c4465c85db1ba90cee3be87750a5e1d442968f23023e0cec31b944c95e318dc9ba433b8cfe092430f80990efa082c109830906860cec1a094ad07a6217c57884230da21ba445b88bb112a4cac46c8c6a95e317442e98e351d6637dc3a183ad15e10b7e08f82df000d1efe36886e88a270c2496d4269800e047c13482df9cc239f422c8ecc84d3333c08f8625048a19fc16f8cc504d2354c6a7811f0f0e1dd4366851284d30b7c003811f01321e1c3ba820b042609a46758d45098a353c6ac81e70d7e1b346718adc8a27108c2ea85d30d7e33fc5f1851317d50b7e66780070f7e174c2eb84910c12124c00e811f0f0e1dd436682df098612ec2608e9b0a5e394a16fc67f007a18942e885d319821fe43fa87c5265653fc604869903561cec2e282de998319fc01e862504b63a8414b8cc100f6228497382b105864d8c6664cc1981233a23dfcccf0cfe00f408f862509361efc0d594ff0f8e1f1445487f90d2a199412d47bf8936333c33f803d023e18946608d3729fe1efc3e387c525ce22a43fc8a8318121a6499d83ab0e760c241fd8e309a6f001c69b8cce996332c42c48cb685bf19fc03d803d1d3636f445088a725ce1f1416f4dbdaa263ab216fc2b105be379a69bccc1023e1e1c3ba8dbd1a6e131436685bd023e380442f8bf70d7e389a69bc49b0cfe18947158c090d3234dc74d4e2b914222a497387fb15064cec1d5830907ed36f63be87750ba2174c6de87571c7634dc6f0cbf50b122fba6dec4c51bbe38aa69bc5d10ba6163c56c8be89983126c03d803d023e1e1c3ba86cd1a6e2b7466086bf1d5934de33f86251a6e30249c28eac9a6f228445492e70ff62a0c1ef933a999f001c7918d371e46378408f8e8b1d8e376c6de87870eea1b346ea86bf1daa17bc45487fb199d3b562e885d30b1e16546554ec7823e3c8c2978e109d17130c2608ddb0a5e373a6dec03d0c4a3c8c2e985d7199e1fe43fa87c52656029403b84990cee3c8c6de4e119bbe373a6decc091ba9333e01e8ea1199d338e2e885d317e216245f5410d82160522003c10d190a047c74580071b7a338c257852f1c2235ec6cc86bf1b0d3846745867d000e047c30f852b048a38447508cdd08ca33c2708c4210fe61fe44258d511cae39b458586d11129197632e889499c7047c2978ce29b7b04346428007023e3a2c30f852b009a14bc7638dbd1daa21247428e8f113a4b843688e110e261ba418488569dab04346428e8b0cfa01f42978ec70982001c08f861f013217442e98dbd109a211c3e3932b014a1a640d5873b19ed3b1e026811f0efa1dd473692e110ae38341a187130ea64e4c7154e198c7e015c14e827c800f00fc003852f1c95001e01e803f1d1612bc003852f1af5001e33e8009000e00c408f861f0a5614bc5858e571cda1b4440287431c313a8631293469d17047c2978ddf1cd139e61918b969ccb0d0c42b4e279bbe394a70cc857068638aa700c33f07fd37a675e87131c31377e23284611d2d36f66a89333096a3a0a671ce4b08d2338a699c2350f42106498c93c099ef13442e24ceb88ca355a086c10d190933162ea85d70c7e18f469993c51a8d321608f8d570a2b11c4662410d99ee043428a8c850a5a047c6de852d1bbe158c2388cea9bbf17442ea85d3195a153464f4dbd8ba2174c2eb8eb10ac632b46468d3589e23a5a642c11f0cce380242fc85f0e261c4470e485f9da61c5c7134515823e3a242358e8289b3217c26c443b8a2a10ec3d54c73a85203ba585c5d50bae18fc31e8dad278a391a086c10d023e133e72e847119b9043667b811f099e04343888b0b19e20a747004b0b823e2a7e2fb845d19e1043623d810c8bef17542eb8db9278a39da267c11f08ca3b4a23dc6230bee18fc31e847b007e17542eb8e331092227437187411b8a4f1473e447b8baa175c6e493c51cfd043625f803f0c46107404c85d50ba604347478ed31c6621149748d350a6210ac9b98e070496225423d84cf18e511ee2e885d50bae11ec6498c850b1215445858139153d35762ea85d31bd134d62ea85d30bf21b3c69a8de91d79043601f86231c66212444e810d0a61348e0858304821b188c2ea85d308564dcc08685270d9e180c37186e90e820c24a268d9b062e380a67bc11f1d8211c46794c6b8baa175c31f863d1b7a4f1473c411f9dce3a8408f8c6b1a4612ec7704c6b823e126c2e985d726da3a2c24f8ed51aba33da08fc11f1d8d276ea5c8cae823f276c6ef8e651dca047c3be87750ba217547718c6b09963b6a771c555023d)) (q (ReplayFast.packedGroup 6 0x105296dc1e301794b362de85c101794b169e0931910854a7e3d0944b108549f62d98750a4f707740a48025016d044608885269bff04fc1a540a78ab237fc2f140a38dee1c72001c0a70006028a91fc55b14b548ee2ad8a7094bf297c2f143e187c20f9c1ec8bb887c32eb41f08bc8a0b32ca459c83dd164d3f1e04480ba9f4b49b494f84a920b13b9e11c81e49dcb2a142684ee38da603fc1794ee1824a003c0524edd81fe34aa76dcb39156a0fa45944ed98c0617fc1ac8b3b003e0c1a76ac62b2a1d0e9601e83a489f7128427d480d88422032763c5cd29353af62e187589c9f188472743838ab60e0a4e8c62713a136ce2a98db299cb0cac6724bfd8c4e2ff26ccc4a71b311ec602087b09d6708aca2f47e387c21f8a3adc3190eb53a8620793009b7b044c6de49038452240a659c62519653a3e01e825a9aa300fc6a84d7f881635fa719c03f1c652ffe3148bfe9acf10246b34e8b81a251420cac195284939962de87509cbf08cca104dc1806e3a82572c29d15c906c602281b0876f0f8c1db4d0b8b62179a4c4c227281d260e114943c8e6b08fc39442b78e6a0ada46ac41d11a922f612488bc9123091444848438f42210a0a1c1190285259e06c933692c7342c6e0491792c613c44b34915922e24544c183db124924561ee83e91229245e4bd898907c6245a72bc94709e2253a729c25304a239061fc83ff03360f5271dc04b098e4f6a3e1c6310f8538d603d867f056138b6382948a9c57191c324878a9a73193469c4e278c664c1a712c6f706a90e0e03983832961388630686050cd5387e70f846f08aa3e9270fd27d08ae3f1a708c0650885291e523846308ae48ea523cfa708963e62518c20d040a079a517ca31145e13d42868c90945f28c451784f3148d28c6285850909e228c2706c64f0889289e030821e944b2894285850909fa289a512ce0d148e13fc5124e0d8a1a140463b4de189ea312a6efc23901aa087a6edce0d1bb6378422e8dde9bb738346ed8f9508aa3e72706ce111bc238346ef4e119bb63e42706cde108de48e26fbd12508ae444a6efcddf24a937862318de09bd33d5477f8fc327063cba13ec63f04f937966f28315065a473a6f2d0b3062e42026f0c46908a249ea6efc46f08ae48fa6edcddb1f82113c7d14ddb88c2112c7d54dd586a20a5c1498e209b7b084c1088db78db20c126c9c5d701b2087a481c5890bbd240648089030c3534fe2a78d3e9af721f443146b38d66186a6b2c5a128e9100e3d084029ac3024c2b984968f8701143e14d5981120afa6a9c7730ef61d426a5c239016643aa6a4c2290379351611394429a7f1e64a574d3b912621048f94d379d1e3c8c6f24d2b8da60bc2690c32d063235c254fcc9908b22a7a45cc10111713446020930b04b9342e6dc8459193134060128017016d33fe1228891270222f264ccc990bed33ae1ac83a299c72fc45edc4f117b533360ee9482998b0d649664cc1902e092c44a82f30cee352a604c63f0c7a31ac2388c0899730d64181801f167532ce151825c996353ac12e4c9988e231aa64bd32b0d2131ae2ea85d719c24f146664bef81120af2585c1dd1c012a461ac8300949b174c2eb84c726d911ee08f8143271e33ac6a24143828611ec0ef80490efa1dd42e885d3149a17147328752949b047c0a1847b149a377c3c387750d9a132c08f85d10bae39a47068e530d7e39b43898c97196929360a1852f023e29345488e7108c2391a548c5d50bae11042ff9374949b050c297811f08b2113c72e447b8286001c23d8d0089f319f444a447b823e14bc6db8d1084d3092430f8a9082871df43ba87510286001c134847b1a42349c3a08d2a88f711ec27c899f9dd23b743a38e4489f3267c3a087451a4e13e4720499f9a423b643a18e3b09f30d0c0ee83fe88f70d0c13042698286001c08f92e104d23b7470f871317f509a60268e6525c2047c23d8269133e31ac5f784f91c6a3af46f48cb089f3047c2e882130ba6175c2b18b0b1c8a38b4389936d19723264a658e3109f22932585c11f0f0e1dd46598ee90d9a2c2c7564cb38e2632c618f8145172d31ae6ae81450c0651325f7ce25023e1e1c3ba86cd1c2a2c2e35f8bf8933f174c5f7447b8ba2082c10985d31a56342c0f58713197232cc2c48b1e86773a342b18eba8287001c08f877d0eea17442ea820b0426174c2eb8d01198a35846ac80490c3e35943a8874102864db46a484210cfa12ac4cf89a118ea31ec2c485631606354c0f493731a761b4c2fe889d258a145469f41439ab235846b287410efa1dd43a880071a02012408f85d7067611ec585858918d602cc28a8d3f0e26050c6a74c6b800e340402485151aca047c69f8713163d2c2e0038d01009214546b2811f0ba634fc3898cb288f7001c680804908f6145619e885688f7359408f85d11a7e1c4c65c433b9ab2358408f87870eea174410582130ba607a43668d4f0d7e0b7e6588b1c84d317442e98de115c1001e0038d57000e145408f400785be09a40038f23023e0cec6b68b0b1b2611ec6bd852d1b16363c6cf861f0e221b44a898c0513a12c2e2978d7b08f711946c7433b823e0b7c30f80071e460cec23d852b198231ac6e78b0b1cae092433f842319fe394a635c11f05be001c19d847b08ca31aa660cc6b08ca3302635c52b18d63ac43688ed29983) (ReplayFast.packedGroup 6 0x10497a4a578c52442a529ca5714a522ce3ce88b2aaaf08f407b8c412aad56960c78d5a951f547c230845523c5294e5298a8eab470f6c5d755a18ee64faaacfc6f527812ed65da8adc989b006401380be930f1f6c33088b291f323e44c34c4b989a1424625487392e6269c48e899712fe26ec37b858d10e556163cf841891f356141cc88f88d871e7c361559da89647caacdc4632319554611a87a10bc64c6698c93e6a9771f9c0dd4d3f9a7e2b6a9d4c55b14f92ed61ed8bb49a7f0f6c5d94cb5815602c496a4c93a76e55449d44c41840a085407b4c3d8ab252da52bca53045a089c52b4aeb987a0f741f48aea987b30f41ed8b18963f52ec65a84f31925261e4c3890a95df2c7c1ee83e915dd2c7e58f83db1881297e3cc854f14be34fa50fc9e3143d56662d387509423287c1f58a10ab2f017413f531d828a552250ac78f0aba4c724f1c9e313ca0f8c50a49e387ba0fa44f15595886e0b02ac9c23f0ec156468fc871123f9563e8fa92ab0e264a9a579c58715e5563611a85e281d303a42f053ab826e4eaaab3c2f52ace0f42ac5c3e92b131bdc1c093c0942708cc3cc850b014d278650983e707d22782509c9ef07ca284a6f0c4f1146928766f08a1cab0f3cc422b9110ab0b23e41c088f6930f261c1bf8976953714242798a9a90a3481c80484c123d511d64288474986b2bd461a83e318a9560e8e7830f2251469e87b91a7062e48aa327c64f0891560625490a0a78b036427153c18f364f0293fc79b278949de93b8fa7a4fe11bc22a8fa6a4ff3f2c22b927ea4ef3ef493b845d254d294e11a8229045e294aabfc5c50a521602a93c3eb18b1291e5238fbd24a2114493b4c579f7a494423492a698a338b45514c37804a0c1257bcc5715ee0f8c61b4afb95f616246284aa5aa4e2a52551caa515452a3e547822315e955f6abd957d139155ee2ac957aaafb15344da557b8aa626c2abcc5970b1e31baa32c22707ca5084a3281baaaef0f941f38b1ea8cf089c1f29467284155d63478fa4a50b4a142289264aae7021c042821eaae3012c05b49f593ee13c44fa556f80c21112342c68505792d965b7854d16c955b6048821e9b634b4c6d8802eaad7071405f556985ea2964ab3c20d06d95596009801d017d558e2d28578aac316d49eb45bb8b764f5a464c3991191557e0a58370a69f069c9a7537f8d0a0aea9a7c5a5269d4d0e9a1871c94c7154c531496d829e1bdc9bf48f991f20e1c4b6555d98322c9a26dc3d9164d065e27884390bc6065c26d555b8a1654a2aacc0210889555e0c0812b0276531aa10c22707ca10526d8c12b030123260a886f50abe08b43cd83e91192508441d886d118e36c2439c5cf032a1c9c4394e8b89da3a2a567cacf15960f6c5c44acf87ca0f64567555586da0dac0b09362aaa70f745cd555183460af2712c77b0ee639923f5ce250fd5553eaa783708a3f147c2a352ff841a4bfa9e7d3cf0bbd553e10683d4aa9b011c0a4554b83360fbc17a83d0aa9316fc0f655478ef61dcc3a955458ef61dcc1fa875290e721cc3b646b78c8e19aa359c6b70d65550e56e83e917f155061f58ad0aa7f2ecc1ee8bf4aa7b0cfc3a9553b8a8e150c0b18444aa7310ac213854291e723c4479861a92af25544ab861a92a3253c4a8861aaa6f073405f55358702028aa99c32b226154c6032837097cb54c45f9854d17c954c62ac855317c154be330866716691c7e28f93a28e371c7c3af871aaa5b08fc2f6552b816606740f3552989e22812a93c55f18f121660ca88591d150e0e0a78382aa4b0544a105523aa462f642758bd0aa4713f42788bcaaa3f47e48f8844f23c952a61f48adaa7c31e84116859127c252a2a8ec19d0b5a15fa2d7c5af281954661dd82baaa2f1e642f1551189ea14045e5550fa33211a48c553dd82ca0dc26f2cde52252418c18c90e0838307049ee411b82a2046aa85cf35062e3daaa83c2030af9540e2ca83e9258953de2d885e4a9eb13cc5ec54ed85ea2962a6bc20d06e105d63d093e11085046e08d8174a9ab1bd429e47db8f3a178a0bac2230fb605d2a5cc82506ad52ce797910308d24492a57c0452665312e2798c4aa9371bdc1c3871c8c7310c431c548b88b24902a3ac55517c951a6279850917b1517e253842e919715743cc817911961c62a2bc16506dd51462848a08a887011412e543daa461fca3c8c4ab0f2150cea8187f4a5cb228445492e70ff64b9412d40e9a5b203a2a18c20525e529762af8a5ca727208c1ab4d2982264e4a12ac22707d223220e1c8731071070612a8d291e3a0c547b7417b838207c40e1417782f607cc0bb5429865a1f0a712c8251c491f8e3c987e2a84b1e6ca10542380c60a3aa10c22d2845503e3cc80a6a81316ac3a85405a80a5024236845f1e51502688184671e5d5016798912108c6441a981c1a707a9314e0339362989b31342788c529d671bdc9818eb2a7bb34a479c4ca58f3608b465253c5845a4f0620a939798761c7293ec77b0ee649f29c9c3bd06094dfe3ee8825118e38940ba83190e314dce3c786e10e314d562ae8bf0a68f1e3c99ec6f7029e4cf29a2c799045e15742f14edf80263b7a93dc04724f54d06996842ea53f08d494f5337810e072c05f530b82b2507c19c8180994b3294a6b841490a321442f15301806a3ca296ec8c5119a208c420835703e6)))) (q (q (q (ReplayFast.packedGroup 6 0x4e8270dce1d1c36087aa20d365107210429cbc79f046a1424ace41fd883207f441d87dd272d03be11880eea7db1bd42ab871c980f16cc2f24853980e214c24053db846201b4077d4c501dd4f360a8855729a94e5e11594928ebf1d7c20c46c58ed21b129afc39923e5365e01384968d57036435792eb0f4608e407b8d4b015e365c35592df0d991aae2eb86af0d561e8c36687a31c4e4d7a6cbc7790f46365c3a846ab8f461aac3c5872d26ad4d7e04c877f0192077c0ee8756a69318b43dc86d315594bbe12782d6a57751041b8529f8462105a409c6a9289e204c16540eda98a03b2947c60f2ab14a0e09c81e8a4fb1104223806125d533e65c48cf9173149d69cb841894bb199c52e51eb8b821d6254fc77b0ede1b324c3c7970a12261a408c79b046a47cc2ac944a877305641d441f19022203c4168837077207c49f6481390ba204a093ca9f023d04860938005024131f663e8256986b4aec22e928295770f7455d4b49957a2d541f18b48963b0f7458e4aeb95d630d28c2cb6922ef2dc42c78ac299cb189c6724bfd80762ff228fc6fd0a3d17a611f85e8996700dc6594e8f8c563a3a2d7c72d0b5d1c7e37e871ea2ab1c14a2b4c538cae314a33ac3f30ce9450621392ee89b3173c26c443b883e10ea40fc24b103d35060808d40951f30a4547951e98631aec35782dc985347d4900846123d12d165a28c311852311a618c37d072e30c2614c385185122ce45987da951f2a3c22f91eaa01704fc29c4877a51e127624e84b310ed40068059141096612ec8005141a00a13048f2500ba3f647b425a900aa2771e642ef50f3833a532a81bc61b1f7723cc4a88551129136ce26493da98ef140c27789a490ef21dc25d901898c30a9c400883a98bf2eecad18ad2893b127425184b524951276812849d206d21f663b8c5f10fa13c46304c7798be21f463b4b6d89fe2db2648c25914cf53ac376487d98be13f42758c908afb08342be46b98b3221f44234575812615d40d446479b662cd204fc1b5024a003c04f428180ba0a02146c6b90c8e31047dd93a728f21e0436486b10d5a0a341b788cf14ce432e9c78b6fab662dbc22f846d1ee5299e78f8a672b650a3614690f30ca13eee35c8c4121963eec89ac23d03053eee35c86470d920e9ca3c86ad18823eec14690f39c5a2a8c93b50cb8ef61dcca9e4fbba1960e9a70fce1f254649d422e8fbaa19f13c45de50cb8ef61dcc3c0837106621d4a804c33306e13cce12090ea9bcf3ccc86582a3052a45da5a8d3491eed1946328828a90a345547c3829521f1191e93e8de726be191c9c786b90f022d448a082dd219e0b0c072929f21e621447ba8f7908c23dca323c6470c6a19ba5a8cde726be354c2c1938f2786093435c878122820b7435d954707ae4a7caab8a6716a22dba6f3d27d1bce44d433991411e3d379e16e86bb0d3a2ca459a8b37166636cc3cf86610ab208d49e64851a01200cc89d8e3510161f146f384c110a20a748a4513ba2760a748c250099ff20a7480455b5827e061a903cb29166e0e045924b4596ba2d3c1c08b44a2a32ca452d8399166d43ce7bd91ed08d2481a867c2d105b93d2e7a590f3219e3cda7a5d151219e0a4c7a551519ef60a548a850cf853e0a6486753879f963d1414b8f30a6bf1dec3b9833d0ea545e69c18f56a2b345c49af8fc2a06b12ec250903495034e1c5408e34a26b1ae48a0878122b2551a878d0f122f244d414a8fd6a1e343c479b82971e9543c615190f0a2b3310419882dd06e2035c8ac83a6ab6747d47bb846f240134fe69f8bc2a53f310416e836f01ae233c8acc23d01ed1b0e36193eca26701cc0bc4f4796524a7c5994db389e614245b048b5845a36ca361c8b50d8536d60418db4976b2ed45e24f339e8e3ccc14b8fd09ffb3fdc14a8ffc9ddf3bbc14b8f069fd33fdc14e8fe8a19744cc14e90caa29f4b4c9dd4f499e920e9a862d11d053a4312878d0cf053a44d2866c397070a2e7285fc34b1e930d641a44f1fa17e3d2479a8f1f05363c927a4d0cd05420a4c7a450cda2b23de285fd0bf054a0a6414f90cca17f453c85f829d21e1453e1518295229d56963289362a2b30a5c79e4f5b8da61baa79dcf5b052e3cea79fc6d10dd538367068f8b1e4e0a5c79f4e0d9c1a43ec14e90c09c1b0a5415191588d73389435c4b659eee43bc14a914c96a3312c6158b5109e62d8235cc6b90d5e1ab416c877b0f021e243c3939527aa551c1fa95651c1a4d8c6ed938f1aa614a42a18b64aa8b0f6cad252f59f7a0a8c8904fab9f7a448414a916a8d730b7416a86bb0d7249f43bd87730f0219ccaa287530ea2559470695b325ea52245b2d27716c651b4235846d08a63eaa5b1cb6316c956ce3c092771bb62a8c294953aa5eb0cf497a8186ab63431cad8523f966630ac5944b5196da30ac5a850c7a18e48fc79750c785320a7c86355b1a29643b414a8f74ab5f0e9c19893dca8db566ca36523f85263d0a5b7d1e51eea11a48fc4a67a47e299c2af8b6ea2830b5416e50d9a13e118c78c50bda1b20a7415190bca1b3436414a9140ab37566c14e82a3218d566e892829522dd543ea878f511eb611847aa550faa1e11bcacd55adab5a3e2c7be84611f0556b6ad6846f08d2482aad6d21108c6489aad5d2d3031156a60208f12ab4f18ac12e52f58ef61dcc1a18752a217) (ReplayFast.packedGroup 6 0x3042e785cd03f6167c2f285e70f4e0904641850d145507ee00c80c10b9a35942cf8a430bca501c2f387a7048207ec510850d18d107ee28085cd147e28ec4f4868f0b2e3b5a0fbc59f0bc901860d0802e80330064030845308da337a030ce7508ae33ba00cc5c90b9e00642e68c8103f601840fb86fd2a7507eeade864b10f507de2e485cf0032269c4d285cd19020304ae084450e62186c00980611cb610d4246956280c3147406040198182006428e8e5b018207dc24381ff2b7a57040fd8ec50c9601820ffc5cd0b92328a0fdc0c103ee121c00c846d03f614a4a4041fb818207dc24395bd2b8207fc030c44700c207ea0ffc64b19e907de2e685c92b7a57040ff4019818256f4ae085cd0b9200640fb848703ff572c6338501147207fc3258ec513222a8c983910c83ff57042238013086a396a0fbc019018257040fb8581041e07ee29192ea83ef0304a4285cd0b9200643bd92eb01b228e42808732803303043b380190f021dec26e94d10a8d00663b3843d084e0304ae081fb042a4bac24381f70ae21cc400c84350a6107deade887b0ece07ec2a080c1042a4bac243843d261e57040ad85c7042e1e2c0fb930718821b2c51241f7ab7a570467d81f70b9219ac3d181ff18f631145528c2f1d961d0cac48c7883ff556466d41fb8ece10f421380c12b82151c3bc86fd03f64bac24784870c36006421a89910ece10f4ae0867083f7083c26f8580818356f4ae085cf0b9617342e488e903f6326c64481ff0ece10f43a580c11372151c06c877114821434511474b83f623a4ade95c10e9526e62e481fb0b9623a42e68c9b0b9e32243b3843d03fe26e44dd95bd2b824bac06085470ee21bf430d848918de13fc511cc71195503062e585c9137626e42e68c9b0b9e322421e80c10b8e085c0ad854115521e2c656855f0f4619ac76247678a8a150c10a878109cd1d2e2e585c9195a173c64485cd19361e0435793a30d6e2aa42af8ec483ff33ecae088e903f6172c2e48caf2b7a173464d930f186632b43708c2103fe14d429985cf19121d2c63785c5260e14045208763847243aa3a5c8e90a6a14cc262874a83ff172c2e48119027e2aa41c381fe8e9707ec2e585c9195a23a42e68c9b261e30cc2e78c892b7a1d8c3a585470f024bac10380d90306290455483871d651d2e2e481fb0b96173c64495c1042a4bacae495be83f7172c2e6874b193e17342e58a430e96313c47495bd03f616c4a8f85331542046460341fb8b9a172c65081fb0f4e32746278c650a0e28dc9fd824115fa2c342f3474b948623a43b385cf0b9607dc3b18d970a8e4e8c10285e725e6160c3d38d0b0b6a288c6248b05153232346478c8b18ba0e641f4868f0e961052511cd971a1623a42a3820525e61e9c3b982152b82172c5118a2d260e3cca685c8e90a8e08146854d978ee217949f587010f0257042e585b118e2288a63fcd970c3531c633886cc980f0e640ffc55f03fd2c362e685cb27f62c341f487a7193a1d9c0fb85b118ca1a3ca1a41fb8b9a172c62785e527d64f442c18a37161a0fa40fd9365107226220fdc5cb0b9a07eca6994f718c9290e3d28c0691d35734ae085cf0b961734ae788e90b6217942f387730f4e0814adf866b0c96531463f48e9ab9a573c2e588e90ee61e9c51182410bce14a4516d5c10b9e172c4c8866b0c96139c62e84ff19152646ade8e6291d35734ae7842b2b82172c2e385cd27d64bcc5118209145a1abca2b92eb09ce23a42808c651322290a474c5c728ae10ac2e585cd11d228dc521c53f087a4cd43c54a2d8b9e172c62e85011459288e6388a4309fe288a638c5010a1a31c2731cec508be398aae7c2070bce4bcc3d385b12b9e173c2e584ff0a1a317406c8a22ab9f173c2e58c8b18e203642808a42ab9b172c2e48be8aab3117caac4ca389c24f143578a390a1a328aa40c4e109c61deca4054858af215ec3bd9484a60b13ec99d49af834e4c12291c5cd0b9226bc2e78c810b96326c4d8877b0d5e1acc651852309fe15e4399c5a518cd1cc639887330c354d0e35792ea8ed718bc3a283291e7d07fe3b581f703fe1d8c9a14e338c5a38caae5c5cf0b9a17246338c8109fe140465189671471572635786b6ab8f0b3462955c5898e10d2242c049016d020e2e785cb01061a0424255c3864a393aae0ce5b0c6656feade887b9d8a11b467a447d88fa21ecad155bd88d611bc67755bb8bea1a42adcc4df2add56de04580ba8a2f1b442e585cd0a2d35ee2e585cd0da2568c6bd8516ab47172c2e485989cb7568c66dce5b08da336aad1c46308be33ba9bec5cb0b9a1b449be842e8b331d042cc537da6fa145aaacc4b31d95555e042808b25d511f62e785cb0cfa11f2aa3c63b0cdd166e0da859a88ff11fc43dd2e910f531fe2738c7e9da31e9c9914cfb99f611b476846d58daa0bc2a9ec67d0905204e3a186270d251fae068881282eb08d40ba40fb81fa03ec07f87ea9d67157c759549b8abe526a607c095181d535603394d4aa3f08fc2f354eb8032009c05d54d58cae11129c0d38104bd53163808548a9230f0ca4854938c12180433850bb8db20c02252d0bb214212948544c6d8872323a57ecafd0b2e162c5864afd98ca31b42c78afca8af1b6c36b878a8a971bf43c586db0a95512e326828ea8171cbc1ea53a1846213d4a054e1d81a2)) (q (ReplayFast.packedGroup 6 0x3a1c33b8d1d0c5612bc9fc87431d9d10ee13c8e3706a2102c206840f075a2de44c88b9a84f3085c10d8209042209e419f8e1b081a100609f88ce84f3355407f82791b1a0104184840b1d9e1b4c448862f128109e610b821b041208442068343067a09de70d8185119d016e764805b1d9d09a6a7d830f25ce1fcc99d40f98e760fe202dc629083a102c206840f00b6375c6e18e870cfa129c9848d1d007e235403e8845109a212497487d7113a120c24080f91aaa09a41848319065637e471b83010c225462134c8610cfa0d441238cbf0802064c6fc8c2d1d5e1b4408085191e7e159421d88950dd2048c37a93cd0e7e19044374193902e091c36980ff112a1eac13c8d2a81f31fec1a88247197e100407c8d8d009a54846fc86d3112a18fc32186411d8633b402b8011020a064c13486e90dd61e3c39e87410ad2226a134c6350a2503e6205840d26760c2418b89b880b7016c1348eaf103609da02dc67f0c5232fc1a884011aaa03e426088d51446016c6c68a251bf103e66aa867f0c5210b465f8351080203e46fc805b10364c5a02dc31901fe1b4c021841d048e21144268849102e22543eb805b113a34ac17986410f72048c37486eb031e0ed41119346903712cc749426984d212f45164269985a37e4369867f0c5210741a882470816288c6c68a371a3a24ec761863f04d217f4422881b26664b8c71b83432a0928de6678a2d8a563afa49dca23240a363213bca231b1a28946fc86d3020a24ec13b88d523fe347213bc67f0c5210741a88247108a4b9c44a863f1d86481468e807b1c6a09dc01f87aa944b19fc314842d083a0d441239521185a03e46aa8eaf007e01ec46a81010da221143d592e7112a09dc71a4a23881610343e1830913d30cb418b8d55137352346fc493b88161034301893b1d8618d46c687c306120c5c1808df8927711a467649378c16180c338457b8baa514a292c6d9060d0de65cb837929b106860d085250af524ce169936283eb08e40f440f18cfa128434c40eb81d607d407846c58f2e20ec41e88c7115e1b1438e48fd841a0f4247dc7950322163c6ad42f98dfe0dbc1b882f9075123a614c829d0e39023615c808d2ad921ee2ad85e285d718ac175478984da297236ac8fd11f600ba34ac177045a51fa335c4b9096e409231bc1050da9128e25184b509824aca251d269097649521e5c4b307950cbe5eb83dd175d0bc631486230c5a4af2176d36f097612cc80f42eb807a4c12174c2e9206a4a2c257903c85d34aa482784a325310ab630786070cd909ce30486010cd509c612892ee84df38b4629915484af0e341f386e1065d07c602886370869040e3c48d79081a23a408181f12a1200f41388d4304ae37ac735832d13722e1a12bc351081a0c5412b826f170d09c63c48d7903e200f4a84810311d20d44205840d291a37ac12b826f170e0c5c735426f848e0bac174826d04e624dc63e4257881a103c5ba82e916ed07c608188e90f12102c68780f901924c246f58dcd075a54147144103861223a43c48d79197a0d44200840d081e095c6f5827116ee2e740f88d0f01924c2408c8dcd075a0ecc1628e29067e07747058e6b159a0a4c31786d3044e09640dd87f30fc2205c3dd810305e107c618487891af207c499d8e6683e354242068271173a103c5bb82571bd60c2447487891af2102c3f987f525d24cac13780ff1a860ab46e68a8505763924733867710f618ac24093f92a7a1a5416483dd0e4607c2156c40d04e2095c6f588e90f1235e41a883ad1c520cfc7058293164909be3f987891af200f4a84840d04e224ec2078b7706a2091c3d5826f164909c612b8deb061223a43c48d7906a2103c175834f1c160ab4714833f1a86032473580412a1222443f98271126609b4496427186a2091c20787ab04e609c459042ad91d20bb417587891af2102c20783ad1b9a2a1498482bb1c92399c6878677084221ec315933b007a4fe43f987fb07ba09d45bd4257861223a43c48d7906a2091c205840d081e309c07c8e55007a108c4f48d43066a0ce4a6e8e0b1c521b3c3088e6b05260aec31782571b9a1fcc3fb889d144628941568b7a944b0f741c086e494470c242068b9d07b60f7456686e5026e53f453649e9861226e4206840b184e395408080f90f1235e410b8785081e0b6c16e8e5928f2151c5d289e9174526e6206840b184e395408080f90f1235e41a882170f0a103c4dc826d05b60b7472c94790a8e2e045bf89e99cce15441d249b9881a102c6138e5508461e246bc835101f200f4a848101048e103c12b87f30f5609cc59048e991d20d44205840f16f226461368b2691d3102c2068b9a8f131e2410d87770412103c16e86cd240a03dc16d48c5a40a03da052c03b0366029243dc40b150a4c2472484af1a1d12c6205840d066a0bfa1e5c42d11ae12d4258905283e70564206870522aa1e2c1b8839f079636f2053c5590f32199c1c2826d0146029c46281f327251d9e33f86988e975164a7f4733809a4b7a398c24900f61eaa37ec30904cd17962ea85d7034915c66ae85308a473a6c760846d19e513763178cb11e7d123e368851a891b131c02580b883ff50f412d41a58c961102030c1a500c107ee2d8946e83ef069c39b83d0818313249ab4019818200640fb81fb003203043b8859f292e08142f341fb8032) (ReplayFast.packedGroup 6 0x109c21582c115fa151410288f9029607e41aa8823106e0854214878109d208343bc8581121226ec4d38821123a088c26b48218c2e00b421485bf295a265c18189690ebb11e48e291a50652437a370c5b10b6a24622f4d5390ee2109c21594310a89135e601894283f3109c2158545040a54e43b88afd058223dc4bb855d12e617b49f593d10b6216cc4ba88e1122625bc4bc81f91285105644788350eb9095e606830904ae2bf45cd4257a762135c6068309005a109400d842903c2052412b891b0a9e24742d885b3047e17b448c892712421b84aba4257981a135c184801b03c200b40a4811907ae160c4a1838d0f36089c20a883b107e20843f38257183625f42a78c211826270a26bcc0d06120f5c2c1802d003610a421584d706e64ec408c81e10292250c49185e9107e1f9c9de8c1b130226bc4df45e990860954a1089c913a61e342f4497d885210ac9de8c1b12fa26bc4d64c2187ae160c3a785e90b4e24744dd8c1b844e06440de4c13885210ac4d785a907f5135e6068c13136a185c184802d060a0eec1d58425085210ac26b8c210a764a54825912b233a306c92e4c21884a109c2149273205e490c88b9193183701f4254803d0c621a04610933289af1094213842909ae306c317832323de400c8bf91e300fa35443408c21aa02211260dc425084e43fc8698fef2642445226bc425085210ac29d8c1b0646441488d8ff521ae18b42548d51108a4ba46da84d7223d306e212842b089a479a609cc0d084e10ac4a58c1318420c8c60d4c21884e10ac8e8853b2385306e8cf853b2341304e213842b21c614ec86e4b9ba76200b400d8b9a981b4ec40f08c0d18260ce42128c1b089a114c8d84c1b884e10948d784671ec9304e016801b02922bf44b24c0d981a0ce42a98b96981b303421384290856154c22691bb21ba46f47ff91c30c621b449e58d50981b1094213842b236614ec8d74c07a9420eda600c583084a10ac48c8993134214d41138191131204646d44ba384261e2a5cdc1e102912026318944285e70eb4179880927392dfe3188e3c96f30ca419390b68af34c542bc4b77884a109c52348fd85ea0dac1b4877911f92b8e212842909a1257e35286a312be2b8c4c64b758c8a565a42cc58510b11d76458875d0c852a96119949d0bc109d621384291549086e13a821a95ef0d8414745cd884e10ac2e685cf11fe2bdc4d14b1d884a10a467b4b0d9fd20a8c7fe479d961a27243ce89cc961b1e5c3cc89c6960b109421585309307154447747e393061f8c44449878ab2261a57ec42708562bde0ad854495db1f340754ae98f4a17a2571c6bb084e10a407184e89553083410281e8954b1abc2704aa188ba48f254cc237026e07a2536c32921c9297611b94a6947f47f4894831b245528ee51d8329043528ee51d90670626416a51dc3110656439a51cc2f50751029e37b80a688eb15643338474946f28dc7f8803f220128de01e8045203128b62788c22944b15740a783872961288e191831b246127a657b89e915da0fa461f49e987b62c724eac117261d26e69aa8a7a9323103c06d8093043d25ae5618ac70aba293a0afc15f0a8d25060ee954c9277128c82a84a31276410244dc4b3113524ee25184b32045226e250924890df15b42e2481b81b2034c24a4777875a340c15946e981b24d0a321c2290b1217822e1d0f7053e3e0a2b4c5c309a9159611995168a330564a1145138a2627c403989d48a2701c40378a5a89071c149ee44818c6a4dd213bc4c1097609dc8d8443b812a1a2c15e43a587560ff213bc4bb098609dc8e5852f210109de25d84c304ee14a48e54277874a12ec24d91c70202473c8e4816d04ee07c487043a589763d9a13cc7d5024109de19683a484eb0c5c194832d20f1086e10d8315064e46b210dd097061e421a104d3e901d503e634c88d1273902760c783e3037d016e02d8e37013a086c20583f90efe1ddc3a8409d813a347402d8e3703c6082204ec40f0902375c03d843b1b1a00f4764827904ea1fe43e2809d01ca102c10d805b1c6e09dc31587f526560b8435e80f90d2509d621d8d8d1d9209d476744819d9210ec6c6803d0c5609dc13c805b1c6e086c205840f1b863a1c1fc807d095e1ceca2d427980b638dc10d840b15c509d613a933a84ef102c207867f0cfa375c6e18e8684eb086c205840d13d1082610d840b00b60fdc71b405b8412355410d840b081a103c767832b08763634020862f00b6097c3f987f70ff62274764874319ca304c4b58c0d18023abc6168df901fe1b4c1d6827480b710ec6c682091aaa3b3c19583d700b6040c3bf87770e761d5424085291d5d082602d81030a5e102c10d840d291a37e4767831307ae1dfc3bb820904223afc3aa87451826306c1d683db1bae2ba498481ea84eb09d46eb421b86a2085c10d820904220c2413c8df9185a3abc13b8ebf090638dc2898d552a420cd46c68e1b1d9e0a4c3b5862f11821fec12c451384ee09e46fc8c2d023214ca241c2791bf230b413b83390a6509de13c8df9042e086c1048211081a120c71b8339066209da241cecf04f237e46168eaf0612016c081821704360824108840d1d921d0c2978d5509023634199827689031b44317804129d21baa13cc2791b1a10ee02d938f020509e613c8e370612102c207843b1bae370c15d93091d92))) (q (q (ReplayFast.packedGroup 6 0x4fec52189530c2e13bc82188df0136243a277c4ef0a0e2392321c9530c2f1a3c4ad461381ae568413845ed8d620b5c10385ec8c1b0e549ed460581c61aec13845e98a16204224ec1a70939178612093fc8bbf1e6c0774135802208f409a942f298e02a407b42fb85f60f522e6c799014516d61e883cd0d122fba215c23509ee1a8c2154581853a0a8c864456b859a0b722b3c1df011650721f9c3f303d115463ca8e05082513a652384d989d2136422f844d1f4514ee29d845b08da49e229dcfbf08a63ea2274c4d91f22114c7ca44d988b611b4233923889af404491281b52125127612982510e6e0f52227c0e301b20b6a215c79f1c1110a63e5883d082106563d08194884f21747454425a63252fa20dc7bb0fc206ea20ac7930bbd0e1613588fc86f31bdc1c0871886ab3e9481c924d095e409a160c22d2b0909d6276885884af3e6c7d4844f1fa107e61cb8810832f199c1c28a12832b34ecac640cb8b820fcc06541058f32240a065c7a328a902e61c7839b172d00b6354819680530e044084023872e540a00dc3ef290d00465bb8b050022135c01188268023004401694790052006c2d880b8805b008c4a58427020a38842d98553139a274c34780cb005a113494340b98b6a02e2082c1950046154c4a540cf87d223ea011c4270856151410295390ee24bcc2a84011a78600440118ae303f200442a6899680471094213842b04ae008c06784af020a407212bc4270856032c47a84a9209214ec81641f98022208c2a981958b622672082c53b202d033e2128427085210ac47340238982129c01140cb884a109c215925b0a764902016c425084e1194a454023884e10a421590290a7640ca008c35515fa004406786e1005a008c014801b020a032c36a4105820a06542df88ee832b15742df891c820b16fc49140cf884e54e4214842b0a8a08343bc85810356033c58e8afd005a008c014801b020a16c436a410583f216c411184272a721e04214842b0a8a0854274820d0ef2160420382050ee226744c9898d1342172c0c8878f0e4617b49f5899b11c6257c063933c819f16cc57e802d004600a400d80cf0b7a1b52067c5bd0197265c2ae899c8023109c1aa95390f0210a42158545042a13a410687790b0207e4203814b15fa0b0412b85830836109424d80cb019e1e740ca84150356088c2e28105139226fc4d589cd0a06190c23c8887146e21c40084105844606ac24d842908561604173841b084a15744dd89a7138e064423c84ef0d4628dc008887310f20f4452c87e907ae523c4b440cf8bd20d52065c42706aa54e42158545040a1dc4979825706aa0de421395390f0210a42158545042a13a410687790b0207e4203814b15fa160c20d8425082a088c06589c9137e26ac2768479146e0044438888704ea1782065c14b084a10a42ae89bb134e11e451b849d0322172c11184070836004443a887910b61fb4a2780c712c20b6447640118322092c45885670eca0414a6f84d910d2032c0678010882b092c20d842508522424485890511fe17343cc8229032213b423c8643146e221c43887bb0ace032c06781050f66537a1bcc415032b109ca9c8781085210ac2a2821509d208343bc858103f22bf42c18195121223bc485890511fe1e642e084ed08f22434391856b107e250c11a83810831065617381950aba135a0cac4272a721e04214842b0a8a0854274820d0ef2160457e82c10b06272449189bf135608bc2e0875d13a6221c4498871108206544c0894307a20fbc1bc45518aa2156c2af89c88aa32bf4484855912151056213842b0a8a08142f64355908655f213ac7a11285095e1aa882104ae246c2df898f0b6a26c42e089b70b06185c3028613084a1834215891912ca14d409c890112860f9c13a93e109da268a12bc82111c2095c20a802d004600a400d88f70b7e265c2a886d491ef260c48e4415882a153448e441582724ec212bc2571042238420a891111ee244c26b85511216274c09c823703ca066c47c8980923305149d849138aae153c48489cb027208dc0f2819b12fe23e61ee894291ef20842e0891091eb109c214842b11e923862d885b511c123d6949853b24e1238648c8823884a10a443b48219042154c47a4415882a208c25488e091eb20841aa957b1087109421485b110ee263a410c355136a23d442185b31042250a47ac84304ae105441188e10952167c2d985b1128606ac60048e7a48e14ec91b48e1884a109c215920d0a764822421c4d706aa209e2a6894a84eb109c2148275278a239a13ace5f04ea26ca411c4270856403c29d901290430fa44e944d78c2e1814309860d12a1105621384290856485429d921e86ab160c213842908560b04a9c854515fa1bbc3bc87810296083410a858109d223e40fc8355104e208c41b84d7137e26ac4108923128609544e985bd0b6626744e4847909da1052410c4270856151410a84292a721e0427489ab041a1de42c089bf15fa242c377814b03f20d54413888f040a1dc43ae92f313911d7611785bf0b8226744e984ed2981135e12b842708560b0457e95390a8a081447c821508521e04274820d0ef2160430b802d004600a400d88210aba241447f84d711de16fca5686d506061d7447a44d7884e10ac2a295390dde052c0fc8355104620dc11484d69043095c2f495390dde) (ReplayFast.packedGroup 6 0x161ca004153858a00841eb80c3129224e413681530df624fc9f3837d297220ea162c0d100420f5c162893f046a4f9c41f888f0bb2256c49e8275082a12742c3894c858b24fc1d585d901a209d401083d71856160c11c802112b60fe42c38591129a25140a2952a81a300841eb80c3076e16ec355893f129e251c11a93e70f421aa4068883f058a223c136893904ea395c2f1427584a6093c2418949129e186430386150c1e153c4ab40278c521a42010c36b00421c8401386ab076d009e1b580210c2a183401384950b5e1a8c0618945128e253413a93b5129d1a8e129825106d64edc49e460d80423af41b545a381b24baa010c90f00420dac2d193d50e41168e46f85a3127e183401081910b9608941b586a304a6093c38c8939090625240a886e08e33053c370cae911e1168e010836b0b462532351c0c3018a10243dd8837253e1e6c4aa45a38f4a168a306c60d07b624fa306c25304a20dac9db86e112f50b2e00c8df4858f160c3ac42c5a7ce4da4165418f8b7a5172010c02104a609441b593b70e3100864a7890f0452094c128836b276e24f40c780210c1a094c128836b276e24f412690db076a030c12790c1058a0b1c3518939127e1724061840904a6093c3d093e7107e20dc100872511311a8e35180c28c1b253c487822904a609441b593b7127a008412783b70c1a450c1da890f06d6030c127893f27ce20fc41b8835101e38744a380d90e421ba423b875d129a4b3c4a285930b4e455a3aec58911611836061860d04a6093c2418949127e24ac149829712aa153cacf460d8d4624e2010c25304a20dac9db80c30586093c49f894f12560b6c16e86e10f4244f4306826d106e24e44078483059200844b389468e93006471745518f4e4fba1dbc0c305860b6a1b5c36b076e030c161890f05b6030c161956105b90dae1db855101860b0c30c82530c0e1854127860f127e256c495890f127a253c3ca83dd046a4f9c41d88370fba203c39082db04720dac1a88e1d128e259c06c91530042120c49c838309fa23cc4a29189080b02cc51e40218042183c223436b901e030c1298021049e183c136893909060dac1648947088e259a1b5c01104a6093c061826d1272120c4a785c90c32181c30a860f058e1014377837106d6052c0ac837311e240dc89947258dde557a391c23725051836129824f082e104c9f3822d06e624bc3068906876f15440d5891512b61d24129824d127e24f44a7879513121c940c78595107e20dc41c87e7105622ac6a48723076d1d264ad85510356245406182c304a6093449f893d0f2a2624392883f106e20e43f3882b11560edc39082db27ae160c9de87238e92046418c834912691c8606182c305b91a763d394f68aa3256c1298251079a066c487855107d224fa2a8c0c30d3a1544351c26d12551a7634e89388aa3093c12690c104a6450c128913d079a066c1e78721093a0eac49f892b129a243c1be858f044e23ec2a88d9d007a0c5c317938115051a76129824f04a20f3c1e6877929ad190e0a8879307361bd446594b10e8a4f3a306c37d151225c2302c299219113be30c82530c0e1854127860f090613bc1cf8fba89df094c12784830c32181c30a860f15123eea061c0c3125509c60f3814507f1030e277894f0d3a190c127893104e2093449f80c3218e100a061c24f04a21ac416b80c30c0a183435193e7107e251c3e693a08c1b160c12782510d620b5c06187a10c1a083c39185830c32181c30a860f11e6256c2c3894d093a4fd449e80990f5d1c8e061860d041e186412986070c2a183c128940b127a23cc391941b01324fd2391c3d707b22a6449a46c39f7e448c14a916c8d3b24c413882d911bd190e498827105b213bc302864311d613c44724643926213bc302850b09ea26922d5d40b07ed10ae3d186cc84e313bc49885ab0e4610ac3b0894f07ae18543028027092a0b9406b82710d3a1b0c626875d03c6354c32146c392a624fc9f282350d8612ac26190308ec316ac4a2472389de24c43028723132a262c27b89988e4713bc49886050e4626a427689c48e4713bc498860518ed10ae126824f28da16ac498860505ca1c8c1b980d704e21dec3b984ef0cb21d4c3ae93770c86262c21589988ebb093412791588e47093412795b08bdb031c077442b885626122d5c2e50bda16ac4a989310eba13bc3028723128e24fc487895b129e13dc2ca93e48e4724c406b87228ebb0f5c35185ad21e516ae2f685ab1262035c138828d093a1dec3b9875707ee1c8e059823901ed17b649885ed01661a8c04c80270c2a181424c875d099a160c2de87228ebb02cc35180d704e2094c1268607049e183c12884cb0cde3c7c706875d051a0fdc1d186d528151d763bd87810c32094c015824f04a20ffc1fe8e0107aa14cc9cf95af0a4d17b649880270c2a181424c84d30b0616fc35184ef1262181472b893f27ca253a277c93109de17b406b82710ee64fba391c93f0e46247c4e788fb13791c8e3cf8723124a27040c88d5a8e47243c47d894c8d470f5c3518719927e1b8648783db12791b56129824f04a2083410792ba8bdb24c427785ed05c91a8e1298251079a0f3c107877b04e117b612782510d621e9c16b82070ec113be498824f04a225142f684ee8c2f2c347778eec8c273fe47f582951de913be309860529d6)) (q (ReplayFast.packedGroup 6 0x160c48f877d0eea160c1eb8755023e127c24d87870ba2174c20484c70a5a1b3406282df0676276c75342df86520b7a204c49f0936102471e8e6c8813127c24d832904fe39a416fc2590fee1fd444e932b0dd617e49c2427fa95e50ac404427d923a258c07d800c81fb1b3c3688d5d1b1503ee6cf811f093e160c3c3877d0eea17442e985d71b0e1d443668d9b145e1d0435f80b305bd003608f84b9001a33242378d86801b047c00680c599fa11bc756409f8ba217545b18ed2801b047c1b9800d1a3e11c4661400d823e0a5c604849f0936160c2e885d50416084c2e38007036a00f408c832d03ce344412e800d01fe03f43f987f90fee1ff43ea87c5113a09f413f8121013e1024062822b0c1a03ec5878e230dd9249e7548d70924b0c649a4492393de27ac2c389ec924319843328ac6923f1d144cf4669a62e010c334491d923e120448e491f828624762c1938f0a71246e70d8cf102d6355a48cc8090c6250aca5749159d12158c758491396be161c5ab49118b06390a486c90f1606161c57f449f893e17445e885831c86174c24f890c921f16242ca8c74921b2f3c2c38bd69217348470383151b3d15c62b88538897318843128d9e893f12e424f84b709563a0a24fce8d093e3a9a25cc5d30bae4db44858d2709723a9a485c4b709863462484c5bd2765241e1b78371073e0c12482c59108050a6e6ea829a92030f7496248ff98a638b247dc1d725f523e636986270e8619fc37588b725ce205c3bb442f8c5a12f43a087b5085d23de26492da83df069c39b8da707a210ec0f789ae91eb1e9cac943b987720dc2479c72d281123c62ab95248387163c0e148ef817224aa476c38f030523ae0328a2691cf1ad40f343f383360fca472d3e3264d238e449884126bd238613593ad0c9a049a46fd0fd0632436a466c0e1005d232e14192ba916316f43ac48ab846e08340f2887b815202bc1c747238b52067439142558a3a525c2d392fe838706449bd81c304a921e662984e529a921d6319804b2b890006000800d024521ce7e6926108c64aa20f9c21303e5216e3968752902b205446648538f360dac1c086f725b91d76043956a8e4f167c2f58205292d04d609481348e430d0c13340618f3208bc03984748023004403046db80224daa35ac01128c11ace00895aa8c3700448a74619802232d230ac0111b61183e00886b28c0f0044a63456f80225262098c011026113be00891a2893b004435a448780224b521c7c01125a50dde00892d6805f004401742c58022186a13ac6db0ade149a0dec7410bdd02e606182c305b609d405c837d127d034624385a2817302e416280e5037a24f401083d701860b0c303824f0c1e0b7449f80d110ea243c1138411107e20dc41a880f1c3a251c374837727be25144aa867128f2199c4a784fd22dd0dde00884770c32181c30a860f129a31fc39385b70eba253a0dec02107ae030c1f783f1093a243c4ad894d127e089c4c4858f019e36740c8883f106e1f9c41a880f037a500c70e803b10a50b1613a802107ae030c161893506ee0b7416d893f01a20fdc1ff890f093a089c4a68411107e223c9ea894f0f42240c2ac895484eb02e4129824f127213bc49a827510b62a24478838f0e420b1443c88de89df093c12989390906252443984ef12a921e60368f3c89df22d449f40b989de02e21b4cc4106d121ce30c86070c2a183c49c887311e521d601080d107f91b866fb8f348173030c1368253049a093c49c8483129209d454488f112aa02e42ab8b64858b03441fb802084eb00841eb80c305860dcc1d482dd05b624fc0ac895501a21e6c16283f7121e104c24e8227107e253444793d5129e09d42c4913a89df093c12980c304da24e424189490586183c43988f109de55544aa86ef0aae00844aa83d7049a093c78f86590df624fa277c24f04a6030c13689390906252443988f102a200841eb82c306e60b7416d893f12aa13bc11686e10dea0a749e0487384a6093c1cf8a8889df51e4277481f81fe1b4c40f485b81860b0c129824f0c1e094442d4869a17a3cec790485d851a10aa42dc3692aaa08343bc83d484e309c4268482389060e9a14dc3511b2a0a6c6b9421184222e8a162c253049e0e8c162882290b3181c30786709087310499341978dee065a41cc3d7147520ae117887a904f1cb4acc48239ca6008217dc19f05f5208601e888482af055c9d3448d81161232406c089292112c608584b0803300646a647ed803239423f4c01919cd1eee00c8e9e8f67006474c47af8032374a3d2c0191b091e7600c8d168ee70064752476580323a023b0c0191d211c9600c8eaa8e33006474a40df80220b0c06180de880f101c99e409f8076027a074c23301d10dee1bd896c8df70e6493f402d8a9a00b2370c39928491aa631592e48d470924406460d880e3b1a2d7c223142916b61bf8ca486d71e6ca9a42c58ef20dc2138c4d50b5a12620a9d13f052a3d52068c23901a200841eb815312b60b141b58945016624fc9f285830b0e253424e819d04e10dae0688153058a256c01083d70b224f9449f415382a60b16846894e82a708e4068802107ae054c4ad82c527ce24fa162c0c304a6093c241893904da0d4430c86070c2a183c41d883f106e1f7441a880f1c3a251c06c86e908ee13f41c1894511e64f7c8c4894d031a) (q (ReplayFast.packedGroup 6 0x1a6e2068159043919be471934488eb1e64119807108e9183611e80d70439086e10d88df20bd17de23190c28bcb0e7c9d545d78c6619c22eac3bb2621174e31894ae8ba3037c16b430d859a10ea0c2c30d0309171e031805f0439045e08b86df11b515c618c8edc8a9718ac12c4007800e23aa298c0072175149600389908a47001c52e408d800e0232277c0070a49133e003854a8973001c6db449f800e55ca23dc0071bbd11360038e2a888b001c9ca4439800e35fa200c0070db10d3e00394a68677001c27741d1800e0742185c00725f109fe00392f6820f001c0834279800e4bc210fc0070f150876003821e8223001ca2b81108143001c4758444801f003c00280a084332c544864213800e2a1421d868b012a094402584c726ae38ec7e3869b103653240d382392282528a105c26d0fd5060699d803d29f1047e30586030cdd03ee5c592c51725031611786f51cf5001e0038dfd0bca031473b4007823e001c29182190ba2175410580fb19ba14bc0c18aa281f710b422680fa8287132c713412789964c1a08fc47108b611b408f85e51ce1048e9dc837081f703ec08f85e519c2119c72340fb88ca133a04fc5bf07fd00360099362800f027c0038167023e17442ea8aa31be5001e04f800d000e048c08f8cd319fa0c8c3898b9701f604fc54540078246027c00682190416001c0a1818101f717442ea8aa319e1001e04f811f001a35d46cf80fb0fde341400381b52b860c9413c88be8247027c091847b023e12e4006821d043217442ea820b0426174c0c4885f15462aac5588e1b1b1e3b4c2c3832314ce32ca091c119024e09fc754820b043200340c08035013e047c10e85d10baa084c5518dfb1c3603fc18581230faa22fc76986d31c9d09fe1058219001a06042e885d515463ac2093c20b0432003408c8181013e047c2888127053a09fc19d820b043200340c0809f023e17442ea8e611546117473b433b8ba21754551891484ff003410c820b023206042e98a64830b0d3c31b409f801a087410c820b0426179404f8e1b1c1e114c70a409f84fe100422981850676046421c8583126e15c404f8d868803061419d827f087217946d78d7d052617442ea8b62830b09fc10585d1001a175410c8185154509fe21c85e51cee36e413f89110802363c7668d5706420104149800d0baa174cad387f30ff21ff43ea8b75069e37ec6f18eb1020214c40914401801a082c10c81850b06174410985d3240a079c2988a5484ff09fc19dc00d0f06086421c836f06761004a26427f823210e46dc85e51cee127c24d8d8f05263b4c191862f04fe027c72e4531843a08641058213123510e613585e5018a17dc738846d18d50036062800d04d6326421c811e8677160c19d4439801a160c5a1833b926e18cc2b840c58676116c062433b9d2e114c22b8cf084fb161c56040fd97222e4c2c38b98818b114c674400d801a09f406285e51cfd031613e80fd018a1dd43be85830ea2003424f849b0c5e0cec21c85e51a8e39f429687411ce639dc36885c70dc622dc45d92e910c24cac2988e6f0ac6123ea9e800f091d14c67918a4d1ba2544c68944398bca391a19dc27d001a0cec3a085e51cf90cee24f849b01fa18bca578849113a10b413e800d0b060b7c2988ea90bca37ba16fc62f062e3d6a13ec0fd018a027c13e8439083e160c29885710a223aa436782df0c8a37146d68da5008a0c5c21742df8c5e091424f849b05be52bc7348ded062e1bac45b88950cfa19fc7258f231b9d0b7e3178245108a212444a889d0dd60c5c19d867d0cfe0b7c7918dca8873247406280fd013e107c122849f0936160c6e48ee91cda191452b94af108a15c4367843884fb247406280fd013e107c122849f0936160c2b886cf04fa295c3a08dc91cda1914a5788450873225433e867f1a6d09f606280fd013e39a42268ecc813f09f404f8ecc84fb091431587750efa160c3a8827d083e174c2eb8741087236e46ab86450a5a3ac4368860d18da127c24d89151e46376433f88048c1b17442ea85d7194e34d464344398ba217542e984391942329c2c485db0ab62c4455381391a9d10e62e885d70a9a10e464a45c78ab217442ea8553194d03f6062800d123a35a46978d9f1b361d0407e8627093e126c3aa85c7048e1e1a062c00d123a127c24d80c51b3e35a46cd8627048e1d042e387ef0c1a36047308d7d0f0f107c32288048c1b367c3f782471b361e1c30647ef8da21b4c4938d8a8f0f19143aac5e51af9183621085c71b3e189c3f7889510ce22dc45c88dd1b163aa448545c78cfa19fc6c08f231ad90316062862b0c5e3ba2062c00d018a179473f827d9da6114c75640c5865a0104006849f093603143a0827d11ba17e433986bd0d221026a7388a885bf17542e98df11bc63a1213ec32d008253a2062cecd0bca39f404fc4531d4d003648e811f12c612e413e8297001a027c24f8041052e126c196825d0fee1fd444e932b05be03142fc86d106761d0437686610d210cee2ea85d31c06378c75d40c59ac6031216fc041052e0cb412e87f7113a1b4c52480c591ba3b32006c11f12c609f414b891d001a12e42c1877d0eea321406282df1c8a1d4458542df923a047c25c8963001a09f414b80c5190a160c3c3877d0eea17442eb875116161b347188e390e222c7a062cc8507ae) (ReplayFast.packedGroup 6 0x444477932710f631020d7cbd117022ccc5d28bd904162fa2088c8ef035e0e9c52a84df07fe0cc470082d911fe2bfc2bf81110ec649dc27494930c662d0c37f898a8ec7314ca618440822323bc1d38a5505b2036437489670d5e10ec6298afd131603d42648771022115fe1fe899d034e1cdc2d2843b0afd137e0d788ef0261044620688ff022106be26f83a7069a0ea4198833d067e0c2416c947911fe2a8c0d782d90dd2259c21d8c53133a2bf49ab95650c12111a26fc3a906620cf419f8309074e0b64a3c88ff154651e41a684df035f548c89092ab1f7a42ac8e4862f1dba00dc0d744df8472103447782d901b21ba44b3876318a629740e584df154d2c36538807316512c2ea91946d1e8d2c1651e8b0509a523fe47f8482960f28f41748b0588760f5237dca7317761bec5ea4b03852a459a57fd47915452bf61d38a3d18821d8c4c58779134103165518bc3177e2f1c0628a7095ef2f446158bba95e709ac1a880f5123a18644cc4ae388ba3cba563c24101ed2b0e37f8a14956316142c98ac0954f02a40578aa6955b0bd41e64a498b222922555cc4103052a9e2068487005e087408983708c37186c54bcc41277504c6059823926ce310451e80f708f604c24cbca3d132d2a560e5887b12392a361368e1c95170ffc1fe8a6785ea2612532c79b2a8929760098a47000d295e3948b6294ab18646204a4da6c6004c52385c69493165c5614a47a66e28f23aec75d147928ee24586e8899f133ca6282c494731e8c366877b0ea5112607a80f3123a4624708408d81122fbc046947d0c1201940ad8448946f40241d34a2f919e2dba516c7711a1116b613685ac944f18242244a1586de28e41b849ed841a0d7c4f64a13890e0e3c1d349f5867e0ea24f6c3a7047a26624f5d0c51e59276e02786068f0f1e1c1fe400d84c6215c2ff800c93ab11bc795445588aa115c79a49a9ab5e0ea2359c9a90d65272e4e5910f2242116c797496d9efe114c7c34367923a0f541b3896c93a702c4055838f0c320e9a4e7d49326c2022c24c80b311e626761ff83fd066226724e6d10f08b644824d1c9a3250211b47d649a388a6268a4e5d58708da114c79549c9988244d24e3c4df043d2716369912893871a2410f49c19f9a0a7c89749bf9f860a7c8934479a3e630ec2e6420b88f2082a221cb712aa22d52132c441088617fc132404d809a04fc42b49bd80e62a5c54a8811151926ee5518c5129aa120a4dbd12d054a3cc24dac28b051217fc6dd427584ea14d24d9c6490e0d26c6141802e92871e8c3a949279286249c19190b286db1bfc1b649af840e4d6a4d6c33f24f50c061dd83010c2235624d0c3ff13420ff24d5c091057d26564ca82fa9353011c0c3461b816202ac30d4615827618523aec0470eb904c6069813092cb25947bd49a793aa4c6a4d2c64b298904ce099802e9347115c7e6487390e6268c7cf845f1f85268e233846d24ad1ce6aab80be811b1ce404649a186620f524cfc59515e51b6e05486da85771a2415d499d8e6e4c0a1e1c49f017d0aee1e182ba8a83122c97544df8a82137c10e499b800e111a4ccc5c70511265e11c81e6932b1de41df837092ff1d344bf49938ef20efc1b6499187fa0a341fb498f815e25324c6c21513170dbc1b883310751183616180c3039602bc306428f90ae098c009828e930b0e7ca0f498386c2087a380c243074e0d7c10e457b8af61c04162498180923f1a4bfc74f043d25f6ac090a892f73f7c7f384a71fc125e61e081cb07f925de7ba91f908ba47c237fc7030dfe0b124bac2c30186103c15a83c1071e0872008c0110afd25ce15f8611060d1a1e343821e92e3362493b496f8c0235624b6c21f07aa1004383496987820fda39cc3c10439114636e8738889711444b48f7f08963df24b4c45708c64822306c40f071e18324b2d1ed08c647ea2a0c0650a81258e7b891d908ce47724b0cf4d2302118c8be495f846e07924adcaad0249255e4ab8f8b12b63e0a4abc9572436115c913495792ae256e22a846f1efd255e22e921692ab01dc66040b7810e02da147c5ff051d254e32a8af692a3021ca9b494f8a523e124a6c28f0d6a121c10e494ba9260afa4a4ca1d09e2286a4a3c20f040e07a24a2d4b3128a3ca42379108928b11842318f3483b307640e6821c9287249c831493f9e920ea249ec237231124e68f0832d2111114690b8f8308a2482a49ac38f0a4524c6692893101410be617c83a69263066cab24325864a43f248ec0f501e608721c9c393170e2e2c1c08b969237247448d492fa9122f92495c03b0faa1f14770492786420c94894491f8e8e1d1495b491daab613d45ec491baa52282248ac62f00823772488d34b03792436055802e921744849558317239123ae196923091c72e4c2788b8e91bf100418148b9a82e192433844f389e62c1a44bc89709e628b244bcc1f0a123072433c57710bd219636486b690bf1a1c24c40f98cfe03e2404c13f06891fbe63084188fd71fac64a84f514951fae2858de0830301f40c0448f8c4e19f421085630da2225c2fe885510ca123a011cb9915962e2c5c980231645044608885328f1710e41ff47878346067c01747838ab24eba3bec9f509ea142c5b045418a8251ea0b7d1e502de426a3bac47b2ac91d5628581948dc708e40c188ab03c6310236cc207284d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b420b0c2d900c6023401481110006029ca0988ef14aa4bf409586c9147a11ec1ff83f708721cbc1b285bd1609029e1cd92fd050d000e088808d0052018c16c800301660ffc2db8449274a0e6c97e8b648007018c01492fd011a0b649d28f4b0222126c1cd86c90d7a039430980a70e7617bc45088a725ce1f1400181ab07ee0eac21c8a830c92175c16c84d108762582053c029014e0446046802900c64bf409586c90cb20b640888299282619340098161149a291c3ba823907fe0fdc21c872f0dde1c141b28aff160e1bea14cc39b050f455457f8b64822300a403192fd011a0b649d287872b624e644b385f680c700a404688ef05b20a6411e857f05363c7c14380630c3605641b6842b0f025694088941f0b8e264417e8d2886db0ffc1fc813501aa148a143c57f1e3e0a6c11e88ef05b2193c526815928e617fc304860b0d5a1c0c143813506da1e2c691457f847a098442b8c41287d0a6601482990576029a031c2d905121944031842b07fe0fe40cd847a85330e6c014808d05b20a649c78261001a31045169001131616b214cc08d1e3e0a6c54f876307362382149c5ab07fd044611e80b303c204a4088412b86a2242414c8293198d029e477813107fd00a6053808d005219642bf8a5b047a2cdc594879b11de177443d8381164a05642f29473156a046409d812b044e181c20b80f70d3620fc04c818d297521ee3cd84131076231c38e836b0dde4c2c59245dd847a51e452b457f966e2ca43cd82d916420e64209883b106e231c40793ed165e526c592915506df09ac6298e1d12ce2cb21a1cb2f22aa2c92053c0290cb2023447782d906864e3c31993990ce22d0c4b386492b6217dc2ee839b0afe029c52a836e8aff1b2c9f740a78892029c2bf45f7a8f2548a1a1c08d11de0d0c2fb85dd073517de1a1808d11de1774a3c84491eee47d423191e886d343345e3837d17510d0e014808d05b20da41a185f710a705649d345f7a74a214c2fb8b44868748141a18a968bef56c47a585f709663d041498f2890a74e9432c8853240a1544ad88f4b09662df45dd8bd5173e117c3cd86f704da4b740514853a0022df45dd8bd5173e09b48a4914b08be214a1b4c029011a0b641cd8787081a0da4629864d149a259c12080f52a4640044de8f7486d30b6404680290f0e0e6c32c836922aa1544ad88f4b15fe12cc37d8bd50dea2f323c3c39b274a16b443d86350f0d0da6902833706d124261a88cd1052a35ca43dc39b0b5a40048ff8787ab623d2c2598551a1863dca014c551005202343c38a5b047a0564a6d4787811a154459b8b290abe0e64ad94551811a23bc43d87870bba4e3c1cd855111c31124467d0ef24020a8c7bb487b8052103404682d90f0e4e3c43d8f1f0736314c54f89670ec6548c4bb4787805202343c3887b90ba05642f28a2d15151e1e1cd8b6e8ec70b6412087a711c229321cdc39b178e0e5453e439b872e0e6c53846b5970638745ee464f9e3e0a6c14489990026291a30ac7a32645085e35a87868053023447794790052177446784492b6500a610b938f28f2023416c89b51e3e2ccc5948b3716562c9427e8028889330f49d494b6842f023410b86af145e08f40ab87290c9e376a10bc08d11de28bc11e8157274e4e6c0c38217188218546ed9557089116b65be8bbb17aa2e7c2d68a728ebb31049d3472ba866097a2eec157047a4e9c0c38c4101561852064c29f05263d12053c0a7019115fe5e18b8116662e945f9826d10a5029e05385dd09e22ef45ee95891741040e1a888e081934b14867408d8afe023406483f708161cbc08182bb1212111207dcb9317222b2c2c480fa8d9b2f1c56f8bed0f421624a3342bb8f463894366411181ee276c26a4103857602342bf80c9074605641fb872f081608f4a3c87a305b2040c222844d0e0a0d743388be50c661d442c18af7022213a44988b068dd3034c06a856e82070aec046857f01920e8c0ac83f7081608f4a3c87a306e60b643669323145a1ab40c18a4d25c21d7458580a1125d032647782bb047a0cfc064818313a63102064c0c9011a0aec395828d067e0e7ca49833d061208f4a3c87a30e76040c9a8872d13da533c5f24103a9ca1d3449b823d043e533c4d940c991de023415d872b067e524c11e86e912ce4e6406493510e5a040c51d84d5016223b2081d3572219032604682bb0e56259c9cc86e901b20a3419f9493067a0c2411e94790f461d342de8d610192016c4e340c997ca462408180c908be360c75184c10f851cae42e808c8dc738443b142bb8afe51e4529808d0f461cec1b988ef05b20ea41d38309051a0cfc19e8331081a23fc3668aff0cb21b8c3bc872b0e9a0aec396887b12ce27b451884cd139e1352518c3a70c6629545a1898a93db548c24890ab22424aa4952910b251521ee629864b2a62111a371c751043e160c37780c5278234cc5f9457f811a082e1fa820b0751137e5c981951715082e47784df03ba071c09a817d26ce11ea088c40b047a1ba44b3910d1b26297422381a70c124d5a046c111047a082c70088ef030631044e98111047a082c70083fd0816060c62083ff28f2533c5f282d913da085470b8373011a402c7138e3b0dd22c2a046c3fd081617144ce8bef011a524c93b40a7832a2e745e38b29014e2dea26fc23d03061b8c43d8a308417) (ReplayFast.packedGroup 6 0x8b420c883b1002231c0328b8102762fd45f9857f00e6526c1f383dd07160a9c5d28b93176602bc1c240658576000c19d8481045a106441d87dd047200b447782d909da065406c896709fa314c3258065029610fc1d38705154e43aa032c0d90472111c6a58065069e0cba0f9c395032905de0ca8bf2805b51e40f982d916f629c40bb8bc324760994568837917922f1c3cc8615005a2ef21bcc22f05b22dec00183d70f264c7c1f583e3005a222c5c58bad177a1f744b3838318a623f45ce426583e62f0c0bb83790d562ef41cd8bc709e209921bcc1f314e22f0c117923b161a0b645bd817700062f243c9802d177a259c6298bc70f12190c5ce9155177d00b611784f1005a20ac5df88870b8e0dea132c66723f107cea3c817700060f5c16c839b067609940f983790c2a17740bc8bf3170234fc56d879b0f120f945d28b930e0a55a21bcc1f306760e6c00183d702f210ea0f9c26514a60cec1cd817700060b6415d858103e61064699883b106e231c4078379073605dc16c896718a6432c78f426586760e6c0bb800307ae099435585dd0b6e05e60bc8d328bbb29e453a84f103290996132833b073605dc00182bb090208b420c883b0fba052c27685b797e601cc3338f7889db0f5c1b7cd33032a160c1b7414b845a08e400182d901b2259c62991552266052c0a7834f2aa62eaa132c33b0736000c1eb843b04ca34cc2c184ed12ce0dba276c17707360cec90082d918a62d420f9c405072a1604276855500e607ca1b7c36f2a4515fe5fa807307ce1e541ee869517262ecc08c801a89030f5c53c857f1a66066c2c194cb0b6d03165df8a71178608bc5e3855d05b22dec89d80c511162ef44368967086e4f320bcc583090103165388bbf02a22f0c1178bc70aba0e6c89d80c51116221c3ee880f02f20a7470e45c784d609b48aa8b9c89031e8c215877b0ead0de6137848106f22e145ef8a8d17550de61f4874506f22b322dbca7f0b2229ca240cb83175209b435a441597260f9456d4265832a10ea0bbd47904ca2f1c3338a7100e60cec1d3840d07520dcc5e18799045e4afc5df870502ca05dc2db8ad082ef2f0c5e3837300060f5c4778177029a16aa0bbc239123a12040f5414d80e608bc3338799257e06340ce8bc10b0e105475b888b110e1bc43ee8801118e21c4a58817705521c6c9bd814d1a0e22422dbc5ab0b5b0b645bd8a71178e000c2d783e3110e2eb44078a1504d6314c70e8967177916ae42e8bc88aff29fc1ee8a6e84cb0cec13282d90afd1606a548bf48aff0e9c1d48e2d11fe314c1998440871729e41c58bf489db2b5c1f48be684cb51e41324481815e310451e80f703ca11ec069812f028200ba057c0a9015e0734509891c85771e6c3ca8bfa84cb2bfc1b9843b032a34cc2c18fa715fe0e9c00183d711de0b64629844125c2099435782bb1882295455480490e7110ee57f82d917e62e0453c8be108761e6c11686f5083220ec41b886d118e203c9e688e9086e38744b38bd888af08e4098814500360cba220d3870b0245d414a912c88772fcc53c8be10f3608b40a887de83e747cc41d87dd1a661e8434a81f329610e2e1f383e90f2a0f745c98adb0d2a0e2c5d9440594fe0fa4528438b823252aa1bdc80f1c390dbe20294ca86a30f9c1f28ae0850f2fd41f38b9283e705440db8ad6827710341a8826d1749000e0018b37050e018c0018b2927ce1e84aa8883f09fa13c44478b2b165a03646a592cf156a240c598408d9f0e48bc2379222800707cc1b7800310a60da2001c1f306de023409d800305b23dc48748295228e055ca09436f83e6000c16c839b1ee202344b1938f273243a414a9147274a38b457f91dc827708f497e92df118a04ec36c4367a4524044260920a86870d0c1b390fb053e3e2a1b3c2a1054a3c9a1a1d1df21d20a8c7b841f380060b640468367011a1b2c364834300060dbc1cf92fd02b2103411e947910a22f9471681f3134a364c050436f811a0d0c11e836f240a1204555436f87460d0c001823d28f221441b6cbe5027e533a1a1c00305b202341a1836798a62d0c319844a86870cec0469493000621441d483a711de481431a8c410dfe28da19dd47908910236001808d1c1a4e3cad6402380462e5a17ec04b0996254215dc3a9145a28da14cc4b309764032095c4410237046c4b6846d08ae486208dcf832446116c90b408d80060b64629895680531ca45f24003811a00a40018b29164604ac59b879b071a104c41d8837118e203c08d828705321964051871d164a1bbca0b4299811a000c0958b37050e2ca40148b23071a1e6c2098837101e046c14c8b25053728b4a0b429996520e343cd84131076231c37b937316722ba4599923f032a0a6415d8b2a853313b42c98b2d0d562ad2143d47902c31564599412b8052000c5918b29011a296c116838b082220ec41b880f02362cdc3cd811106f622d41a1411b85b20dbc59041118aba018a07dc55b00c751e45994003811a23bc00180630eba029e11e80ab0d65018e001808d0052018c97e812b0d961b24477875d152a0ffc1fb956508721cbc32480f3047a4e6c0c3872906760d9a001c0630d921964014808d11de0b641cd81110006029c0b0809915e602cc0c683ff07ee16dc21c81a714a61bbc3828aff01f6046c9e086cd17e5046e5df8a710236)) (q (ReplayFast.packedGroup 6 0x1a1a254cb5b0a122d62249ca9b153a13c4557448186260ca4870447ba44a40fc0d990ac88eb07dc60741c58d1252440e282be88af1dec14689a088772c242798b16884f248458d86671589105630784e687a30bd41e8840d8ef228521e4c79b079110164dc8bf687c322f44038da287b308140f242139b8e084a1e4c39911e10ebe0ac890687370c4c47c4391815218321c5c50b08e90e263158766870b164c487437d804222aa114c229263d0dee264856686f30cdc1dd86030c0230dc15f410384d6040a193c3270652423a1bbc32f178d0bb61769261209e12d49544375873645421b7c39f282d0db629a85390b52149a1b5c92721150d4626884990677169426a42d992324942137cb97004615645c9426d84da09bc1f383e915cd0b2616482d9071a0e0c5ae42d9969e0e4462342c9967e0e0c60a42bb980a1a4a143d52715f109d61cc8abc84df305c1f58af484db2c6462a83e51849044e089821c84cb008430341f582b652243c284ce83df07bc5a483e907b62d320f7cac915762af20e2c3c9069106061bb854682f312bc0c0415782ae3bf42538f0882af13042548fb6826b09d429c411187ce2ce207ec57b043d01965cc8065171503ee1f08cf881a70fc40a540c586a255045e440afa2a643dc14a8f8280c716045e1406197ca24bc3bc857a80b70e441c18bc6805b024c24940298e863f12001c00307ae00a4594802d00c6016c59c8061081a0f5c477813b018a2c8c0cd84da80c700a4594800307ae296c0318b3900c200a45948063167216ec59980af26be2cda057c02900c62ce42dd8b33165208b400183d7107e223c59b811102f1018e016802916520b6400183d707ce0fa41ee8b23156a2c9c11c819b05ea16d4a56402d8052018c0148003165200b402d8b3907ae01840148003165200b402d8b39164a0b6459083d70d562cb41bc8b2307b20dd459391f3181607bc41f8b2b084e2cc202dc23d07ae23bc1f383e907ba2c8c55a8b27026e102c0cd88ab06f900b6014802d00b64f5459c405b80522ca400183e92ac22ad2016c029164a296c0a78b2906fe08b400183d7166647cc41f8837101e00b402d8061956a0f6c0a58b2680b70b640148b2100061aac59682c91ace0aac1d7955c805b00a45998b2514b62ca41bf802900062ca459c83e9156a0f9c59191f3107e223c3d088ef01f620ac69984fd0b06115a014d47905b2000c016802900c22f0c5e38799015e034c3d18b8b07220f5c477805b01fa04d432c86c902ae2b4411483df175a1cbc21c87570dde160c7094157818a4e7c0e28a3c826b00b416c802900c202bc07e8159178e2e2c1c8823d0006199c900818325c244b4220830f06b2474a07ecbc717160e445bd8b9d074609b40ab82892299034e5e38b8b07222dec11e83d711de2f241f083eb08162b440cd80c5173a0e8c4cc826d229903160ac847b123a04d44af40af805201845e1802d00060f5c0578bc901fa19645e3879911de031456881f51116231c0698159073e4e9a0fac22902f30b1c89d413b82b2179207ec0290b5602be0148bc3178e1e64030802d00060f5c47782d9018a2b44114931f07c6222c5d688c70cce02bc5df80d3073e09ba069cbc706d2028c5ce40af978e199c37a871d06e60da417a880880c300a45e18559178d00a600180290d9602bc07e838300c204ec39780d317260f645d9413b87060f5c3ab85831a66170420a40fd815e00a43648659005a08f400183d705b2524c030813b0d5604dc976836906de2e045f98ba501fa2f6209dc3d703ea034c1b48397275e0bd464940d39a66160c09d40af805a000c1eb80af17ca056c993841501a6250c397878281a70cec20a40af805a08f41b6402980060f5c030802904ca0e0c0578179082902be132838300520184016823d00060f5c16c86ab015e05e4206815917260f645d98c190336302c1a7932908f6548c0698c1128d9099642e806083eb34fc56d8bf30872089c1cb879b0cce1bbc93a40fd84da0dac40a8e1c80530184016823d05b22f940ad871f10ba00a4a6783a3025a23fc382930f11b6241c2958d530871018601680030576099407e858106a20cbc11a8023072e1064699883b118e199c1b5871b0e3a1d143778ae1175626141ed806081fb00b400183d706f60e0c09c872301fa34cc14340fd87ae160c07e81f503360f821c1c389072e2e5a1bec91d29550dee016800307ae0de647780c484cb000c132858106771564197cadf07d22fea153c3db176d099601681af97ca05360ad9326818b08f409b88ab030502be355800307ae0b64057817907120df45c340af87ae2e4c1ec8bb3181607bca9181ae80cb0fa4565406185ea2ee2016d479005a196400183d705b201945388b7b178608bc0578bc9161a0e6c5e387990f124afc5ce8bbf0eb238b42de8437177613f403040af80ca2f0c53880af15a2165491d8379074e031438281650b5902be1cd8065161a2f0c91d82390f2629c411782d916f600b432c8bc7029a1e2495f8b9d177e10340b2847b1b263494716406580060f5c032839b015e0cec09d85831a6634fc0a5c72f128504ee1eb8758815f019400183d723d5019600180650b021014039855b0f420e5434a8d33032a06dc27884fd15c22b4c56a93df15b101961cd8239005a196400183d711de0b6419d82bb0902) (ReplayFast.packedGroup 6 0x1a4c0ea880108ca11c47ca480183aa49542338fc0850f55dc14347e39fb20a548bd47dfa1f643e438890fc8f5b3e84237926a887b10f471640dd81ba23323c5cfc5052a45ca3c4d2b524b211a47e246e9988208f407b86e903051106551844087730ee41d14787a5a2379a3c2c17d0439120624091a683ab11b422f846b1f3907260ea81c904391e0e881915d052a3e523bac62f27ee097a3b1c41d0846493a362c63f03fd121e243837085831b1416046ff85463e0a091c6ff02451d7698783a281fb1dc407e47579f32457c14a910681fb1de43c080fc8aeb04542ba47399e7244dc14e90d089031204ac1430f8e720c3c1898a6c861f475c18791308e7348c48d4831721f10e36a5192d10d09016e02d838c8e6b0bd45338779079d1cce6b093428e53282404d8ada8e3f1e8c2bd438d96522cdc1c68b228143001c10e80a101ba00ba38ed3410bdd1c6e136850b0d751c0e27e850114111bee2f7934b0a951bc664b87f48ddf02d4056838e8ddb127ca4146e7821612e2088cb2302222ca236ccb33032a2ca2366c67f08491aee4f08a1113c91ad698489c31ab11ace599850b13e118565008195141117de33f8d908b5b023c24b454f8a0213f44fb43dd969e2d7ca5283dc89b32b4404d8a0084fb165413e415f860e309c0af44258c5652f412f43939f0612cc7be41898c56244412d4187a55240f426192a4814f50cc12d402389b2153c01182db084a000c12080d703122cdca9785ad0e6a4e6c0c3869b014e2cbc451813f0aa60e4c3d645ad966e0dd452d855f240106260118425048213649c7854f1e3e16b40c38189014e14642ff88a28b5b153c26c938f0c2a3c7c011842509e61514294946e884b0b6c2a78425004513662d689af2736008c11f869b09b20da61b4920689b3153c5b740a7935e23bc01180a709b116b62a7837516dd15be3328bf68a9f008c33980030f4e54b428992f306ea3ddc7ba820509e62694338863308be3dca26cd52d158e0b92212c04d05c90e0e16d838181ae2b1a181c10f06050b2600186728537423417240c985ca0b6c026c7a72829008e011804d0bee0b949d3815902b62ccc59b8b3516522c9459783810a9e4e5a011c5f7030e04e4001804d00460f5c5998b3713e22ca42ac84248047032400180230bee01349cd8b3313e22ad428582c881930b6c16680230bee0a6c064434396662cdc59485592aa10b2600189f1125a24a435e8a9f0ace0f4c3d18b270fc62ce2137c6af0006555ca4140238ce617dc0c389af009a4e6c364802305b60b5c5a1863304520a0c1378d8909d109be00183b70d924c3c71694d50a5615bcaab93f307962caa114cb430c66074696884e880471a0c00186bd0bee061c399804d019222e4964941722aa2a243bc8b630f5a15444a185ad045223f401140c9800601345998b3713e22ca459285590a160e048fa40618c96266a026c5f7030e01340308615019217dc0c381d117ca14b42a241d180c2185416d80c905aa17dc0c381d102b24b249d382e517ca4c6c382871f027e348c21c826f07fe03141a141d18192018496885f7030e04fc1c98a8e819317dc0308383030d01862fb81870e660b6c161806116860b3431981d101921eb44e09405053e3f3c7ab8f0306464e0a064c5f7030e19cc16e8061168618cc0e880c90c9a14640c482370d921b2c5f2931b134e1c14987813f097211142958439132613541e5826f018a0b244b141d18bee01843268519168618cc16e81870ce6000c4d781d1011621e427440c98bee01843268519031208dc5a18633030e1ccc33980030d6a4b4426c40618bee061c39980c900c245545f24551867238fa030c6730d9217dc16e81870e66216406486cb29261544319939900c115462fb81870e6656c406486b3072615421c1c04d1e3d016e1c1805b17151ad616d82c301920b34a258edf06d23ddc90191f523062a0480346b3ab6a17de22486b306ea3ddc2fb8615271e30a2114c929166624b44f88ab516722c9c44482288d6719cc22480030a260dd47bb43e18ac60f82356c4e701c2504a355c0b1121903260648b648d2b077405e46858d761a12349cc570d263f2c2308f988d2711bc231925e8c2b233c4db82a10c291a1e798845d22211a1607182d68d070b3416d466b899a022c42f455188be154232ac2db05ca035c16b464f811202fa2f8c08b0999051e37685f10dcd04ce0a381328c8747e47ba82a321d9186e19491da8c2b0a7c7e5427981e609e22eec2d10d09032606485dc8c27163c520460f81ae0b6a306cd890a8b4c3c96885430a8a1954a11460585860b6a2fbc513166e000ca978673240117962ad8c248bbb181479845ad944643e418f91308b0324e487443e3821e0c120f7c1ef13d216b433183e2881f12d490943e38b0230e41f18c5885bb103c16dc2dd05b5171e52f8bbe8b772a1427245b798b6318c54988b5188516d60da892a8b5b07bc4f4866315dd0f2e46b83cb0cd6499c25d902087bb0f745a545ab938a43822d2d259062e46c22b3c56705c90b7600182dc843720e410d458195de2be22bfcc0f09c915ee0018567a82a0b6a1ecc20d07b1076e0ed81cf0439151e27e8b6c8227075c0e5821c821f043c08944f389e651d453e44f38aa6157c53b44f192f625f425784c1213113b6267849089b71b1c98844cf8d06))) (q (q (ReplayFast.packedGroup 6 0x6541cb8ade8927124c56d41fb83f62b6c36a8493156a07cc56846d583f6156c56d453f8da603fc4ad41fd82a2155489941fb95be07f40fd8add00061a744ef850115a507ee28684ff13be07ec56941fd8a7e07f44ef453f8abe000c56e866115a20b061cc82c083fb2b44077c22b00de157c3cd839903fa03ba249c53f0a16124a350c3730045124e00189de8283050410f447ba92211ea15ec0030256101415e84928d13301c4c446878c5e203a32dc65b0dc91a0696c80ea8bd7167c28e87270bd61de4a834531843e0d74298465386323b8a307c36105150e461c8926d249642848dc918f08421a041d686a08c0f314c37145fb977a13dc5e24279825609e224ac60109290af62ae93be81b32ed406c8d3e84cb013c2bb41418d120af2097c23903d604bc0a082648be7116c238926e8b770df47b391cd08d246c22bfc769281d15de31984348ae742bc95a832d224914fe2848adc886714fc219456f86fa46c22a3d26908de495a29fc4fd09fe2fc2219cbd10a122f4a0bbc177178d043eaa18bc480a710cc02940d989ee043a06ac0d501b2289c40d423d959e08f468a453787c60dc2249c12b0006124a290d233245a11c47c444b199962f22254c1b3204905d65dd817517a111662fd85f30d31115e77982771ed910ee29f86530dae1c1a205c1c70f0909960f082650391055e0ab8520878f151c254421181260f1c10843df8b760e321edc74f27b10f1e2bb8496821f2ef456a83db17610246048810f078e25ca1e9c2d513050f0e91386ff21ed0ef61788391872249ac31392688723187c310926c818b189c34c932d262d01960628064871f0754a7084e886fb0df47b584611ec50df62378463236d0c3e7e28f2f062e3d9a095c12b00060c2e33981d4860716f429b418d8006063213fc45704a354bc2b7402d8ae600b211ecbad07be2b4210ec62d0f690636875887c825704ac011413d831a04f20c1c2dd043904ae0958251027208f40c1837d07220b6a089c2dd02250946421812a83771894310861f2271063622c86d508b6183a09ec837027a0f4c896413d8d0e0c5c7b4845d237d04b616e83c282570c0c297825100421ba404c813d025a181ca37813f04ce14b408c823d000638ec1c7830f096209fc0c681bb0eb203143ae82db0616139487b9221244a48749159229048a123c31d812a83771d64a3783730006031416d922309ca10ec6258227288206ea1c7c30304a200843748e3b0a5e51bc09f80030eb20b6c27288970afd0c3e181825100421ba471d852f0eb2026409e812d0c0e51bc09f82670a5a046411e800309020c3c16e827f031a0c2e1b9875d05b613944348c4b0f3e1e5441c4251860614bc096813d027e08f470083f704a2102c12983bd0c0e0c2a128c25101e60e3a434cc4b28ca10ea128c6e9147a0944a05457f86e615fc5c9840317151b56a858fd88c1f444c94483172381116622c84710d0e3d9418b8fae87a70c5c8e9438f85ba0b6c1fb827f03460e8c36a83ff07ee354c4ba819f13620b5a07bc60f01ed0c0e1c78021047a272402588ed0156389c1c789c907a64e3c11e8021009623b404480ab030650649cf869b29ca000c21a85ff0c061464181821b079a2c8c5ca8b8d17123834434866509fe0eb48e643d3a71e08f4010804b11da0224055818328324e7c1a4823d0d364c1c0aa80030bfe180c28c830711120f4a22bd52f166d0e3e00188b9047a060c9cf88c51392012c22b88cd015622ac1c748cd80064c1c2ff85190ca9231611e82511392012c04488ec8d0f1a1c23884591e5516760da859c917308f4a0c939f0d360e8a3bfc77f0ea522ae12786548bbb52d42ee48a382b2060a444c77b0ca9221e59c8595166521ee5988b330b0e2ce2207c99f15f50a6614c840e90e312cc784440f881e405229bc5370aea1332433c39b1ea1217e7ed84bd1fa9217625e84a7214914867cf8f93095e3be20c0c0250a42060242ccff3208a0cb47f142ff85fe237a403cf8303663bfa291c523074d190e20e841f246d03a606380e8870b29243218ac884330e1410c8b011632162c58946438b262dc220ac643054a3f041508f2e854b0a9414f9124811f023c20a448f8956123a1c2c385100d214e049886690a308e44c7481f849e25320c9c31903251a8618c881e8d3f1a7c35088948bbb2fd45f4858f15b5160677f82a3208115fe5cc8acb0b2a2e4a23dc5dd043d0c9e680954c837306e423d432594e2065453c431f81362caa18ec57f0d090b862e882e086370c9c18d831d064a417a18ec31f063a419a193c581064e43d4195905c8c37186c51f831f064643da38bd3c7028d0c86ac783212b21186e51f861b21d90c8638a871725690c6e190831b0646425a26bc4d716f254cc8324807aaf2201a288ca1f13c6285c1ed89ee88d711ac0464287850e2e5a235c46b08da3e2a0ccc199012d135e84a88eb21f103862728c5301c1070e28881c2837306e426b48399952153465b4837986a3f3a415c8db0c162cea40ac1b3208116962d2910285ff102c17f42d985b244822a0c02f01ba1502407d3f704b1103617a840d079d1b8e24186e28f131e243d6c7ad08c2118c7ec4809a13642bc2348f14900f31ec2c68cae837306dc0dc8fe28d2700e40218f0c89c71c4437240e189c6138407095a483cb083c10381e483ab) (ReplayFast.packedGroup 6 0x49843a19262890b189c316921288b3406c0d9920a87db089c60140c5817e17e40624125836600ec07f86d3075a35ac09242bb8c5a03fc3698d6e84ef1b4c99240e790124364404846f1171003e4b791fe800b0d0400290b51e3611b485840058682225c18488f90e8609dc0078005017f189c37593c911a90016007800506823f8c2318eea801f0d040078005271e3f7a007c341001e4e3c789400f84ee0aec1a0889711f21d0c313833306120fb49c7909b01ce12ec05f80950dd612ec45b88bf11761f14995800f08b21a642fa8cc083ef303c0fb8a8487db0d04199938f20f509de0028341112e23e43a1862706660c242fc86d31fba09dc34c88a7114a212c44e814711aa41ec8418711210a4e64787845b20f90aee0028341112e23e43a1862706664e3c27882bb0bf21b4c34c8fdd20fe41ec453803f1096517a15dc341000a4e3c278889711f21d0c31383090dd622fc45d884b26561a6433e8fe111aa426205fd07b096e41b2002d50d240a00140248341112e23e43a1862706660c2424282bb09421ba412586d30cb602244c091ff017e000c30081ab1ab20eac33a83ed167225745fc88330d1a197232dc6d30e86189c184865f213241b444f83ad094a1a8c45088b70cb6204a32fc4a7073641ba15dc485057600141a0889711f21d0c19983090eee1d9c25b865e8ecf41ac837876720d91dde024833323fe25445eb860114b23562242c33d116212123b3c6d30e86189c40c8bfe8cbf0d041998903210912de3a186270cfe1d9c45084a5a5ce205c25240f9875a03e2242c49b000a0d0444b88f90e860cf41998485096e42bc84f846311e112de1a0889711f21d0c1998309096e1b4c48144b78c4e1a64452889d12ba256440286e50cbe2ce2242c6770cfa19fc85390a320de1afc0448bef1ab22fe4001941525821212252c6d30eed0aee15d80052a1a133215dc33d000a0d0447c950d0eb2225c3a184a517ad00160458341112e23e43a1862706660c2415d849b0992131c25b89030da60e6c37588b711764cac2f784590d321afc2fa9071215a001484d4903a0f6118484044b786820ccc4818341112e23e43a1862706121b4c1cd86eb116e22ec99584590d3217d490290b920ee427c002c42f000a330215dc8f90682225c19e833308ea0aec25b839b1207481484244b7a40a41da15dc333067a11d447c8341112e0aec35f9081073641c215dc333067a11d447c8341112e0c2415d950d210241ec2318f0e85771d0c31386d307361bac15d88b7117619dc430932b26ae17bc2b08d1b20e615b483a84b720e10aee31382bb0dd511d634584751ab123e619e83411e224e3c47c909091fb551c44a48f988c6424a478c3411e311a263449063006a3cba475c4cb25b512ae25584c309764ad447590af11db14bc95648eb8976130c24d88ed254e23ac474c62711d123b69568529254523ae0f891248957126c25581f11fed226e82884b7208112ae82084b720a212ac82b88eb1fca226c44848eba08212dc297905091af001412f489b8c56233c82644ab8a52411a250c89b094e128492a889b09424a9c44d84a109564ad446b862b0a5e14a485792a311d3233c44848e781124d4a148c34d052112ae44d84a109564ab2470c0ff0da62aca46bc89b0942129c46b925485e70cac07f86d305e5235e44d84a111ae449246fc101065634c467248d7893607c244dd28d113612dc94d88d70a5e429a46bd2970942226c24d88d703e2447246bc0410942226c25b929b253a0cb4313825f119e14a494848cf8fee22743fc8041065a1b446a087be90d3108c434474f85ba1d3a0c0c0170301206e3c0881a8e6b017c49946438842190a13cc2dd04f1103639a840c90a3093c42846db84721b6a271c62109c51bb616e86ec8dc3296c09589f088ab00f4212431f83f60c7c4f8408f892e023c24843eb8dc20fac22a89d487d72b8c88743e587d62d545a083e515912336a348ce28c1318241a848c5918a53d40018bf0918b000c2848bda91733c642308f128d1300dc0208f148c632f0c5fa86891765188e31891250c46440a318c6250c624952288c5110a162baa455c5bf128d225e78e90b708da42ca444ca2913ae286445a8a2090fb2f442858a028c2716543094869849653c242ec59116fd0b5e17282db0d620b5a421c1b71073010c0929391266520de16782da8b0b16145b8858b16b116162c289128f6b066c11b83ef15321324a55477b82560ea2307c62d0dd512a625490a0837306e40fd436785b61ed415a82f50f021decaa7429985320d9a14dc12b0535040e3bc87710206183a40dc77106ba0bfa2a1c50b0a85203e3cd839724e9150e3cc855900e231ca279cbe515d213ca07ec0fd0a851ed60128015056a17423c2c33306b20a3a3bfc1b303f504860db812084bb18bc01b8323053e0972193cf6f0efe473a13cc279064d1dfe23691d68e9f26b40ee817f02fa1bb21f5c74f07d60fa459e474f956e0f9c55e47278ee20ee20e4c75903924b0c3bf4707875253b41d340a78c56029a37fc3b7002e007ca8d88e6894b129442e909d09564262374d07f094e41ea371d4ff28b21d9a36bc7b91e3507ae0f3833f03d51b5630185ff197114de1a78536892704ac17241fb83f6294409582e50daa124c56f46d583f654b4528449395b6124c2ac8ad1156a)) (q (ReplayFast.packedGroup 6 0x10d2013d38f0d45003e00280a501fe002419e833306120dcc0f88125001e3e3c66b8cd5090a3df401382ab00f23bdc23a83911f0206ac02440798086107436980ff098202fc46a866910721cfc39e88451092088c0d68817113a15c432994ef029e50e437b882f106220b441282010eda0d5c03c86790325009e00481f1067a003c7be81251f1e00140218309014a1b4c217841d090a335466b80ff04960dcc7a7867f004e4c5c3348839108a2124423822325ce205c44a889d265615c432986eb29de053c1da83b30e7e055c0df8731266238d4066869f080d055e37c87e50fc2209444c864106ad009e092833d001e00240f88392801f049400481f1000a029400781571f42108419e800500120294092800f02ae0c240f88fa101fe0ccc0138629107101262538838804f055c18481b31e1606ac7af83ad01fe07c40138fa100920ef20abc1f106121b4c313874310ce010c217892507360aec30781ab1eb23bc445f80491096517c6d98f52801f049400481f1000a029407f833d06820c2400780270e86055c492845703da07ea0abc1ab07223c12013cfa11faa217c3148842801f049400481f1000a029407f8309001e3e8431480271e1606cc1784027801207c49028788801f049405283090da6189c3a1800f116e1baa007c125001207c405280050612205c43086530756003c0ab8ef917fa009c7cb41578e861b4c30780bf11764cac5ff8efd181e0df42b0930d1e01049600481f1014a001419e8fdb1f1a3e7c0928f5d08b224943dc87450f9e1f4c7e9881710c2212432993170756003c0ab8c0f06fa15849868fc8824b3f6c002800903e23e7c052833d1f1a0c241d681250ca63c2440e80490faa1ee40d581b71fa60bcc6d98fb688b306ac0d983911e11009e1be8157004e3e4a22bc7430c4e02940048005067a0ccc184839b1ea2481423a85fc884312cc7e243bd92a236cc1e68fb9094e2eba1c8c0490c9d0bc62608838857700ec0d9853e814b0ccc1c8833d1ec20bc405283270012001418481f11ec6481415d439180120ccc0f8839108c611b48da4391866600240f891c908ce46c21bec56d181d0bc619991d506660bc49c791b885e30ccc2338f6c85771d0c77984570189029619980a5271e15ba07cc00903e20752052c42d06fa4734216846906fa3d9a051c16d006a238204ecf89098a3e02013c67d00fa4e14a2c80a48013009c004809d271e3e8204ec009004e027419e834101464964a86954903f5028e237862d004e00249c7926a80134e3c3748005001200d407c80a30c42009c04e833306121d0c15d853f23610aee004846f014508761d58a84801303e405180270c5a001419e8333271e3df47ca8f630e861afc10e88a1102e194c1d583ad2a1e3b9401380a30c4203e49c7833d1efa1d0c7ca86bf06120ccc002862d013a002410e88a10b063d8c369824b013213242a38f930c7e108427c421d893617ba004cf630da603fc3a1849b09aa13347cd808b11ba14fc1cd88b711760024a87932b2b76330207cd38f0146009c92b846f1f3d028e013862d01464e3c93440a3804e18b4051938f1f39028e00280350c4e0274316833d06660c240519227239a1d0c29f40a3800a00d43138027013a18b419e83330612028c29f8743271e4842051c46d23a5009e04e862d0936001419980f9262e21343eb87b901460ccc00280f9013a126c98b884d0fae1ee40138f6d08ce4752013c21d000a03e424d9317108e4cac424889d0c5a0bc418487430dd6051c2fc8661004d087600280f9013a126c98b884d0fae1ee419e83331ec2119c8d440f98c5a10b43c4409d8c5a4e3c3c4821d06e60c241a08333067a0014316938f01f20e4404c83bd09360274051cf6b08c6473204ed3171092227442687d7108a205c07f86d30ae2194c15d94ef0cd2183c91a8f8b0f1e088c0b68741014634f404e421d86120ccc19e8005271e03e424d845908c23e0c7e28f671f861d0c98b86d3043911669c7846901f10e461c8846108d2201a1c8cf1708c6205491342bf8e861b4c3758767117503e631687890c5a0ccc2b780050d321ba40db862d06660d0415f80f924ce49a42549163099221e4920863d0d060e4207cc6990dd20afc00281b70c5a0ef424d874308b2499481191610992492407c86832319116637487430da618b41de849b061211642fa867488b31a643748743000a06dc12586d3057e151c19e864308de1162321c0050dd206dc31683bd0936190c264846f24a5190e3ad86910842190c43c915a8eb719f444f868322b51a4612588048a8f18b41de849b1f363e547cf8f9d1df23d0426486bf0e8621e47c98f910c8619f431e8546857f1b4c1258005036e18b41de849b057e3e6c7ca8f9f1f3a3be426486bf0e8618fc7c984210cfa151e44a88a10d210afe3168547000a06dc31683bd09360cf43a1877724ca408c264924901f2463404491ff0c020afc1d5875a8eef1d0c369824b036e126c31f846f08b2494c2649245084219f44024767a65617ba374c62d0d470cf4ad646998c5a001419e81b32b5917f612589250a7e1b4c00480350dd63e7c7c98f9d113a0e6c33e8f510bfa18fc3418f408ceb1bac45d932b2709197e1ef82da8c5b18b432ec635271515262a48aa28cb73e1c7e787431f9918b69c784e889e308c437b880e896f) (q (ReplayFast.packedGroup 6 0xbfe17f8365073515568fe91e5285243b22a9c12b074d026e04d8a0c8a8f026c4fd453f9136415211fc5b109a507b61d483a3047e228a0dcc1ed037114f6a0c82d68a6f0224ab84531804a02242e8451b8c5e18ac95b4517828a0fd408e450f8a564c3c1c741b18e120a9a06ac17d02fe060a019c0d503623ca40198fec8117000c47b80f90116333429c450d8996239a280cbc50006280227ccbd30006280a27ac79b0f2e2f12277c12b00062ccc52d8b37166a08bc0a744ed98a61944273437786ee156403141a1834215e20dec1bd0e121c3433d8679054d097631783230e2a53cc12e44e183da3c140fd409b813607ea267c6852add12fe18e82cd071912e600f944a83a71a5c01141c7838e074c0c144b1808a1a4a021c04300824c02256c23f299d00ee2cf803a8953056ca24445d845e154c3cc85e3111621b49e687dd0dea504422e940e893f36fc48a412182421d1438b445b88b6222427a85b688b714042758a33143628ac4ec8a351192279a077cb5d14c203bc5a743bf8b0a2d5c22d8b6a8737087c1df8312868315849ab40f9809603e2180c8750c664e6418042f380460b2417983410c662d0c025839b093e0b6a179c3410ce648143199307009619c416d86cb00061934179849f015a051445581c505ad129e3a09224893f340497d85d087370fbc17286cb067e18cc338949305e635641cd449d8c662d0a1cdc33105b64e3416b9419074d0e4e34e8672868318cc4324301ab92138215cc74b2661093e315807c82bb0eec6ac80890602184415c83051a520e6c00b815d067a23ea06ac03f0072011477640bb898e012c04580670cae093c71d80bb072603d406a8340845708c41158a70890b4abc3a192b088ff144c6f4447d8b3e51da140c645050111ee194862f0da21dac2b188b7118221843fd88d70a3511d6340856488b716445b4445388b63bfc2298efa88b711b422d902a88c30cc441144598c5624543a086f088af14bc3a8444d806e56a2210c041084111167e287411f8510be4918613148a16245254421922a1fe43ea87f310c20cb426e930d0b1e4c4a20ec9a32551106e894826724b1102e179867085730b3c15c4333803e0cca1c9c0f30725101e09c82d195524c9a165c2c3018612720b4c2d126fd006600c8168854f0064456407980f2142c2868bf0836b0ef41d340958ede1e8c7204083941204ac53c407d806e0a5412d403b8bd61dc43b782a6803301f401d879d0ee61c9404a87ed0096132c0da87610a2e218c4308855116e14bc00c8ce50e92239c0f187af010638ec3b241b580fa025429487ec812b1fa4233871880fb1c943b986270f6601f43f684bd2b4621fc424933300721fa203ec7b30ee61c9401d879d00fa4c1c31987bb0e3211c43f4407d8936131c23e876480771c943b9841b0ec210843d9874108161fb4203841d0f4a1d0420587ed0dfa01f43b28741098617242ce887f114a544c3d780950d16220445f81b50076189c46e853f0bf20b2c9c28cd90e91107620d8761083a220c43f88810ff6229445f933b1042544c11683090e921ebc2ea82ca88431c943b9871908421fb423387e88843106c29487608837106c3f684210f661c64297801911d24e3c3d24421898635ea20dc03f09824df203ec07d0b9e172c256847f0835107626195a28837172c2e484ad0b35102e2e585c91c6612fc35c44078a5a0062200c62f119d065e0cb8bc2869f0d3c1cd422d8e820b7a0feca9f26a104a611b812b02521bfa076c23101d90546116815103fa15543ec87dd10d620ec3af853c86fb087c396837c87a70eec1e942278eb20fdc397875082d707ec1138225140105a60b4816b08350b7616e853681fb0b7407e43e385ba11ea097c2dd025d0f4e16e853081230b7404843bd85ba0f4a1d9c2dd0dcd076616e81d881430b74050439b85ba0f8a030c2dd00c1076e16e81da87270b7436d439185ba133a1bec2dd09d90d5e16e897e86ab0b74380434985ba21421a2c2dd12790d0616e881e867b0b7448e400785ba001a199c2dd09dd0c4e16e84b886230b7424f42f385ba1132178c2dd08890afe16e8400820f0b74083421f85ba087a15dc50f2aa10aae3d385a1168d0a9ea4b851d0af909de4a4850b143908069e881fa836f07ec0d9c2a7096106b61888313112d064e16e833f106e055c1d183a9081625a434d415782fe0ea20a7c9870cc214242bf41418c4a1b12062c32b09821d0c0624125800a099a08ec349000a0d12081c6af29461ab207cc4c72b6d028e78880a32125033616e8d39059a00740818140817f052c4a540a588721ad2051c46d212901e6a288a0a80a3013c0864049807a18ac3714035800a0982013c715028d003e36f8cc480134bf4002c00903e221cc07c8635014a00d4369824b000a189c00786bd004e22dc45f884b271e012420e93170d1a23f2013c309014a009c01a862704ed003e1848005014a003c01a8627004e1d0c05180f9271e0afc90282ec80930c2400280a5001e00d431380270e86028c07c92050c4e407c3a182ba806b012401a938f24c500d60288049004e00140078035014a002419e8333061205b423881f124d6481407f9027036604743e787d125ce1f04a7d919103ee49341aa86a680a301249c7926c8093003c23384632555009e19e8009004e1974225863500a2) (ReplayFast.packedGroup 6 0x2d0c31986c9292600c400189ab00665114016403383e6040c272838d1b121c14108402d805a07ec5018bcb17aa2cac5e88225018e150a018c01f0c9a000c39d93b529262d0c39a86330196234c0e98031014a00cc11b8183009215a496380e114062f2c5ea8b2b0a1a2f42024c49b258e21da019c6330c6a18740d580030d7a1a84019851300923b640e080c10e064cfa060c0c104be3ca438e8f3681831fe43fa87d5265617bc7b68f9f0dae3f6a052c1c7039101264b289611dea40040248f248063044c0ec8758803f1b2401187a3014a087c018801f000603043ac880d0e9e14f2060c0310f46029410f872d087224dca49801f02860d5c274864b01b6030493e40dba746068c295836f01b5029600f800327660d4c0a181e3011613a416d8edf09ca3492018c01f0062050c01184e90c9602941a983a701161c1493e40a5814a023a06dc15f0239023e325800305b6133c16b40318f46000c3a893b30eb2203401182d7131a0e9a00fc02300060edc49b87a30d7a1ceca4980db003e216c3ac817504ca15dc31981f1273214a44e58031011e03f4279841d05d206620bac00301b61e8c00f885b0eb2524c274843702ea21dc5018b2b17aa0e2c2d98bd082eb303c2d682d6803f036c36481f50b4e1b243d180db03ea1d34205863306ae160c1eb949306e624dc11e801f0e0a0e9ca9682db063a1244a91887702e9007e29a8527003e0e3a11ec6c90f461d34205863306ae1924a49833f0a5613a43ae815724fa358403041f580060edc49b87a30aca1d449d9872d03ea14e41cc833f077107d6a4982650aee18cc9cc8533002e149c0fa89a881b7000c3d194630c66102c39785bd09a62a14396939929260b6c16b94a301b612620d1d3110771066631584d7081217ba0b0c4fd1209025e00e80251056254c1b98161012e036c16d41618256134c2c1816109020b945c584032a5a2e4a0b0c01d07fe0584171409782560074012882b012e068c0cc823c85c70b8ca0995a5085508f61fb823d090240442a38b8c87330cd41d9408d88d602320a0d0f71f06454c913803700ae0502125c245049643821c3d25522ba38647ca4279835e05f413c438595860e9a1bfc5f31f610c4e88c82a325190b1e97a92a6857714248c2414f976a34fc0a793ae852708f439780648383144c0e0428986262a44012949105ad09562228fbe847f51dc339408d9f06489c238808c80bf0a2402f84ec844706bc5a9402d879600b443b41f398a6040a0e1c17f048506de5c58b9713f617a45c9410f836e2ab4032410583520cf2067cef910e24cfa03cc07905262f8a03cc2c7019e04145f8855b00f22f145f886a1032a23346a5843280f304145f8855b00f22cd40f98bc4820b4fec067c1fb044604145fc8bc5021e070c5d3837f047e2fc40678254847f165415d40cf931220fc41a80cf0b1e3674a018099057611dc2578bf1047e2f4a0e1cbf7020a2fe40fd8bc5131220fc44785af07322fc401d930f03862faa12ac03b17d504160828a4317e104165fb83bf03f609545d38105112621049af8bc4820b1574082943717d509561c3825517d616241c243bf83f6059c3828ba717ee0e1c5e283ed10761f744638a4317e210143378a2508de17321c2c2bb17890b1e2498a7a857734cc2ec855b14f604ac03c840285272f142498a7b116a2fda13acceb0d060a4c1fb82e5078a1b2c1de83a28417449c7f990d5224644a471a88d12a25058616a835682531f8c39c406f80de051409481610416008a0b0c2c7028904a60378583028a04a43ac83f502770ea4011412980de051416d82e50d621e8c24d8583027208dc09483f302c2145c15f813b060d05861a4806e828b05140b08274828b0514172908d00dd09d603793fb028a01bc24d8583077e27e45b8850516aa09d435082bb14d6156c5b842bb84661e84ace427596e21c8c1eb8443095215345b3414580de126c2c180030bc20efc0ce827516e22dcc2818b71025629ac2ad8145088509d62f081618b222cca0a2c23907ae07a40a2811080df160c0b0838528de05841c2858300de2b242c58275158101be0b083850b2e163427889f90b062cdca8f8b551db601bc5354275aa3e293c2b0856d13ba2cdc2ab827508fa2b1213ac68f0a0e4aa2037c06f079105860b08a43166505862c185d90b262ac43968161149e08bc59b896b0f324d4456285030fb6222c42788c704ea109c15d845d293612f455f8ab908e61474aca42bb911a22bc2b741618b26160c558812b13ba2cdc3968161057515be21386c115890aee3ac935107ae2b1415d8abc82c305842c1951e8adb2afc01d8ac089e32dac01d8b6688f3012c29b80b707a905f6095817f02fa1bb21a4c13911c909ce17e83491341048e1398122835f051409c83a8832f0e7c1b9829b0256059c0d7856d0ade065c2788a09141a11e44fe44f18eaa2fcc2788ba4832f28045ce8197178d12a60ce84a8835f0a6c0d7456f8256059c2b6866702ee2fcc2858a0c8adb1b64599850b0dc106b60d68319014515969d984388a631ac42e8426184c2001401140a58f460292286c0c70466150a1c8c62b266104de09b87b484230e44108444d802a14c21a4c04b0a190606022844c8123083c048402b8056060215ec5d905790a5e054834882830a5c0a0412f825e3b9a048c2030121))))) (q (q (q (ReplayFast.packedGroup 6 0x1ff4140834d074e0e8c179810d1ece0cc4048895f01c1043607f86d312aa1eaa02bd3990c6619b41728fab0c92035c3bd82f300ad03f61ac83331675029e0538fc4819b000c0e982d305e6044c13a40a7865a3d546f48cff01f23ec2040d19905463d5203fc6c90d960e6a03ac0751e2901f6294912280eb418c14a906880af04ac6208ac70a91010e2e191da808326fc8fd4027a0c6447c46f9120803344a47e2829f23f9003633f801880171e2c20d400985b60024881800d24aa3e5415180370c46002c8c582c3059a457431f805703fd003600491031f2a00dc92b92590016462c33986bd0d921b2c013800d22ba008c02b82db058601049058193213624543f987fd102e09ec1a683a3074e0cc48d88653003e065c1d240418c5e1d0c0ff85f5014d0036005800c804f3e54005918b0012440c14f8783019a4792005d25700163e5200cc6d329c61294a23400b8086010433f8009220618ac726803700fa406c07e91e5053e096c3f987f925ce1ef4159800b00ee01fc04080272416077466681fb01ca006403a402781fa47940049103006e18ac14f825b0fee2274013925881fb01f480d8009220600dc021867f0c56032490580fd06120cd412f91b124b212943f940fda4b2010c03e901b0192482c0d780470012440c01b80410cfe221419487f30fea4b9c252932b056646c49c28077021a126c095941c81930cfc13c407d8012440c01b80410c562a0c97387f300fa096c99d915d053e0c248f28ceb0b49015600180788087426c020867f0012440c92c88910fe64b9c30282ae8083002488183ab023e01048f2804300aa493c6138119069a00248819259213622443fb882923ca0c8c064814b0739032692c80fd23c90156004910324b2426c064889080874964004910300824794191811f075619fc31582451c9a042c021948d184e0c1c19c87630d9e482c1d8874302be152c34387f30fea4cac02a881282bf002408c9102808701048f280092206010c08cc29f1f29010e1a68042804f1d0c8f2925924a200248818323004d010e004910324b201048f283230a961fdc4148f9524a21c540b9839c8083047c021901b00820cd413c4041a4b2047c1d580092206426c448804102be1fcc40b800902321e0a0afc0092206309c9278cbb1185010684d9259023e010c1d58041249e309c59b834d0012440c92c88910fea4cac33f811f0756010c020924f26220cc490588130f2e0ec43f98817184e04648ae8f950ffa39340af94950c821bcc15340418012440c44887f7113a1fe43ea832d008218ac672842126261efc9058a6506622e2a0afc0092206496444887f3102e1ff408c915d15ca3e5208fc009220646c408f909b008218ac18a825f0fea4cac3fb889d0fe6205c021901b075a482c1d592590da623742b89253069a078c0af91e507fa1cec1c4849b0aa602f20afc373068e0fda08fc0092206047c01b8f94823f010c80d83ad241607741d5800922060ff41fb873b06120cfc8f292590da61dd407ec71524a1015634f815e808749641d58009220603f484d80432362042c02a833510360c14a4686dd069a0d648ae8f95049e1fcc3fe8ae524aa0bc408f4055808646c407e909b0012440c01e83ab0cfe18ac72691e50646097c9c187f70fea2274995805524160ec43a188130d4a051c0afc70b0e1e1c4c1534055a3ca042c004910306720c14367925104ba3e52021c0fd213601ec0049103007a0eac33f862b048a0c5c13483b50da6097c9c1920b0fe61fd43fd82c3102e4caca899253008647940af8763249e1fc443481850c6e18ec02a829122b9010e0f08009220618ac12f87f7113a393419f83fb24a21cec27180430dca1a943cb81b082bf0024881831701fa426c01e862b04be1fd499595130a56494a0a5c16f24a103f60049103065a18149c140c988024942004c00900450036341918a80130014004877b05c9002601192591f2a4b8484d800924aa00348ae8471053a00141b9800316460cac0648f46801b008c00282630bfe215c00992e1213649647ca800924aa495c1b9826120361a0c59d800d231646c402680fd035a36ac26f4119869a0d642b891b0803305c400c40fd81fa0b6c00482c3070e1ffc71a40fd823202643c291b1063203fc3698d2d0756001416d8009051e0fe41fb82d506c210ac1ab899705c9032600480c881c33e0c78a877f1dfd036e8a98ffb22e241a48b48bfd22e5032e7988fcd22f23c0a060c231046a2822052c5c7178d019e21d821e808718ac3954033800a0ea2018c04320c100b69658fc2803f007c326873503a600c4001802d017a22c400f8003006200b476f94130f4602f45a186330066012604584e4806723cc2de866b0ea100b600f8b430c66518c0168183044200cc3ac87a306a61d4c00f8b430c661b240188049020602941be887680932d0c319863504d6000c32c92d100ce012414c82930a1e42fa024ca0317aa2cac5dd80710d421e6c3f74033803e2d0c31986c9006200b4019800307ee01241ab83cb014a4b4411f8243073e008a052c0030206280c5e58bd516562eeca888071018e0e5c2ef4049803e1e8c16d877904520ef401140338f461cbc21c80d302961a0c1ea836509720bfa016c7a3003e2d0c31986c90062000c101804902960f0401992f30059012610187a3003e) (ReplayFast.packedGroup 6 0x56e204dcbbb17aa07e45e840158d62005404d842b145a2a7c05080c906860dcc02d836907ae559c82c40a18016000421684a308ca0bb204dc0150936000c005809b085a0994000806f063e02842e0802306e603265948b3302c22ce2050c1b9165250b4599409b90ee126ca4983cb1ac2002c00a8003013616a42d6849129464cfc04885128137126c04d80c9063d005624d800b002a000c2168001211a0c7a00ac04d09361ac400183b70016002443b83cb0982524c6b0859f092e303c24880d3002a009475094a300b64cfc32681d31b1202848fd851302ae12b2069c659014d032626c81f90e51029e184862d0192029c00440c9a9260024001851300460e7c0e880c901aa134406983df150a0b5ca66835081a7000c28980d3026e07ec001816b08ce036c0388b29164a2cdc76d958881b7000c35e8a0f0a022834ac589fc81ab280c0388b2a8193002400584c110e502fe2898f82814f4cfc028c7c31e5d013e2fb9071233603148c3400b9dfe002c233903c801740f4822901b00161c44820939908a5002e821800b1fc6411400080a71fe6245442c903d0fee2274200903b2036051c3a08529207d002e822901b271e002c80880bf200a40f438a80510002410c313804f1fe502fe028901b0002002c8218627202202fc7f9832904b21fdc44e8f3f0a5a40ea05fcaf12035029e9c7901a812f095c94284691541024e19b8eb480bf528c02f4091846e0d140304081885a062a03fc2b507c501f61848f791fae3c1c7da800502f23cd203dc56122ee09f42c48ac880ef000c15640758f3e13d45e340598cc2199459b4057966e157c531405180a2002c02b801d094e48aa02bc01d245101462978008809f0ca4648401d923e1212006c3930aed002e004800100161274006852d0a8a25c2006c00d0a5a1514297951f16c500364fa802280170004004800d001600743888b36803b002c2388fc480171c8400592b31d3a4ad4892804f239a0ce4296801d2546032436890411d1e1fdc3fa889d265612ac29792ad13a206f446c404fa5664494317831704b21fdc44e822d11d9007695a91f9064239e2007c61f224d003695580090002013c0118515001a092c296800b254e45ac8e491212552242c310863f0a5e4a8421186d3254a1d0424782df09ba4a2c45b803d10c2225481e8d1b0cee131c1a0400d867e14b4005804f02164a9c8b5912125424aa431082470c7e2cdc006852f0292250495281ab207a061c3a0848f007a4a2c3718d0d232d003631f8247255214b4950812b02723ef401b852f254a123c945848d030e19840c4400b803a008a000c0090002008c006800b001e007619f8633009e1dec1d48139003a042c40d855100fe1adc170401d867e0ea409c83b90ee21de422b83fe80170004004800b001f1274006400b800200240068023024a013c8ac80af1f56003c0058743003a015c0d7805109022a1c2bb83930bc9007600e80578a5e1d6200ec00f00460494057813900c9003e09f8023066a00340108633001e0e9c29785e728ee0814091400f8046049419a8fab074e120c551400d85b6008c092946d001a0f0c064833f0d0602e4169800f06be0a0c0e383a9024a013c0bf80d5020e00bc0498096801f008c092800d07860cfc1d1400d80460494a36804f001a042c19a800f26e20d6436a88db1056523402b82c70c16184400e8435051614bc9a794a309320fac70f853b08f60dfa006c023024a015c1eb848100b23cbc7e08fc31ece1894035800d1ea901ae341946c80b3049402b83d7090251b402c9125256647349c487f300d61a0c040406b8cfe129202cc12500ae0f5c240946d054606ec89390e10b561d0c34190d50cfe129445088b71026198c3724057a2524ad41518fc480533f0c0148f82800300249c78000804f18ac12f400180460b6c004805700023cbc9cc89cc80033cbc34482c328da0b3486a800100b2009c88f83091bca1b54983849b0996131c89183e12231016686a8249224e418c7f98e3500f6202c013911f084604043db8059221e4dc46f240278612045c6f24001a8da0b3486a824905aa449c8318689058601d40138ff31c6a01ec4058001223e14a410540018faa3cbc21181010f6e01ac0004027a1aa449c892861f004e126c2639119117a4b9c45093792671009e89282c700ee43dc797906302da449c89480270e22048403e4077a24e23ac17280bd01f2448ca038a9f085650343c8911880eb000c128912480af1a2416d82c30012015ca3682cd01020174315867f00ea024409580a7054602fc12f93830fe6160497388bd056201dc18940bf86120c541d083592399029e0538309062a0e841ac8f66814f0b34161825f1bd21fcc97388bd05623ec403bc077098e02eca518495260d024603a946d059a0b0c053868900ba51b4166808105860a8c2b9862b04be4e0c3f9858125ce03e445e831280eb3c5415190ae80bb4ffc959405780120b6c24e915900ea0b0c02b800300ba054c0488295014d02468b9832d19fe4e0c8b280f91ff50176161849d00ae000c36586b100ea1a24167805d1e8645cc19688910ff21f5404880db228a03fc5348faa812345cc8ac80af01221d0c1798089017e2e6206dc2bf06620eec14483d2812306e429480da80bb4e6428d8245052a3f147d1832d1122107c322805d0fe6)) (q (ReplayFast.packedGroup 6 0x4401f8003141e002c04c8bc90f42100c552837300b6031c1a58bdf03be09ba00ac0090b0600441eb93e5003a00fc00186bd05b62f2428080150f26026447b8aa509ca031c5de4009803a002400b800f000601c45074009802e00b41b980090eb2002c04c8003141e03ac3e5883d05b62f2411891f300521042004c02d06e6002c04c801700060f5c0048a0f179203ac11884288013007c004402d807e003c000800b002e10b4001804d006e01141b580bd005a2f5c1fa8b8c809b00fc00780170eb2186c5cc8bc91bfe29fc1ca8f74808b00fc0078001085a00dc1b5849b00a100de0018ccd0be21a5200bc255002e17640078001007e000c01b837300fd00de00c80410e8251ac8fb40178012003c3658003002e111400840178a26059c5a380710105003e01f82db002a026400189f1165208c459b879b0d42106441f87cd01d6144c59b86a12a5a0202004c00f00064acc01f82db002a013400b84a101f23f040048467006e1a8436c403785b6003c00192b3002e128401f80151f8203e4004804d054a01fa00bc04f0022003c956803f05b6005404c86b10856449495986bd008a0dcc2018b291776005c00084c9006e3664946404f85b61ac4215804d007e0054161800f224a2a7c027805723320b3402e8b331672221c43d8b2b10ba07eca8e84c70011017601f946c80af003c01f912525661af41c888a70d52212c2e98000808b0b6c007803f224a4acc51686bd23f2016c1b483750612505c16691990cfe1b3476a80450001013e00792b30942003c95980030b06130c25e853f01f2002200ec01f0e3d004600180110f46007c2b3401185b61a84008803f002a013c5e18057211a2f2400e80030b6202f202bcb2900021af428086cb007e005404c800f0006423405e81fb09364d74401805701d60aa43e4936502f650a47e2405780da4d64538404f802200fc00a80990006013c02b8b3317ea00043ca807f0125015e365803f002a02640018057000210b484680bd03f605ac24d8411107e1f9c9ae817b037e35142aa819113fe281c39b85a1055606d436140578d9600fc00a8099000627c459c82310f2a105c41f935d0401013e0278b33211a3b6a027c04f00530f5c01f80150132000c02b908d00522fd202bc1fb065e0fb41f4883f15da283a027c0110d96000c0388a09141e0fa41004011807e005404c800f00062a7c9569415009a1e345f98bc316662824060839701da1064063883f17b21f3427280eb11ee1324acd9227017a0b34a52953e801f000c35e8659153e00fc02782db0d620054a0a804d085602643c6800f0022015c02e8bc31666282406084190546082202ec40300d5015e150805b06d23b6caa59058802f140402e8bc88023003c32c82db0d6210ac02780170d7a1d1c59c8001008a12f438e400f8022196416d94150f1a00fc00a80990d6210ac02682c3009e000c35e809b012a027c1518dc10282015c0a287f5059a0024995800e813f00447c1409b97e62f0c59983970546024a04ad3e500d72ca42808bc905460176075823325b250ea008c65905b650543c6803f002a0264358842b009a013c00b8a9f00060f5c008800900ae0a8c150805d11ee024c0358fbe81272f0c5048209082501ae35e806b178e14045e4847504661d042ca85870aba02940fd8bc1095229c2035c4652aa10176027865905b60134358842b07ae000c54f803f002a0044004805705420a8ca0a878d0132005c35e84e500d601742c184bd099a2eec27c85ed179501ae5e18a090bda2f6202ed3e50a0203a45de405796522ccc59c885d27c900461eb842d009603e4475800100222ca4599887b27c9003e32c8a39009e005c01f800f153e000c35e80570722123426383dd230d00461db8011281a3b7a02bd33907224652027c03f1e5e11c4890403f84c2002a00bd2a900ba000459b8711256d003e312800e80170b6c35e800b002a18b4a0a938f001200fc02b8023000a4b8403584c1002e1e143418095009d005e00580150c5a4e3c004805700464b84002826300d60ea41d1815910ae005c30186b1085628b41b883af075611a478a8fc5018a3e0c99080932a1d01ae004805d88d23f0a02bc0150c5a4e3c00482c30d7a002c959893b004600149708263074642bc95a834d262e211442392e7102e4cac71a8571265e46648e68379244d00560118057000210b400a84d500d60dcc02e86590006029c00f83a3036e01fc1878f2f1f8a0d64194809f015d01fe03884670c2900560358057002a026a035c057000210b402e86592a5a029c1d4405780d60054001800b01420c7c47a806b0f4e017400f801501423b6c00182c307520c2403f80bf0752015c1fe407f800611fa02bc3090d0601fc230864900ae175c16c40a1800616e414d80ef13e501ae0508b3680bb013402e8b3700d602861b9808196522044599406b80ba2cdc358842b009a28b454f806b16522ccc1a18559032a4164088956706d101ae026805d07ae0d0a02ec415000210b400a804d0136134402e830d28d9017603580150d6210ac005946d000210b46ed8a9f26e20f3c0008081007e10b435e83c32a1e251402e81b3057101ae000842d1bb61ac42158a2d153e0b0c001806b01424b449b88e41130a0c2423f40a1800210b400a804d0136376c001806b09a20b5c34294cd0c12) (ReplayFast.packedGroup 6 0x6bc0eb80bf0d3623941f783df002102fe10a9326817700fc16d86b102260d7c1b180ba817b00fc02081e3047502ee04a844d07c5000600084788173000411140b7800221f2059c0010fd502c600081c2815f000435940ab800206da054c001293d029e0008536814b000422d40a1800210ba04fc8ef12690276000854e8137000413b40998002144204ac00105ad024e0009570812323bc2a0408980021c6a041c8ef01b90206477813280ff0004381407d80021bb203dc8ef0ddd01e6000877c80ef000435d407580023b7a039c8ef142501c6000835480db000448d406b800202da02cc0011f8d015e000837a80ab0004289404380024bea020c001017900fe00082e4805f0004121402d91de00ba013c8ef058900860008a048007280c000c02127f6008411c80010006009c0c69523061600840548003260e180416d8c3109ca528c05d84970caa16a41094027804208e401180010166352c2df8131147a07ac126825300ee245c947813c8043000c339803f004604ac019802d0072009c021833d05b600fc010812b004600cc1d383a900aa000402b80412a460bd415b819f0d560a0c31c838480af009c61885a31c760752021c2db007e00840958023074e009c02a80010c320d7c1ad80430d0a548a021c03f00aa00040fb84e52a4500fe011812b074e0ea40138331007e010c03d82da8087009c01f80ab0162008c09583a9067e0cc41d3802d05b602e452a833d00860bf49d9848705061aac08a85328087009c016802302560ea41d3803f0172295419e83f1067e0c0a01fc02302560ea402183f1051a0e9c013800305b600fc02b833d06be0d8c32a844d07c62a141ed40578086008c09583a9051a0fc401f833f074e009c99b804b00ae0d841ab853880af0834011812b074e262c3b88826807f009c07a9515007e0c44082403f85b6008c09583a700aa0d7c18e803e8087008c09583a900660e9c016802700aa015c2e282190086012c17993371bce0d7c19e405787fa015400187a9004604ac1d38075004d010e011812b07520cfc29c404180aa01aa013c2c9004d00b602a802c804f010402a802700460014021868302560e9c198830900ae23fc161807280af04ac5518970804f008c0958041000a010c1d38331004e310402a8001000611841b8878100da2a8c02b8079078e07542d180d100b2131415d92b880830104013806500e1010601383fe8073013c00e82a30051009e01c80270082008a01cc03905b601f454284e500fe01542de803e80ff015400084d32a4500e616d807d07ee0c24161803900aa01ce095844900460dcc000800301ca032c03c84ef0a1201cc041407d947a008c095870680ab51c402a946e80f70b0c06180f30162295419e821712f2232a02ac3830592015401193eb03aa1dbc1394075933a069c04483e306c60cf202ac5b100aa000403a84ff177501d600084ff03f60b2403883e917ad01c6235800080830014020406d8006008c339800502561184220406b8002000c06c405d80f62dac13e8b6880af0004001864680a3167c228404f80a2013c3168f26809f013c7c18f7d08be3e1a027cf8d1f1e013c028805704ca3e3c05184e11f0e23a44a7404f80ae3bdc7c184bb0c5600f402e80a311220cb43fc84fb009e027202ec0511f0e3e0c458852f1f121d042ed839317e9015e7c68f831f1e015c713805080af18ac24d84cb098e3e247c0874101e2229c45488810ff62244051852d1f0e3e142ed85630b3101462358f82809f16d477b4045808a000c966404d81c60042022c01f03f9005e3d186af06ae2d1c9919493044e0b6c11b84e501c6528c16e852502264e6400b4043804601060208552805b000c03c802d000101060218c41147a04bc000812b000603dc1e88241059201140b48a850082168c323404583f6000c03c80f70482081c0958c4105f20b6c1b980010caa1a1495d828d0596548c173863108620cec27b82bd0bf652d45d8890117bd010e6208a3d025e000c02192d100460d6462995c701ee0f341c0822106e619cc0a7827f0039010e16d838105b6528c4628000808328f40958c41074e0f440978001000643c430b8e0d0976317c26980410b7a07ba020c61721e20dcc00080e5061201f402082eb1605010600090f1097627ac33e8da10f8e22a49c28128807f548c0004039825600cc01140278ef6008a000c0010082009a000c0410072000421680030ce6200201cc00300f2039459b8b290dc201042af82c0804f000c03c80e5004e2cdc59482c10dc1009e0958375000601e403a802702ee0c94160803f1785009e00082db01ae0b0c095837500060e0433991f91f8200cc1d483a72b3600e4959912506120d341ac835f0ad60a141418027239a0cf48cc82970fe619fc9738817117a0abc31b928d075615d49514041800609fa01fcbc714e2198c2ae9345045e22cc44587691d7100de24f85f908b100b62848b32805343e4793846d21ed0076235922680334d0c0084017802e09c400840178c9a146408180e30122076c0ce93d2802b134c29484d08023548c004400f80124c8ca91400b8d0605743934009807e003c00a80170032002c04c801d0012160c008800306e6100c500401d8012160c00b8011046650ec44687cb001e01c40754019808600643a18040802f00540048583003a))) (q (q (ReplayFast.packedGroup 5 0x1cc20640198002008c1d482f3074e00440048045003a047400c8047035e02e4101820d041e021c08481a90a6200b409692cf0c0e01a200ed49306ba0bdc19a82f108a250dc09a401987520bcc1d38483023a06bc017809900c2112a008c0090046000402287a72a5a51dc97993d1040608141039493074e0ea41e880110906047402b93430d3a0292008c35d00a20bc2000c1d5003a42340118001004a012c00884c7001200a40364011803a42340118001004a06bc0258019002201ec04180590129009601281af00960e9c1d4807305ee04740898a2d01760b6a014c08326850076025804300460004049806b010a15ec04a87a700e10006011800100160102000c8f50046002c004800100f21abc03c955701260752000c0450046059c00e800b00122a7c014800500720cc419f83fd0756000401880e70b7635dc3d640298012008c005801d073e0014022806d00c60b6c1c6850b09ca4fc405380a109921e1c04b401d808a0d24032802306920074014809f03da4e7ca0c8045009e00d40048a9f006e14d405486af25d613244374037899638ecabf4029808a0ffa00ec09f004607b41a4939f02ce011429c8e3b00ee0ffc13380290146013c00e82a30f62148405186bd00de0174193821b006e46aa03bce3b04ce0dcc1eb83e501f609b414380770d8e02b42f4840e815b379c3418ceb0799027e04f802281530074054807905461f7a010d511000613ac01040598096016202fd2d100bd027e09c817c80f700cc49f401b872a054200bc03f0017005c00583ef073e0a6c007865f0021002e007800b046e005c0e783a30d360a6c2278010802f001c005829b001e00441cf82db0b5212fa007c5bf0015001e00585bf001604e411b801b001e0734003801702aa056c22385ff0c16049c1b64017802e003e09c81e512be0a6c008800b0e6604e41ec81e500360a6c11b861129260d3c007814d1b121c9a00dc3a305360044357813900360794273401b82b2005e14d80110016113c0ec400b82720b4400b819703fa002a00bc197003604e414d823707f224dc1d1804526a24ecc0ac801703ce214c2698010803704e411b819b003607a40f38019015a02d403d809f07460b6c41b82d3132a037a005c139046e101c1fc819b03ce006403d8113016a0fe41d18a9f0af60b6c00582fb01bd017602e84db034102de089807480ff01fc06784bb1f3d01fe06784b5267d00c625881810061013603f80b68033010401f82db017a02fc1d483a707de013451680bb02260d7c04a8a85003102ee10a82d31315013605f803f05b602f41d380410d96013405d40bf807e02f416d80410396) (ReplayFast.packedGroup 4 0xc0009548800f099c51c8023001200440198007011256b200cc01100da0022009c06d00231e9ca7b8002801b000435e8fcd1e063ecc798867d08a9000e011800d00063b44008400380120134a96800d0022002432c83730002015416d94a3086e4e6403f8b2b00062eec539801f003608ac5eb8bcd0f2a1fbc135803b063900460268008801b008400440018022003416d8001002613a2000c023019a0002009c00d0022022c43c400d8022002400080450032504c0f98c53002613a408d800d05e602cc04d83e711c50066011800100221a5c0049205008a1ac40168019003a047410d88e3060200a45cc402d8022002400080450f4e51dc97993d10286080c03a8683004a043ca25401d8046000432687350d961a5c1ac8b3b01fa148c03a4019835e02c403e40118022000400c801d05e613a432581a51a4a55bc0b180b6803b008c02283ff0017002c1d4401980920b6a008c0230002004400c80170012011400e808902364e64012401d80020bcc00e8009005321cc01287430052118c22f865a805312dc2368fa0803b000401182f300320c2400b801100124814a028873003a0096027846d08c6483a00ec0450002481435e801d004a357c259934c804b0ddc3ab401d8d7a027437d401980460ea41d3801906ce0bd408e80470172)) (q (ReplayFast.packedGroup 3 0xbba005c007073e0014008800300023144551870502ca4c3c015851f002a002c4dd86af087a122c244843f0122009c04080528017002400380110006000419882f51162013c98e8098800f008c003800b0276005c00d83f700321cbc178401b802e0ffa00cc7a300061de4732400b800e002c38f83fe800f006400480070d5e10ac008813b00360224046401b8272006a003c0070022007c010805b0156009410d937106350096001800127321354295860c8043008400f93990012004401183a9002e022401240218006007c9cc800109a21b240c78439150a023a00fc01100120b6c00ed4a300d9001e31680068037) (q (ReplayFast.packedGroup 2 0xe9c00380010012134400692d10026122c342813f03aa002c00380050d9607140338534801b004400e400b800e0e7c02a8007000a002c1a683090006126c00086bd001a3c0c7988fcd002a00f436682f5150a3d5a00ac0030936000435e800d1e063cc47e68f69267600f421286cd0fe617e47ab8817043a) (ReplayFast.packedGroup 1 0x7e008c16d80090d62000c00583a7001e00040038005002201b4057805f09ca4fc4a5184c5273210ac2ee8de680030b6c35880030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29583 : (runProg 6 (evenMask 217) (s29583,get4 s29583 0) p29583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h84 h86 h88 h96 h104 h106 h108 h118 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,Z6972,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z7679 u108 108),(R u15 Z741 15)⟩,⟨Z1553,Z5430,Z1553,Z1553⟩,⟨(R u113 Z2526 113),(R Z6442 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3747,(R Z7100 u104 104),(R u1 Z211 1)⟩,⟨Z943,Z4966,(R (R Z7789 u108 108) u118 118),Z943⟩,⟨Z1894,Z5824,Z1894,Z1894⟩,⟨(R u49 Z2719 49),(R Z6603 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4098,Z7249,(R u1 Z415 1)⟩,⟨Z1283,Z5161,Z1283,Z1283⟩,⟨(R u36 Z2043 36),Z6032,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z3061 127),(R Z6725 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z612 u68 68),(R Z4508 u124 124),(R Z7427 u104 104),(R Z612 u68 68)⟩,⟨Z1401,(R (R Z5323 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2347,Z6204,Z2347,Z2347⟩,⟨(R u127 Z3257 127),(R Z6831 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,Z6997,(R u65 Z26 65)⟩,⟨Z758,Z4870,(R Z7712 u104 104),Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5577,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z6482,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3810,(R Z7135 u118 118),(R Z270 u22 22)⟩,⟨Z985,Z5042,(R (R Z7818 u104 104) u108 108),Z985⟩,⟨Z1927,Z5856,Z1927,Z1927⟩,⟨(R u63 Z2811 63),(R Z6644 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4180,(R (R Z7273 u104 104) u108 108),(R Z482 u42 42)⟩,⟨Z1302,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1302,Z1302⟩,⟨(R u106 Z2113 106),Z6088,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3124,(R Z6749 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4620,Z7572,(R u79 Z657 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5344 u22 22) u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2376,Z6234,Z2376,Z2376⟩,⟨(R u63 Z3274 63),(R (R Z6847 u68 68) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R Z7019 u104 104),(R u1 Z43 1)⟩,⟨(R u79 Z793 79),Z4894,(R Z7739 u118 118),(R u79 Z793 79)⟩,⟨(R Z1812 u100 100),(R Z5707 u124 124),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2607 49),(R Z6528 u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3849,Z7177,(R Z299 u86 86)⟩,⟨Z1075,(R Z5068 u84 84),Z1075,Z1075⟩,⟨Z1943,(R Z5951 u122 122),Z1943,Z1943⟩,⟨(R Z2882 u24 24),(R Z6676 u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z502,(R (R (R Z4271 u22 22) u86 86) u96 96),Z7304,Z502⟩,⟨Z1328,(R Z5234 u84 84),Z1328,Z1328⟩,⟨Z2235,Z6126,Z2235,Z2235⟩,⟨Z3194,(R Z6769 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z696,Z4706,Z7602,Z696⟩,⟨Z1481,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1481,Z1481⟩,⟨(R u106 Z2393 106),Z6284,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3375,(R (R Z6866 u68 68) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,Z7043,(R u65 Z127 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4928 u84 84),(R (R Z7761 u108 108) u118 118),(R (R Z911 u84 84) u86 86)⟩,⟨(R u36 Z1830 36),Z5793,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2664 36),Z6558,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z344 79),Z4000,(R Z7220 u104 104),(R u79 Z344 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5087 u22 22) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2024 u104 104),(R Z5996 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2978,(R Z6704 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z555 79),Z4356,Z7359,(R u79 Z555 79)⟩,⟨Z1376,(R Z5288 u84 84),Z1376,Z1376⟩,⟨Z2295,(R Z6164 u118 118),Z2295,Z2295⟩,⟨(R u63 Z3234 63),(R Z6807 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z716,Z4754,(R Z7642 u122 122),Z716⟩,⟨Z1507,(R (R Z5404 u22 22) u86 86),Z1507,Z1507⟩,⟨Z2478,(R Z6344 u118 118),Z2478,Z2478⟩,⟨Z3451,Z6893,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3521,Z6979,(R u1 Z7 1)⟩,⟨(R u79 Z745 79),(R (R Z4795 u22 22) u86 86),Z7688,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5510 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6450,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z7107,(R u65 Z226 65)⟩,⟨(R Z964 u84 84),(R Z4980 u96 96),(R Z7795 u122 122),(R Z964 u84 84)⟩,⟨Z1900,Z5828,Z1900,Z1900⟩,⟨(R u113 Z2744 113),(R Z6612 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4108,Z7254,(R u65 Z437 65)⟩,⟨Z1288,Z5169,Z1288,Z1288⟩,⟨(R u36 Z2047 36),Z6050,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3074,(R (R Z6729 u68 68) u118 118),Z3074,Z3074⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4550 u96 96),Z7445,(R (R Z616 u68 68) u108 108)⟩,⟨Z1405,(R (R Z5328 u22 22) u86 86),Z1405,Z1405⟩,⟨Z2352,Z6210,Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z6835 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7001,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z4874 u124 124),(R (R Z7716 u104 104) u118 118),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5599 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),Z6494,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z275,Z3817,(R Z7150 u118 118),Z275⟩,⟨(R Z996 u24 24),Z5047,(R (R (R Z7825 u104 104) u108 108) u118 118),(R Z996 u24 24)⟩,⟨Z1931,Z5861,Z1931,Z1931⟩,⟨(R u63 Z2826 63),(R (R Z6650 u104 104) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z486,(R (R (R Z4189 u22 22) u84 84) u86 86),(R (R Z7277 u104 104) u122 122),Z486⟩,⟨Z1306,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1306,Z1306⟩,⟨(R u106 Z2167 106),(R Z6098 u122 122),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3151 127),(R Z6754 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z669,Z4638,(R Z7583 u108 108),Z669⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z5350 u22 22) u86 86) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u106 Z2381 106),Z6250,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z6852 u68 68),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R Z7025 u118 118),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4899 u124 124),Z7745,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R Z5727 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2622 113),Z6538,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3861,(R Z7183 u108 108),(R u15 Z314 15)⟩,⟨(R Z1153 u24 24),(R Z5072 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1959,(R Z5964 u68 68),Z1959,Z1959⟩,⟨(R u88 Z2892 88),(R (R Z6682 u108 108) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z506,(R (R Z4290 u22 22) u86 86),Z7333,Z506⟩,⟨(R Z1339 u122 122),(R (R Z5247 u84 84) u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2240 u108 108),Z6140,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3200,(R Z6776 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z704,(R Z4716 u124 124),(R (R Z7613 u104 104) u108 108),Z704⟩,⟨Z1491,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6292 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3393,(R (R Z6872 u68 68) u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3706,(R Z7061 u104 104),(R Z139 u68 68)⟩,⟨(R Z915 u86 86),(R (R Z4935 u84 84) u124 124),(R Z7766 u118 118),(R Z915 u86 86)⟩,⟨(R u36 Z1834 36),Z5804,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2669,(R Z6564 u118 118),Z2669,Z2669⟩⟩,⟨⟨Z375,Z4030,Z7227,Z375⟩,⟨Z1236,Z5114,Z1236,Z1236⟩,⟨Z2029,(R (R Z6004 u68 68) u104 104),Z2029,Z2029⟩,⟨(R Z2989 u42 42),(R (R Z6712 u118 118) u122 122),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z573,Z4408,(R Z7377 u104 104),Z573⟩,⟨Z1388,(R Z5303 u84 84),Z1388,Z1388⟩,⟨Z2318,Z6172,Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R (R Z6813 u68 68) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z720,Z4762,(R Z7647 u108 108),Z720⟩,⟨Z1516,(R (R Z5408 u22 22) u86 86),Z1516,Z1516⟩,⟨(R Z2503 u108 108),Z6406,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3458,Z6901,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R Z6985 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R Z4815 u96 96),Z7694,(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z5528,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2534 113),Z6464,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3763,Z7118,(R u65 Z237 65)⟩,⟨Z969,(R (R Z5010 u96 96) u124 124),Z7805,Z969⟩,⟨Z1918,Z5832,Z1918,Z1918⟩,⟨Z2774,(R Z6631 u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4128 u22 22) u86 86),(R Z7260 u108 108),(R u65 Z447 65)⟩,⟨Z1294,Z5182,Z1294,Z1294⟩,⟨Z2083,Z6064,Z2083,Z2083⟩,⟨Z3085,(R Z6737 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z622 15),Z4602,(R Z7452 u122 122),(R u15 Z622 15)⟩,⟨Z1409,(R (R Z5335 u22 22) u86 86),Z1409,Z1409⟩,⟨Z2362,Z6218,Z2362,Z2362⟩,⟨(R u63 Z3266 63),(R Z6839 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7009 u104 104),Z35⟩,⟨(R u15 Z766 15),Z4880,(R (R Z7726 u108 108) u122 122),(R u15 Z766 15)⟩,⟨(R u106 Z1755 106),(R Z5623 u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2551 49),(R Z6508 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z286,Z3830,(R (R Z7156 u104 104) u118 118),Z286⟩,⟨(R Z1046 u22 22),(R Z5052 u124 124),(R (R Z7829 u104 104) u122 122),(R Z1046 u22 22)⟩,⟨Z1935,Z5867,Z1935,Z1935⟩,⟨(R u127 Z2841 127),(R Z6656 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4254 u22 22) u86 86),(R (R Z7286 u108 108) u122 122),(R u106 Z492 106)⟩,⟨Z1315,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1315,Z1315⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z6106,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨(R u127 Z3162 127),(R (R Z6759 u68 68) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z683,Z4680,(R Z7590 u104 104),Z683⟩,⟨Z1456,(R (R Z5355 u22 22) u86 86),Z1456,Z1456⟩,⟨(R u106 Z2385 106),Z6262,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3322,(R (R Z6856 u68 68) u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,Z7031,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4905 u22 22) u86 86),(R (R Z7749 u104 104) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1822 36),(R Z5746 u96 96),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2633 113),(R Z6543 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,(R Z7187 u122 122),(R u15 Z320 15)⟩,⟨(R u88 Z1159 88),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5982 u68 68),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R (R Z6687 u108 108) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4300 u22 22) u86 86),(R Z7341 u118 118),(R u15 Z519 15)⟩,⟨Z1345,(R (R Z5265 u84 84) u96 96),Z1345,Z1345⟩,⟨Z2249,Z6146,Z2249,Z2249⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z6783 u68 68),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z708,(R Z4731 u124 124),(R Z7622 u122 122),Z708⟩,⟨Z1496,(R (R Z5386 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6316,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3415,(R Z6878 u68 68),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3733,(R Z7075 u104 104),(R u36 Z160 36)⟩,⟨Z925,(R (R (R Z4941 u22 22) u86 86) u96 96),(R Z7774 u118 118),Z925⟩,⟨(R u36 Z1838 36),Z5808,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R Z6576 u104 104),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4058 u22 22) u86 86),Z7235,(R Z379 u24 24)⟩,⟨Z1259,Z5137,Z1259,Z1259⟩,⟨(R u36 Z2035 36),(R (R Z6012 u68 68) u108 108),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z3019 63),(R Z6716 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z582,Z4454,(R (R Z7381 u104 104) u118 118),Z582⟩,⟨Z1393,(R Z5309 u84 84),Z1393,Z1393⟩,⟨Z2329,Z6184,Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z6818 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z7653 u104 104),(R u15 Z726 15)⟩,⟨Z1533,(R (R Z5412 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u49 Z2511 49),Z6420,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3467,Z6909,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,Z6993,(R u65 Z22 65)⟩,⟨(R u79 Z753 79),(R Z4850 u96 96),(R Z7700 u108 108),(R u79 Z753 79)⟩,⟨(R Z1631 u24 24),(R (R Z5540 u96 96) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2538 113),Z6472,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z247,Z3771,Z7129,Z247⟩,⟨Z978,Z5031,(R (R Z7810 u108 108) u118 118),Z978⟩,⟨Z1923,(R Z5837 u124 124),Z1923,Z1923⟩,⟨(R Z2778 u22 22),(R Z6639 u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z459,Z4156,(R Z7265 u104 104),Z459⟩,⟨Z1298,Z5189,Z1298,Z1298⟩,⟨(R Z2107 u42 42),(R Z6076 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3094,(R Z6745 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z646 79),Z4610,(R Z7471 u104 104),(R u79 Z646 79)⟩,⟨Z1413,(R (R Z5339 u22 22) u86 86),Z1413,Z1413⟩,⟨(R Z2369 u42 42),(R Z6226 u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3270 63),(R (R Z6843 u68 68) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7015 u122 122),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),Z4890,(R Z7734 u104 104),(R u79 Z786 79)⟩,⟨(R u36 Z1770 36),(R (R Z5661 u96 96) u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2593 u118 118) u122 122),(R Z6516 u108 108),(R (R Z2593 u118 118) u122 122),(R (R Z2593 u118 118) u122 122)⟩⟩,⟨⟨Z295,Z3843,Z7167,Z295⟩,⟨(R Z1070 u86 86),(R Z5060 u84 84),(R Z7843 u108 108),(R Z1070 u86 86)⟩,⟨Z1939,(R Z5871 u124 124),Z1939,Z1939⟩,⟨(R u127 Z2850 127),(R Z6666 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4262 u22 22) u86 86),(R (R Z7292 u118 118) u122 122),(R u106 Z498 106)⟩,⟨Z1320,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1320,Z1320⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z6118,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨Z3175,(R (R Z6763 u68 68) u122 122),Z3175,Z3175⟩⟩,⟨⟨Z691,Z4694,(R Z7595 u118 118),Z691⟩,⟨Z1471,(R (R Z5362 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2389,(R Z6276 u108 108),Z2389,Z2389⟩,⟨Z3326,(R (R Z6862 u68 68) u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3682,(R (R Z7036 u118 118) u122 122),(R u1 Z92 1)⟩,⟨(R Z886 u22 22),Z4920,(R (R Z7753 u104 104) u122 122),(R Z886 u22 22)⟩,⟨(R u36 Z1826 36),(R (R Z5752 u96 96) u124 124),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2647,(R Z6550 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z335 79),Z3881,Z7199,(R u79 Z335 79)⟩,⟨(R u88 Z1218 88),(R (R Z5083 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2001,(R Z5990 u68 68),Z2001,Z2001⟩,⟨(R u113 Z2953 113),(R Z6696 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4309 u22 22) u86 86),Z7350,(R u79 Z544 79)⟩,⟨Z1369,(R Z5281 u84 84),Z1369,Z1369⟩,⟨(R u36 Z2259 36),Z6156,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R Z3228 u118 118) u122 122),(R Z6789 u68 68),(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z712,Z4743,Z7633,Z712⟩,⟨Z1501,(R (R Z5393 u22 22) u86 86),Z1501,Z1501⟩,⟨Z2454,(R Z6332 u108 108),Z2454,Z2454⟩,⟨Z3432,(R (R Z6882 u68 68) u122 122),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3741,Z7096,(R u1 Z195 1)⟩,⟨Z937,(R (R Z4948 u22 22) u86 86),(R Z7778 u104 104),Z937⟩,⟨Z1873,(R Z5812 u124 124),Z1873,Z1873⟩,⟨(R u49 Z2701 49),Z6588,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z406,(R Z4080 u96 96),(R Z7243 u108 108),Z406⟩,⟨Z1265,(R (R Z5146 u96 96) u124 124),Z1265,Z1265⟩,⟨Z2039,(R (R Z6026 u68 68) u122 122),Z2039,Z2039⟩,⟨(R u63 Z3036 63),(R Z6721 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z590,Z4468,(R Z7395 u118 118),Z590⟩,⟨Z1397,(R (R Z5315 u22 22) u86 86),Z1397,Z1397⟩,⟨Z2342,Z6194,Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R Z6826 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4783 u84 84),(R Z7670 u104 104),(R u15 Z732 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5416 u22 22) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6430 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,Z6920,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3514,Z6973,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R (R Z4790 u22 22) u86 86),(R (R Z7680 u108 108) u118 118),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5442,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6444 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3749,(R Z7102 u108 108),(R u1 Z213 1)⟩,⟨Z960,(R Z4968 u96 96),(R (R Z7790 u108 108) u122 122),Z960⟩,⟨Z1896,Z5825,Z1896,Z1896⟩,⟨(R u113 Z2738 113),(R Z6604 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4100,(R Z7250 u104 104),(R u1 Z420 1)⟩,⟨Z1285,Z5164,Z1285,Z1285⟩,⟨Z2044,Z6034,Z2044,Z2044⟩,⟨(R u127 Z3062 127),(R (R Z6726 u68 68) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4510,(R Z7429 u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1402,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1402,Z1402⟩,⟨Z2348,(R Z6206 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3258 127),(R (R Z6832 u68 68) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,Z6998,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4871,(R (R Z7713 u104 104) u108 108),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5581,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6486 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3813,(R Z7145 u104 104),(R Z271 u22 22)⟩,⟨Z986,Z5043,(R Z7820 u104 104),Z986⟩,⟨Z1928,Z5857,Z1928,Z1928⟩,⟨(R u63 Z2814 63),(R (R Z6646 u104 104) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4184 u124 124),(R Z7274 u104 104),(R Z483 u42 42)⟩,⟨Z1303,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1303,Z1303⟩,⟨(R u106 Z2115 106),Z6092,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3127 63),(R Z6751 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4628,(R Z7573 u108 108),(R u79 Z658 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5346 u22 22) u86 86),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2377,Z6242,Z2377,Z2377⟩,⟨(R u127 Z3292 127),(R (R Z6849 u68 68) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R (R Z7020 u104 104) u118 118),(R u1 Z44 1)⟩,⟨(R Z810 u96 96),Z4895,(R Z7740 u122 122),(R Z810 u96 96)⟩,⟨(R Z1813 u100 100),(R Z5717 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2609 49),(R Z6530 u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z300,Z3854,Z7178,Z300⟩,⟨Z1129,(R Z5069 u84 84),Z1129,Z1129⟩,⟨Z1944,(R Z5956 u68 68),Z1944,Z1944⟩,⟨(R Z2883 u24 24),(R Z6678 u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4272 u22 22) u86 86) u96 96),Z7321,(R u106 Z503 106)⟩,⟨Z1331,(R (R Z5236 u84 84) u96 96),Z1331,Z1331⟩,⟨(R Z2236 u108 108),Z6130,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3195,(R (R Z6772 u68 68) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z697,Z4708,(R Z7604 u122 122),Z697⟩,⟨Z1482,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1482,Z1482⟩,⟨Z2394,(R Z6286 u118 118),Z2394,Z2394⟩,⟨Z3376,(R (R (R Z6867 u68 68) u104 104) u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,(R Z7046 u104 104),(R u65 Z128 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4931 u84 84),(R (R Z7762 u108 108) u122 122),(R (R Z912 u84 84) u86 86)⟩,⟨(R u36 Z1831 36),(R Z5794 u124 124),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2665,Z6559,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z346 79),Z4016,Z7221,(R u79 Z346 79)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z5102,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2025 u104 104),(R Z6000 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2986 u42 42),(R Z6706 u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),Z4390,(R Z7360 u118 118),(R u79 Z556 79)⟩,⟨Z1377,(R Z5299 u84 84),Z1377,Z1377⟩,⟨Z2300,(R Z6166 u122 122),Z2300,Z2300⟩,⟨(R u63 Z3235 63),(R Z6808 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,Z4756,Z7643,Z717⟩,⟨Z1510,(R (R Z5405 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2479,(R Z6346 u122 122),Z2479,Z2479⟩,⟨Z3452,(R Z6894 u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R Z6980 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z746 79),(R (R Z4796 u22 22) u86 86),(R Z7690 u104 104),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5519 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),Z6454,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R Z7111 u104 104),(R u65 Z227 65)⟩,⟨(R Z965 u84 84),(R Z4989 u124 124),(R (R Z7798 u104 104) u108 108),(R Z965 u84 84)⟩,⟨Z1901,Z5829,Z1901,Z1901⟩,⟨(R u113 Z2745 113),Z6620,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4116 u124 124),(R Z7255 u118 118),(R u65 Z440 65)⟩,⟨Z1291,(R Z5170 u124 124),Z1291,Z1291⟩,⟨(R u36 Z2048 36),Z6056,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3075,(R (R Z6730 u68 68) u122 122),Z3075,Z3075⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4590,(R Z7446 u104 104),(R (R Z617 u68 68) u108 108)⟩,⟨Z1406,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1406,Z1406⟩,⟨Z2356,Z6212,Z2356,Z2356⟩,⟨(R u127 Z3263 127),(R Z6836 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7002 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4877,(R (R Z7717 u104 104) u122 122),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5606 u96 96) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2548 49),Z6496,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z277,Z3823,(R (R Z7153 u104 104) u108 108),Z277⟩,⟨Z1023,(R Z5049 u124 124),(R (R (R Z7826 u104 104) u108 108) u122 122),Z1023⟩,⟨Z1932,Z5863,Z1932,Z1932⟩,⟨(R u127 Z2834 127),(R (R Z6651 u104 104) u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z488,(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z7282 u122 122),Z488⟩,⟨Z1307,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1307,Z1307⟩,⟨(R u106 Z2169 106),(R Z6100 u122 122),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3152 127),(R Z6755 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z671,(R Z4644 u124 124),(R Z7586 u118 118),Z671⟩,⟨Z1447,(R (R Z5351 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2382,Z6254,Z2382,Z2382⟩,⟨Z3317,(R Z6853 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7026 u122 122),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4900,(R Z7746 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1819 36),(R Z5728 u96 96),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2623 113),Z6540,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3863,Z7184,(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),(R (R Z5074 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1968,(R Z5966 u68 68),Z1968,Z1968⟩,⟨(R u88 Z2903 88),(R (R Z6683 u108 108) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z512,(R (R Z4292 u22 22) u86 86),(R Z7336 u104 104),Z512⟩,⟨(R Z1340 u122 122),(R Z5249 u84 84),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2241,(R Z6142 u104 104),Z2241,Z2241⟩,⟨Z3201,(R (R Z6777 u68 68) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z705,Z4720,(R Z7614 u104 104),Z705⟩,⟨Z1492,(R (R Z5382 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6300,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3395,(R (R Z6875 u68 68) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z149,Z3716,Z7069,Z149⟩,⟨Z917,(R Z4936 u84 84),(R Z7767 u122 122),Z917⟩,⟨(R u36 Z1835 36),(R Z5805 u124 124),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6566 u122 122),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R Z376 u24 24),Z4034,Z7228,(R Z376 u24 24)⟩,⟨Z1247,Z5134,Z1247,Z1247⟩,⟨(R u36 Z2031 36),(R Z6008 u68 68),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R Z2990 u42 42),(R Z6713 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z579,Z4419,(R (R Z7378 u104 104) u108 108),Z579⟩,⟨Z1389,(R Z5306 u84 84),Z1389,Z1389⟩,⟨Z2319,Z6174,Z2319,Z2319⟩,⟨(R u63 Z3242 63),(R Z6815 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z721,Z4763,Z7649,Z721⟩,⟨Z1519,(R (R Z5409 u22 22) u86 86),Z1519,Z1519⟩,⟨(R Z2504 u104 104),Z6410,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3460,Z6905,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3542,Z6986,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z4825,(R Z7695 u118 118),(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),Z5531,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2535 113),(R Z6466 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R Z7121 u104 104),(R u65 Z238 65)⟩,⟨Z972,Z5021,(R Z7806 u118 118),Z972⟩,⟨Z1919,(R Z5833 u124 124),Z1919,Z1919⟩,⟨(R Z2775 u22 22),(R (R Z6634 u104 104) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z449 65),Z4140,Z7262,(R u65 Z449 65)⟩,⟨Z1295,Z5183,Z1295,Z1295⟩,⟨Z2095,Z6068,Z2095,Z2095⟩,⟨Z3086,(R Z6738 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z631 15),Z4604,(R Z7460 u122 122),(R u15 Z631 15)⟩,⟨Z1410,(R (R Z5336 u22 22) u86 86),Z1410,Z1410⟩,⟨Z2363,Z6220,Z2363,Z2363⟩,⟨(R u63 Z3267 63),(R Z6840 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,Z7010,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R Z4881 u124 124),Z7727,(R u15 Z767 15)⟩,⟨(R u106 Z1758 106),Z5643,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2570 113),Z6510,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z288,Z3831,(R (R Z7157 u104 104) u122 122),Z288⟩,⟨(R Z1048 u22 22),Z5053,(R (R Z7830 u104 104) u118 118),(R Z1048 u22 22)⟩,⟨Z1936,(R Z5868 u124 124),Z1936,Z1936⟩,⟨(R u127 Z2846 127),Z6660,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4255 u22 22) u86 86),Z7287,(R u106 Z495 106)⟩,⟨Z1316,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1316,Z1316⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z6108,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u127 Z3164 127),(R Z6760 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,Z4684,Z7591,Z688⟩,⟨Z1464,(R (R Z5359 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u106 Z2386 106),(R Z6266 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3323,(R (R Z6858 u68 68) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3661,(R Z7032 u118 118),(R Z87 u68 68)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4910 u96 96),(R Z7750 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1823 36),(R Z5747 u96 96),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2634 113),(R Z6544 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,Z7193,(R u79 Z328 79)⟩,⟨(R u88 Z1161 88),(R (R Z5079 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5984 u68 68),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R (R Z6688 u108 108) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4302 u22 22) u86 86),(R Z7346 u104 104),(R u15 Z531 15)⟩,⟨Z1355,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1355,Z1355⟩,⟨(R u36 Z2250 36),Z6148,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z6785 u68 68),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z709,(R Z4732 u124 124),(R Z7624 u108 108),Z709⟩,⟨Z1497,(R (R Z5387 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6323 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3417,(R (R Z6879 u68 68) u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3735,Z7076,(R u36 Z161 36)⟩,⟨Z934,(R (R Z4943 u22 22) u86 86),(R Z7775 u122 122),Z934⟩,⟨(R u36 Z1839 36),(R Z5809 u124 124),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6580,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4060 u22 22) u86 86),(R Z7236 u118 118),(R u88 Z382 88)⟩,⟨Z1260,(R Z5143 u96 96),Z1260,Z1260⟩,⟨(R u36 Z2036 36),(R Z6016 u68 68),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z3023 63),(R Z6718 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z585,Z4456,(R (R Z7382 u104 104) u122 122),Z585⟩,⟨Z1394,(R Z5311 u84 84),Z1394,Z1394⟩,⟨Z2330,Z6186,Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z6819 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4775 u84 84),(R Z7662 u108 108),(R u15 Z727 15)⟩,⟨Z1536,(R (R (R Z5413 u22 22) u86 86) u124 124),Z1536,Z1536⟩,⟨(R u49 Z2512 49),(R Z6422 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3488,(R Z6910 u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R Z6994 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R Z4851 u96 96),Z7702,(R u79 Z754 79)⟩,⟨Z1659,(R Z5541 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2540 113),(R Z6474 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z262,Z3773,(R Z7130 u104 104),Z262⟩,⟨Z979,Z5032,Z7812,Z979⟩,⟨Z1924,Z5853,Z1924,Z1924⟩,⟨(R Z2779 u22 22),(R Z6640 u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z471,Z4168,Z7266,Z471⟩,⟨Z1299,(R Z5190 u124 124),Z1299,Z1299⟩,⟨(R Z2108 u42 42),Z6078,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3095,(R (R Z6746 u68 68) u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z647 79),Z4612,(R (R Z7473 u104 104) u122 122),(R u79 Z647 79)⟩,⟨Z1414,(R (R Z5340 u22 22) u86 86),Z1414,Z1414⟩,⟨(R Z2370 u42 42),(R Z6228 u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3271 63),(R Z6844 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R Z7016 u104 104),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z4891,(R Z7736 u108 108),(R u79 Z788 79)⟩,⟨Z1783,Z5701,Z1783,Z1783⟩,⟨Z2594,Z6520,Z2594,Z2594⟩⟩,⟨⟨(R Z296 u86 86),Z3845,(R Z7168 u118 118),(R Z296 u86 86)⟩,⟨(R Z1071 u86 86),(R Z5061 u84 84),(R (R Z7847 u108 108) u122 122),(R Z1071 u86 86)⟩,⟨Z1940,Z5891,Z1940,Z1940⟩,⟨(R u127 Z2852 127),(R Z6668 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z499,(R (R Z4263 u22 22) u86 86),Z7295,Z499⟩,⟨Z1322,(R Z5223 u84 84),Z1322,Z1322⟩,⟨Z2191,Z6120,Z2191,Z2191⟩,⟨Z3177,(R Z6764 u68 68),Z3177,Z3177⟩⟩,⟨⟨Z692,Z4696,Z7597,Z692⟩,⟨Z1478,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1478,Z1478⟩,⟨Z2390,Z6278,Z2390,Z2390⟩,⟨Z3327,(R (R Z6863 u68 68) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,Z7040,(R u1 Z100 1)⟩,⟨(R Z887 u22 22),(R (R (R Z4921 u22 22) u84 84) u86 86),(R Z7757 u118 118),(R Z887 u22 22)⟩,⟨(R u36 Z1827 36),Z5790,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2652,(R Z6551 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u79 Z340 79),Z3882,Z7216,(R u79 Z340 79)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5084 u22 22) u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2002,(R Z5991 u68 68),Z2002,Z2002⟩,⟨(R u113 Z2955 113),(R Z6698 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4310 u22 22) u86 86),Z7354,(R u79 Z545 79)⟩,⟨Z1370,(R Z5282 u84 84),Z1370,Z1370⟩,⟨(R u36 Z2260 36),Z6158,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z6790 u68 68),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z713,(R Z4749 u124 124),(R Z7636 u104 104),Z713⟩,⟨Z1503,(R (R Z5394 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2465,Z6336,Z2465,Z2465⟩,⟨Z3433,(R (R (R Z6883 u68 68) u118 118) u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3742,Z7097,(R u1 Z200 1)⟩,⟨Z938,(R (R Z4949 u22 22) u86 86),(R Z7779 u104 104),Z938⟩,⟨Z1885,Z5813,Z1885,Z1885⟩,⟨(R u49 Z2705 49),Z6592,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4086,Z7245,(R u1 Z408 1)⟩,⟨Z1273,(R Z5147 u96 96),Z1273,Z1273⟩,⟨Z2040,(R (R Z6027 u68 68) u122 122),Z2040,Z2040⟩,⟨(R u63 Z3037 63),(R Z6722 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z591,(R Z4470 u96 96),(R Z7396 u122 122),Z591⟩,⟨Z1398,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1398,Z1398⟩,⟨Z2343,Z6196,Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R (R Z6827 u68 68) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4785 u22 22) u86 86),(R (R Z7671 u104 104) u118 118),(R u15 Z734 15)⟩,⟨(R Z1549 u96 96),(R (R (R Z5417 u22 22) u86 86) u124 124),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2519 49),(R Z6432 u108 108),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3496,(R Z6925 u104 104),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R Z6975 u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R (R Z4791 u22 22) u86 86),(R (R Z7681 u108 108) u122 122),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5463 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6446 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z7104,(R u65 Z221 65)⟩,⟨Z961,(R Z4977 u124 124),Z7791,Z961⟩,⟨Z1897,(R Z5826 u124 124),Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6608,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4104,Z7251,(R u1 Z426 1)⟩,⟨Z1286,Z5167,Z1286,Z1286⟩,⟨Z2045,Z6036,Z2045,Z2045⟩,⟨(R u127 Z3063 127),(R Z6727 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4518 u96 96),Z7431,(R Z614 u108 108)⟩,⟨Z1403,(R (R Z5326 u22 22) u86 86),Z1403,Z1403⟩,⟨Z2350,(R Z6207 u104 104),Z2350,Z2350⟩,⟨(R u127 Z3259 127),(R Z6833 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z6999 u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),Z4872,(R Z7714 u104 104),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5583,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6488 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3814,Z7148,(R Z272 u22 22)⟩,⟨Z990,(R Z5045 u124 124),(R (R Z7823 u104 104) u108 108),Z990⟩,⟨Z1929,(R Z5858 u124 124),Z1929,Z1929⟩,⟨(R u63 Z2815 63),(R (R Z6647 u104 104) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4186,(R Z7275 u104 104),(R Z484 u42 42)⟩,⟨Z1304,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1304,Z1304⟩,⟨(R u106 Z2116 106),(R Z6094 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3128 63),(R Z6752 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4634,Z7580,(R u79 Z659 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5348 u22 22) u86 86),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u106 Z2379 106),Z6244,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3293 127),(R Z6850 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R (R Z7021 u104 104) u122 122),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4897,(R Z7741 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5721 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6532 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,Z7180,(R u15 Z308 15)⟩,⟨Z1141,(R Z5070 u84 84),Z1141,Z1141⟩,⟨Z1955,(R Z5960 u68 68),Z1955,Z1955⟩,⟨(R Z2884 u24 24),(R Z6679 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4278 u22 22) u86 86),(R Z7325 u104 104),(R u106 Z504 106)⟩,⟨(R Z1337 u122 122),(R Z5238 u84 84),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2237 u108 108),Z6132,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3196,(R (R Z6774 u68 68) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z702,Z4710,(R Z7611 u122 122),Z702⟩,⟨Z1483,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1483,Z1483⟩,⟨Z2398,(R Z6288 u118 118),Z2398,Z2398⟩,⟨Z3378,(R (R (R Z6868 u68 68) u104 104) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R Z7048 u108 108),(R u65 Z129 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4932 u84 84),Z7763,(R (R Z913 u84 84) u86 86)⟩,⟨(R u36 Z1832 36),Z5802,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2666 36),Z6560,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z353,Z4018,(R Z7222 u108 108),Z353⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5104 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2027 u104 104),(R (R Z6002 u68 68) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2987,(R Z6708 u122 122),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z557 79),Z4400,(R Z7370 u104 104),(R u79 Z557 79)⟩,⟨Z1382,(R (R Z5301 u84 84) u124 124),Z1382,Z1382⟩,⟨Z2312,(R Z6168 u122 122),Z2312,Z2312⟩,⟨(R u63 Z3238 63),(R Z6809 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z718,(R Z4757 u96 96),(R Z7645 u104 104),Z718⟩,⟨Z1512,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1512,Z1512⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6348 u122 122),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3454,Z6898,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,Z6982,(R u1 Z9 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4797 u22 22) u86 86) u124 124),Z7691,(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5520,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z6456,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R Z7113 u108 108),(R u65 Z232 65)⟩,⟨(R Z966 u84 84),(R Z5003 u96 96),(R Z7800 u104 104),(R Z966 u84 84)⟩,⟨Z1905,(R Z5830 u124 124),Z1905,Z1905⟩,⟨Z2756,(R Z6624 u118 118),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z441 65),Z4120,(R Z7256 u122 122),(R u65 Z441 65)⟩,⟨Z1292,Z5178,Z1292,Z1292⟩,⟨(R u36 Z2049 36),Z6058,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3083,(R Z6731 u68 68),Z3083,Z3083⟩⟩,⟨⟨Z618,Z4592,Z7450,Z618⟩,⟨Z1407,(R (R Z5331 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2357,(R Z6214 u108 108),Z2357,Z2357⟩,⟨Z3264,(R (R Z6837 u68 68) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7007 u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4878,(R Z7723 u108 108),(R u15 Z764 15)⟩,⟨Z1712,(R Z5607 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z6504,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z282,Z3826,(R Z7154 u104 104),Z282⟩,⟨Z1038,Z5050,(R Z7827 u104 104),Z1038⟩,⟨Z1933,(R Z5864 u124 124),Z1933,Z1933⟩,⟨(R u127 Z2837 127),(R (R Z6652 u104 104) u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7284 u108 108),(R u106 Z489 106)⟩,⟨Z1308,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1308,Z1308⟩,⟨(R u106 Z2171 106),Z6102,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3153 127),(R Z6756 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z676,Z4676,(R Z7587 u122 122),Z676⟩,⟨Z1452,(R (R (R Z5352 u22 22) u86 86) u96 96),Z1452,Z1452⟩,⟨Z2383,Z6256,Z2383,Z2383⟩,⟨Z3318,(R (R Z6854 u68 68) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R Z7028 u108 108),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4903 u124 124),(R Z7747 u122 122),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1820 36),(R Z5729 u96 96),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2624 113),(R Z6541 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3864,Z7185,(R u15 Z317 15)⟩,⟨(R u88 Z1156 88),(R (R Z5075 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5968 u68 68),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6684 u108 108) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4294 u22 22) u86 86),(R Z7338 u108 108),(R u15 Z513 15)⟩,⟨Z1341,(R Z5257 u84 84),Z1341,Z1341⟩,⟨(R u36 Z2247 36),(R Z6143 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3213,(R Z6781 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z706,(R Z4724 u124 124),(R Z7615 u104 104),Z706⟩,⟨Z1494,(R (R Z5384 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6310,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3397,(R (R (R Z6876 u68 68) u108 108) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3719,Z7072,Z158⟩,⟨Z922,(R (R Z4939 u22 22) u86 86),(R (R Z7768 u118 118) u122 122),Z922⟩,⟨(R u36 Z1836 36),Z5806,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6568 u122 122),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R Z377 u24 24),Z4036,(R Z7231 u104 104),(R Z377 u24 24)⟩,⟨Z1248,Z5135,Z1248,Z1248⟩,⟨Z2032,(R (R Z6010 u68 68) u108 108),Z2032,Z2032⟩,⟨(R Z2991 u42 42),(R Z6714 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z580,(R Z4428 u96 96),(R Z7379 u104 104),Z580⟩,⟨Z1390,(R Z5307 u84 84),Z1390,Z1390⟩,⟨Z2326,Z6176,Z2326,Z2326⟩,⟨(R u63 Z3247 63),(R (R Z6816 u68 68) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,Z4764,(R Z7650 u118 118),Z722⟩,⟨(R Z1525 u22 22),(R (R (R Z5410 u22 22) u86 86) u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6412,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3463,Z6907,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R Z6990 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4838 u96 96),Z7697,(R u79 Z751 79)⟩,⟨Z1629,(R Z5533 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2536 113),(R Z6468 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R Z7123 u108 108),(R u65 Z239 65)⟩,⟨Z973,Z5025,(R Z7807 u122 122),Z973⟩,⟨Z1920,Z5834,Z1920,Z1920⟩,⟨(R Z2776 u22 22),(R (R Z6635 u104 104) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z450 65),Z4142,(R Z7263 u118 118),(R u65 Z450 65)⟩,⟨Z1296,Z5186,Z1296,Z1296⟩,⟨Z2096,(R Z6074 u104 104),Z2096,Z2096⟩,⟨Z3087,(R (R Z6741 u68 68) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z634 15),Z4606,(R Z7461 u104 104),(R u15 Z634 15)⟩,⟨Z1411,(R (R Z5337 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2364,Z6222,Z2364,Z2364⟩,⟨(R u63 Z3268 63),(R (R Z6841 u68 68) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7011 u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z4882,(R Z7730 u118 118),(R u15 Z768 15)⟩,⟨(R Z1761 u100 100),(R Z5659 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2571 113),Z6512,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z291,Z3832,(R (R Z7165 u108 108) u118 118),Z291⟩,⟨Z1063,(R (R (R Z5057 u22 22) u84 84) u86 86),(R (R Z7831 u104 104) u122 122),Z1063⟩,⟨Z1937,(R Z5869 u124 124),Z1937,Z1937⟩,⟨(R u127 Z2847 127),Z6662,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z496,(R (R Z4258 u22 22) u86 86),(R Z7290 u118 118),Z496⟩,⟨Z1317,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1317,Z1317⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z6110,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u127 Z3165 127),(R Z6761 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,(R Z4688 u124 124),(R Z7592 u108 108),Z689⟩,⟨Z1465,(R (R Z5360 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u106 Z2387 106),Z6270,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3324,(R Z6860 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3665,(R Z7034 u118 118),Z88⟩,⟨Z864,Z4916,(R Z7751 u104 104),Z864⟩,⟨(R u36 Z1824 36),(R Z5749 u96 96),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2635 113),Z6546,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R Z7195 u104 104),(R u79 Z331 79)⟩,⟨(R u88 Z1162 88),(R (R Z5080 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5985 u68 68),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u49 Z2932 49),Z6692,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4306 u22 22) u86 86) u124 124),(R Z7348 u108 108),(R u79 Z539 79)⟩,⟨Z1364,(R (R Z5267 u84 84) u96 96),Z1364,Z1364⟩,⟨(R u36 Z2251 36),(R Z6150 u108 108),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R Z3226 u122 122),(R (R Z6786 u68 68) u104 104),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z710,(R (R Z4735 u22 22) u86 86),(R (R Z7625 u108 108) u118 118),Z710⟩,⟨Z1499,(R (R (R Z5388 u22 22) u86 86) u124 124),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6324 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3418,(R (R Z6880 u68 68) u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z162,Z3738,Z7078,Z162⟩,⟨Z935,(R (R Z4944 u22 22) u86 86),(R Z7776 u104 104),Z935⟩,⟨(R u36 Z1843 36),Z5810,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),(R Z6583 u108 108),(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u88 Z393 88),Z4068,(R Z7237 u122 122),(R u88 Z393 88)⟩,⟨Z1262,(R Z5144 u96 96),Z1262,Z1262⟩,⟨(R u36 Z2037 36),(R Z6019 u68 68),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3024 63),(R Z6719 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z588,Z4460,(R Z7389 u108 108),Z588⟩,⟨Z1395,(R (R Z5313 u22 22) u86 86),Z1395,Z1395⟩,⟨Z2339,Z6188,Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R (R Z6822 u68 68) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4776 u84 84),(R (R Z7668 u104 104) u108 108),(R u15 Z728 15)⟩,⟨Z1545,(R (R Z5414 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u49 Z2514 49),(R Z6423 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,Z6911,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z6995,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),(R Z4855 u96 96),(R Z7705 u104 104),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5562,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,(R Z6476 u108 108),Z2541,Z2541⟩⟩,⟨⟨(R Z268 u22 22),Z3774,Z7133,(R Z268 u22 22)⟩,⟨Z980,Z5033,(R Z7816 u122 122),Z980⟩,⟨Z1925,Z5854,Z1925,Z1925⟩,⟨Z2806,(R Z6641 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z480,Z4176,Z7269,Z480⟩,⟨Z1300,Z5191,Z1300,Z1300⟩,⟨(R u106 Z2110 106),(R Z6082 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3096,(R (R Z6747 u68 68) u122 122),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z648 79),(R Z4616 u124 124),(R Z7478 u122 122),(R u79 Z648 79)⟩,⟨Z1418,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1418,Z1418⟩,⟨(R Z2374 u42 42),(R Z6230 u122 122),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3272 63),(R Z6845 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R (R Z7017 u104 104) u108 108),(R u1 Z41 1)⟩,⟨(R u79 Z789 79),(R Z4892 u124 124),Z7737,(R u79 Z789 79)⟩,⟨Z1808,Z5704,Z1808,Z1808⟩,⟨(R u49 Z2597 49),Z6522,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3847,Z7173,(R Z297 u86 86)⟩,⟨(R Z1072 u86 86),(R (R Z5062 u84 84) u96 96),(R (R Z7852 u118 118) u122 122),(R Z1072 u86 86)⟩,⟨Z1941,Z5915,Z1941,Z1941⟩,⟨Z2859,(R Z6672 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4266 u22 22) u86 86),Z7296,(R u106 Z500 106)⟩,⟨Z1325,(R (R Z5224 u84 84) u96 96),Z1325,Z1325⟩,⟨Z2214,Z6122,Z2214,Z2214⟩,⟨Z3182,(R Z6767 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z694,Z4698,Z7599,Z694⟩,⟨Z1479,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1479,Z1479⟩,⟨(R u106 Z2391 106),Z6280,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3357,(R (R (R Z6864 u68 68) u104 104) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,Z7041,(R u1 Z104 1)⟩,⟨Z888,(R Z4924 u84 84),(R Z7758 u122 122),Z888⟩,⟨(R u36 Z1828 36),Z5791,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2654,(R Z6552 u108 108),Z2654,Z2654⟩⟩,⟨⟨(R u79 Z341 79),Z3885,Z7218,(R u79 Z341 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5085 u22 22) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2015,(R Z5992 u68 68),Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R Z6700 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4311 u22 22) u86 86),(R Z7355 u104 104),(R u79 Z550 79)⟩,⟨Z1371,(R (R Z5283 u84 84) u124 124),Z1371,Z1371⟩,⟨Z2261,Z6160,Z2261,Z2261⟩,⟨(R u63 Z3232 63),(R (R Z6791 u68 68) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z714,(R Z4751 u84 84),(R Z7638 u108 108),Z714⟩,⟨Z1504,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1504,Z1504⟩,⟨Z2469,Z6338,Z2469,Z2469⟩,⟨Z3434,Z6888,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3745,Z7098,(R u1 Z201 1)⟩,⟨Z940,(R (R (R Z4950 u22 22) u86 86) u124 124),Z7784,Z940⟩,⟨Z1892,Z5815,Z1892,Z1892⟩,⟨(R u49 Z2706 49),(R Z6596 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z411 1),Z4088,(R Z7247 u122 122),(R u1 Z411 1)⟩,⟨Z1274,Z5159,Z1274,Z1274⟩,⟨(R u36 Z2041 36),(R (R Z6028 u68 68) u122 122),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z3056 127),(R Z6723 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z594,Z4492,Z7424,Z594⟩,⟨Z1399,(R (R Z5318 u22 22) u86 86),Z1399,Z1399⟩,⟨Z2344,Z6200,Z2344,Z2344⟩,⟨(R u127 Z3255 127),(R Z6829 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4786 u22 22) u86 86),(R (R Z7672 u104 104) u122 122),(R u15 Z735 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5419,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2524 49),Z6434,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3498,Z6929,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R Z6977 u108 108),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R (R Z4794 u22 22) u86 86),(R Z7685 u118 118),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5509,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6448 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R Z7106 u122 122),(R u65 Z225 65)⟩,⟨Z963,Z4978,(R Z7794 u118 118),Z963⟩,⟨Z1899,Z5827,Z1899,Z1899⟩,⟨(R u113 Z2743 113),(R Z6610 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4106,(R Z7252 u108 108),(R u65 Z434 65)⟩,⟨Z1287,Z5168,Z1287,Z1287⟩,⟨Z2046,Z6038,Z2046,Z2046⟩,⟨(R Z3068 u124 124),(R Z6728 u68 68),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4548 u96 96) u124 124),(R Z7437 u104 104),(R (R Z615 u68 68) u108 108)⟩,⟨Z1404,(R (R Z5327 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2351,(R Z6208 u104 104),Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R (R Z6834 u68 68) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,(R Z7000 u122 122),(R u65 Z29 65)⟩,⟨(R u15 Z761 15),Z4873,(R Z7715 u104 104),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5596 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6492 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3816,Z7149,(R Z273 u22 22)⟩,⟨(R Z995 u24 24),Z5046,(R (R Z7824 u104 104) u108 108),(R Z995 u24 24)⟩,⟨Z1930,Z5859,Z1930,Z1930⟩,⟨(R u63 Z2824 63),(R (R Z6648 u104 104) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4188,(R (R Z7276 u104 104) u118 118),(R Z485 u42 42)⟩,⟨Z1305,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1305,Z1305⟩,⟨Z2135,(R Z6096 u118 118),Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R Z6753 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4636,(R Z7581 u104 104),(R u79 Z660 79)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5349 u22 22) u86 86),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u106 Z2380 106),Z6246,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3298 127),(R (R Z6851 u68 68) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7024,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4898,Z7742,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1815 u100 100),(R (R Z5723 u96 96) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2621 113),Z6536,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R Z7181 u104 104),(R u15 Z309 15)⟩,⟨Z1142,(R (R Z5071 u84 84) u124 124),Z1142,Z1142⟩,⟨Z1957,(R Z5962 u68 68),Z1957,Z1957⟩,⟨(R Z2885 u24 24),(R Z6680 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4282 u22 22) u86 86),Z7332,(R u106 Z505 106)⟩,⟨(R Z1338 u122 122),(R (R Z5245 u84 84) u124 124),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2238 u108 108),Z6136,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3197,(R Z6775 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z703,Z4712,(R Z7612 u104 104),Z703⟩,⟨Z1490,(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),Z1490,Z1490⟩,⟨Z2401,(R Z6290 u122 122),Z2401,Z2401⟩,⟨Z3380,(R Z6871 u68 68),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,(R Z7052 u122 122),(R u65 Z130 65)⟩,⟨(R Z914 u84 84),(R Z4933 u84 84),(R Z7764 u118 118),(R Z914 u84 84)⟩,⟨(R u36 Z1833 36),Z5803,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2667 36),(R Z6562 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z366,Z4028,(R Z7226 u122 122),Z366⟩,⟨Z1235,Z5111,Z1235,Z1235⟩,⟨(R Z2028 u104 104),(R (R Z6003 u68 68) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2988 u42 42),(R (R Z6710 u118 118) u122 122),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z565,Z4406,Z7374,Z565⟩,⟨Z1383,(R Z5302 u84 84),Z1383,Z1383⟩,⟨Z2317,Z6170,Z2317,Z2317⟩,⟨(R u63 Z3239 63),(R (R Z6811 u68 68) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z719,Z4760,Z7646,Z719⟩,⟨Z1513,(R (R Z5407 u22 22) u86 86),Z1513,Z1513⟩,⟨(R (R Z2502 u104 104) u108 108),Z6402,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3456,(R Z6899 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3536,Z6983,(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R (R Z4798 u22 22) u86 86),(R Z7692 u108 108),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5521 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6460,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R Z7117 u122 122),(R u65 Z233 65)⟩,⟨(R Z967 u84 84),(R Z5008 u96 96),(R (R Z7801 u104 104) u118 118),(R Z967 u84 84)⟩,⟨Z1911,Z5831,Z1911,Z1911⟩,⟨Z2767,(R Z6628 u122 122),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4126 u22 22) u86 86),(R Z7258 u104 104),(R u65 Z446 65)⟩,⟨Z1293,Z5179,Z1293,Z1293⟩,⟨Z2050,Z6062,Z2050,Z2050⟩,⟨Z3084,(R Z6735 u68 68),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z621 15),Z4600,(R Z7451 u118 118),(R u15 Z621 15)⟩,⟨Z1408,(R (R Z5332 u22 22) u86 86),Z1408,Z1408⟩,⟨Z2358,(R Z6216 u108 108),Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R (R Z6838 u68 68) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7008 u122 122),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4879,(R Z7724 u108 108),(R u15 Z765 15)⟩,⟨(R Z1737 u42 42),Z5621,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2550 49),(R Z6507 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z284,Z3829,(R Z7155 u104 104),Z284⟩,⟨(R Z1045 u22 22),Z5051,(R (R Z7828 u104 104) u118 118),(R Z1045 u22 22)⟩,⟨Z1934,Z5865,Z1934,Z1934⟩,⟨(R u127 Z2840 127),(R Z6654 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z491,(R Z4238 u84 84),(R (R Z7285 u108 108) u118 118),Z491⟩,⟨Z1311,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1311,Z1311⟩,⟨(R u106 Z2180 106),Z6104,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3154 127),(R (R Z6757 u68 68) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z677,Z4678,Z7588,Z677⟩,⟨Z1455,(R (R Z5354 u22 22) u86 86),Z1455,Z1455⟩,⟨Z2384,Z6260,Z2384,Z2384⟩,⟨Z3320,(R (R Z6855 u68 68) u122 122),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R (R Z7029 u108 108) u118 118),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4904 u84 84),(R Z7748 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1821 36),(R Z5738 u96 96),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2632 113),(R Z6542 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3866,(R Z7186 u118 118),(R u15 Z318 15)⟩,⟨(R u88 Z1158 88),(R (R Z5076 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1972 u104 104),(R Z5972 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2912,(R (R Z6686 u108 108) u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4298 u22 22) u86 86),Z7340,(R u15 Z518 15)⟩,⟨Z1343,(R (R Z5259 u84 84) u96 96),Z1343,Z1343⟩,⟨Z2248,(R Z6144 u104 104),Z2248,Z2248⟩,⟨Z3219,(R Z6782 u68 68),Z3219,Z3219⟩⟩,⟨⟨Z707,Z4726,(R (R Z7617 u104 104) u122 122),Z707⟩,⟨Z1495,(R (R Z5385 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6312,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R (R (R Z6877 u68 68) u108 108) u122 122),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3722,Z7074,(R u36 Z159 36)⟩,⟨Z923,(R (R Z4940 u22 22) u86 86),Z7773,Z923⟩,⟨(R u36 Z1837 36),Z5807,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6572,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R Z378 u24 24),Z4052,(R Z7233 u108 108),(R Z378 u24 24)⟩,⟨Z1257,(R Z5136 u124 124),Z1257,Z1257⟩,⟨Z2033,(R (R Z6011 u68 68) u108 108),Z2033,Z2033⟩,⟨Z3018,(R Z6715 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z581,Z4436,(R Z7380 u104 104),Z581⟩,⟨Z1392,(R (R Z5308 u84 84) u124 124),Z1392,Z1392⟩,⟨Z2327,Z6182,Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R (R Z6817 u68 68) u122 122),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,Z4767,Z7652,Z723⟩,⟨Z1532,(R (R Z5411 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u49 Z2510 49),Z6416,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3465,Z6908,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3553,Z6992,(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z4848,(R Z7698 u104 104),(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),(R Z5538 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2537 113),Z6470,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z244,Z3769,(R Z7127 u122 122),Z244⟩,⟨Z974,(R Z5027 u124 124),(R Z7809 u108 108),Z974⟩,⟨Z1922,(R Z5835 u124 124),Z1922,Z1922⟩,⟨(R Z2777 u22 22),(R (R Z6636 u104 104) u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4146 u96 96),(R Z7264 u122 122),(R u65 Z452 65)⟩,⟨Z1297,Z5187,Z1297,Z1297⟩,⟨(R Z2104 u42 42),(R Z6075 u104 104),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3091,(R Z6744 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),Z4608,(R (R Z7469 u104 104) u108 108),(R u79 Z645 79)⟩,⟨Z1412,(R (R (R Z5338 u22 22) u86 86) u124 124),Z1412,Z1412⟩,⟨Z2368,Z6224,Z2368,Z2368⟩,⟨(R u63 Z3269 63),(R Z6842 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7014 u118 118),(R u1 Z38 1)⟩,⟨(R u79 Z785 79),Z4889,Z7733,(R u79 Z785 79)⟩,⟨Z1765,(R Z5660 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2577 113),(R Z6514 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3842,(R (R Z7166 u108 108) u122 122),(R Z294 u86 86)⟩,⟨Z1064,(R Z5059 u84 84),(R (R (R Z7832 u104 104) u118 118) u122 122),Z1064⟩,⟨Z1938,Z5870,Z1938,Z1938⟩,⟨(R u127 Z2849 127),Z6664,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z497,(R (R Z4259 u22 22) u86 86),(R Z7291 u122 122),Z497⟩,⟨Z1319,(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),Z1319,Z1319⟩,⟨(R (R u106 Z2187 106) u122 122),Z6112,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u127 Z3166 127),(R (R Z6762 u68 68) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,Z4692,Z7594,Z690⟩,⟨Z1470,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1470,Z1470⟩,⟨Z2388,(R Z6274 u108 108),Z2388,Z2388⟩,⟨Z3325,(R (R Z6861 u68 68) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R Z7035 u122 122),(R u1 Z91 1)⟩,⟨(R Z885 u22 22),Z4917,(R (R Z7752 u104 104) u118 118),(R Z885 u22 22)⟩,⟨(R u36 Z1825 36),(R Z5751 u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2636 113),Z6548,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,Z7196,(R u79 Z334 79)⟩,⟨Z1181,(R (R Z5082 u22 22) u86 86),Z1181,Z1181⟩,⟨Z1978,(R Z5987 u68 68),Z1978,Z1978⟩,⟨(R u113 Z2952 113),(R Z6695 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4308 u22 22) u86 86) u124 124),Z7349,(R u79 Z543 79)⟩,⟨Z1366,(R Z5280 u84 84),Z1366,Z1366⟩,⟨Z2252,(R Z6152 u108 108),Z2252,Z2252⟩,⟨(R Z3227 u118 118),(R (R Z6788 u68 68) u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z711,Z4742,(R (R Z7626 u108 108) u122 122),Z711⟩,⟨Z1500,(R (R Z5389 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6330 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3420,(R (R Z6881 u68 68) u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z194,Z3739,Z7079,Z194⟩,⟨Z936,(R (R Z4946 u22 22) u86 86),(R (R Z7777 u104 104) u108 108),Z936⟩,⟨Z1871,Z5811,Z1871,Z1871⟩,⟨Z2700,(R Z6584 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4072,(R Z7241 u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1264,(R Z5145 u96 96),Z1264,Z1264⟩,⟨Z2038,(R Z6020 u68 68),Z2038,Z2038⟩,⟨(R u63 Z3025 63),(R Z6720 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z589,(R Z4464 u124 124),Z7392,Z589⟩,⟨Z1396,(R (R Z5314 u22 22) u86 86),Z1396,Z1396⟩,⟨Z2341,Z6190,Z2341,Z2341⟩,⟨(R u127 Z3252 127),(R (R Z6824 u68 68) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4780 u84 84),(R Z7669 u104 104),(R u15 Z730 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R (R Z5415 u22 22) u86 86) u124 124),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2515 49),Z6428,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3493,Z6914,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R Z6996 u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R Z4858 u96 96),Z7706,(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5563,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),Z6480,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z269,Z3794,Z7134,Z269⟩,⟨Z984,(R Z5034 u124 124),(R (R Z7817 u118 118) u122 122),Z984⟩,⟨Z1926,(R Z5855 u124 124),Z1926,Z1926⟩,⟨(R u63 Z2808 63),(R Z6643 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4178,(R Z7272 u104 104),(R Z481 u42 42)⟩,⟨Z1301,(R Z5192 u124 124),Z1301,Z1301⟩,⟨(R u106 Z2112 106),(R Z6084 u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3097,(R Z6748 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z656 79),Z4617,Z7569,(R u79 Z656 79)⟩,⟨Z1423,(R (R Z5343 u22 22) u86 86),Z1423,Z1423⟩,⟨(R u106 Z2375 106),(R Z6232 u122 122),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3273 63),(R (R Z6846 u68 68) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R Z7018 u104 104),(R u1 Z42 1)⟩,⟨(R u79 Z791 79),Z4893,Z7738,(R u79 Z791 79)⟩,⟨Z1809,Z5706,Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R Z6526 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3848,Z7176,(R Z298 u86 86)⟩,⟨(R Z1074 u86 86),(R Z5067 u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1942,(R Z5935 u108 108),Z1942,Z1942⟩,⟨Z2871,(R Z6674 u108 108),Z2871,Z2871⟩⟩,⟨⟨(R u106 Z501 106),(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7300 u104 104),(R u106 Z501 106)⟩,⟨Z1326,(R Z5226 u84 84),Z1326,Z1326⟩,⟨Z2229,Z6124,Z2229,Z2229⟩,⟨Z3188,(R Z6768 u68 68),Z3188,Z3188⟩⟩,⟨⟨Z695,(R Z4704 u124 124),(R Z7600 u108 108),Z695⟩,⟨Z1480,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1480,Z1480⟩,⟨(R u106 Z2392 106),Z6282,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3372,(R (R Z6865 u68 68) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,Z7042,(R u65 Z126 65)⟩,⟨(R Z889 u22 22),(R (R Z4926 u84 84) u96 96),(R Z7760 u108 108),(R Z889 u22 22)⟩,⟨(R u36 Z1829 36),Z5792,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2656,Z6556,Z2656,Z2656⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3986 u22 22) u86 86),Z7219,(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2016,(R Z5995 u68 68),Z2016,Z2016⟩,⟨(R u113 Z2958 113),(R Z6702 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4336,(R Z7357 u108 108),(R u79 Z551 79)⟩,⟨Z1375,(R Z5284 u84 84),Z1375,Z1375⟩,⟨(R u36 Z2262 36),(R Z6162 u118 118),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3233 63),(R (R Z6792 u68 68) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z715,(R (R Z4752 u22 22) u86 86),Z7640,Z715⟩,⟨Z1506,(R (R Z5396 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2477,Z6340,Z2477,Z2477⟩,⟨Z3437,Z6891,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3746,Z7099,(R u1 Z206 1)⟩,⟨Z941,(R (R Z4951 u22 22) u86 86),(R Z7788 u108 108),Z941⟩,⟨Z1893,Z5823,Z1893,Z1893⟩,⟨(R u49 Z2707 49),(R Z6600 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4092,Z7248,(R u1 Z414 1)⟩,⟨Z1282,Z5160,Z1282,Z1282⟩,⟨(R u36 Z2042 36),Z6030,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z3057 127),(R (R Z6724 u68 68) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z603,Z4500,Z7425,Z603⟩,⟨Z1400,(R (R Z5321 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2345,Z6202,Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R Z6830 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4787 u22 22) u86 86),(R Z7678 u108 108),(R u15 Z737 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5420 u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2525 113),Z6440,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3500,Z6962,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29583 ok29583)
