import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (node (lf 1319055) (lf 136351119769646) (lf 1319055) (lf 1319055)) (node (lf 57729259987013) (lf 105014769303588) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200723052) (lf 91269397528596) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13490004103) (lf 12483584058) (lf 13490004103) (lf 13490004103)) (node (lf 15637880969) (lf 123159932829786) (lf 15637880969) (lf 15637880969)) (node (lf 1080987069697294480) (lf 1044942878508122180) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 141303956283577) (lf 882806686598234148) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1224996691971768328) (lf 1116971880478769168) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64324987297813) (lf 900822184887844922) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826911) (lf 801715503818375176) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 6936804531906789441586) (lf 2105473) (lf 2105473))) (node (node (lf 10330428900450345582600) (lf 10469507100) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311925) (lf 9150593986731289870426) (lf 68723839311925) (lf 68723839311925)) (node (lf 15503777959) (lf 846753699786424332) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 108864268189756) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3178857) (lf 1597579) (lf 1597579)) (node (lf 2214797329) (lf 12214435894) (lf 2214797329) (lf 2214797329)) (node (lf 58829174317131) (lf 127556167467044) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443662515) (lf 9002839851673342902292) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476770955) (lf 10939269172) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 9150512897748741242926) (lf 1433647) (lf 1433647)) (node (lf 16443400341) (lf 13556768842) (lf 16443400341) (lf 16443400341)) (node (lf 16846315739) (lf 1044942872669356068) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1008923970718318656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668512) (lf 7231925392399170682888) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248952545) (lf 108863597101106) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959660571) (lf 1134992876326256668) (lf 3959660571) (lf 3959660571)) (node (lf 1564859) (lf 860285394489851912) (lf 1564859) (lf 1564859)) (node (lf 136904835899593) (lf 7231952416195958210572) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 891820484533469252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 10000375941) (lf 10000375941)) (node (lf 352291) (lf 13825065024) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 860290894866645042) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712114419) (lf 9002902902068126203924) (lf 16712114419) (lf 16712114419))) (node (node (lf 9887797105876965343236) (lf 684626313297985552) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466419) (lf 123151745286196) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 884831) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672121417788) (lf 134148203970596) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86321931657363) (lf 83567179104280) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639129) (lf 8265105225299742343240) (lf 12416639129) (lf 12416639129)) (node (lf 1892515) (lf 846751503984590856) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 846777891189915704) (lf 3178765) (lf 3178765))) (node (node (lf 51129237020685) (lf 8265042150715703230492) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613893) (lf 105012755988492) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 882782498953134092) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 13288308806) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 14362001484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714439) (lf 14966784056) (lf 16040714439) (lf 16040714439)) (node (lf 16577880247) (lf 11140382756) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301723143) (lf 123154966773776) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864371) (lf 1080987063388209204) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126021967331803290) (lf 7305541231908302716936) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457138689183988937637950) (lf 11140825126) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12282175639) (lf 927825091357147160) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 1117012562409111628) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 909828287046959160) (lf 3490077) (lf 3490077))) (node (node (lf 846764701413228692) (lf 8855419025868775440412) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 98531217821735768159698950) (lf 765693306889125908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 76973062455308) (lf 7584210991) (lf 7584210991)) (node (lf 3440975) (lf 127557442535506) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 155659) (lf 3342685) (lf 155659) (lf 155659)) (node (lf 1269903) (lf 524340) (lf 1269903) (lf 1269903)) (node (lf 1477237857281687620) (lf 107764957872164) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1974505) (lf 6936777493816350752788) (lf 1974505) (lf 1974505))) (node (node (lf 110511187435657) (lf 1335372) (lf 110511187435657) (lf 110511187435657)) (node (lf 10994520702000933650442) (lf 131956428636256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12470512453668972421186) (lf 909835989198389318) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1153058410315284664) (lf 1098979471933243428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88520417976457) (lf 8265105194513416765456) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 1008908577555447866) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 891787497707962376) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 9002839868166017318962) (lf 8658067521) (lf 8658067521))) (node (node (lf 88520954912905) (lf 117658213859356) (lf 88520954912905) (lf 88520954912905)) (node (lf 139100906021021) (lf 9150666047623862812768) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642341) (lf 76971988254732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 909830484996472892) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 136351656640566) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 11140849702) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846315699) (lf 8560136008302017871892) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 10939367488) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 1008906378532012084) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16376283284) (lf 111057922941002) (lf 16376283284) (lf 16376283284)) (node (lf 16846119099) (lf 1044943972181000228) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013723795) (lf 113259898847256) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1135039055815114816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 9002812823478508863496) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 9002920932959310135346) (lf 3195139) (lf 3195139))) (node (node (lf 10537361555) (lf 9297978754052024352796) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 891787499385962504) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712081641) (lf 828739303424589836) (lf 16712081641) (lf 16712081641)) (node (lf 3277117) (lf 909834884116725828) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 16107044928) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 909832140035276850) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712114405) (lf 909808495837659156) (lf 16712114405) (lf 16712114405))) (node (node (lf 702640716170477700) (lf 702640711002193936) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439150206995) (lf 109956263641140) (lf 32439150206995) (lf 32439150206995)) (node (lf 1794139) (lf 127556167467100) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975676) (lf 7231889380094826070054) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537345173) (lf 1116976278525083672) (lf 10537345173) (lf 10537345173)) (node (lf 136351858475160) (lf 963883575726948428) (lf 136351858475160) (lf 136351858475160)) (node (lf 8929278100447367282850) (lf 107761266884616) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375377) (lf 7453367412465659838520) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280084) (lf 981870486714155036) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940559313576148996) (lf 882782499154460684) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129722662989) (lf 108861046964236) (lf 62129722662989) (lf 62129722662989)) (node (lf 3211591) (lf 1044943972181180486) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13745036271623) (lf 3506559) (lf 13745036271623) (lf 13745036271623)) (node (lf 12282290311) (lf 16643981388) (lf 12282290311) (lf 12282290311)) (node (lf 16174932169) (lf 12819333180) (lf 16174932169) (lf 16174932169)) (node (lf 9150697582724241866934) (lf 882798990016725028) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 819734300642934800) (lf 13892722831) (lf 13892722831)) (node (lf 29140480991253) (lf 1080963973643763766) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332555816989) (lf 8559919828922833928200) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105567) (lf 6936777505910978658346) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 1080947480969445400) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 1135030259721961548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 74774039199752) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 12348915768) (lf 3473695) (lf 3473695))) (node (node (lf 270359) (lf 9298167905236374257692) (lf 270359) (lf 270359)) (node (lf 127008023060679) (lf 891817739512496148) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194319) (lf 747678904554389524) (lf 16175194319) (lf 16175194319)) (node (lf 3162451) (lf 16375513180) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 1564823) (lf 14362001460) (lf 1564823) (lf 1564823)) (node (lf 13490512009) (lf 111057050353700) (lf 13490512009) (lf 13490512009)) (node (lf 7852679219) (lf 97866467393556) (lf 7852679219) (lf 7852679219))) (node (node (lf 1138699) (lf 14631067738) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 138554572243056) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698602707) (lf 108864469696582) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 103360267517988) (lf 2056315) (lf 2056315))) (node (node (lf 1187981) (lf 702645108243398680) (lf 1187981) (lf 1187981)) (node (lf 93696104730988573316399126) (lf 1135017065582231616) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827023) (lf 1098953083654012936) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 846774592655032370) (lf 8657969249) (lf 8657969249))) (node (node (lf 720660063086346376) (lf 136349911810076) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138551150198940) (lf 12818571300) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196222757368004680) (lf 7231871351402665394188) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522863) (lf 12617220156) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 15100813469) (lf 12482871354) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 909832139498405930) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528306159669) (lf 7453367392674450538516) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1155085) (lf 1008916278633300040) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 102258876825652) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 115455097012306) (lf 1761367) (lf 1761367)) (node (lf 70926889492541) (lf 1044946171204288548) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161436819) (lf 136349643374616) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136309) (lf 981894675969966152) (lf 66524279136309) (lf 66524279136309)) (node (lf 106994141370981130044981282) (lf 101164197019656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 11946262578) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 1008892084880932892) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 9127583752) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 103363488743436) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 13154222148) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 113263120072776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59929625468941) (lf 105015306584114) (lf 59929625468941) (lf 59929625468941)) (node (lf 8121147479) (lf 134150351650836) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771370446980) (lf 9664102416) (lf 85771370446980) (lf 85771370446980)) (node (lf 133603213631667) (lf 113254932774964) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 127550597431391) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754468896956) (lf 6936804525309719674918) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1237015) (lf 8855256894083166552088) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 1135020364117164108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 108860778528776) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 882806689282687032) (lf 3522833) (lf 3522833))) (node (node (lf 103914386186389) (lf 1134992876326453276) (lf 103914386186389) (lf 103914386186389)) (node (lf 15369543813) (lf 9396019212) (lf 15369543813) (lf 15369543813)) (node (lf 13429734148749317144652) (lf 909804097791148044) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3490121) (lf 13556875338) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740205138888510980100) (lf 10939990040) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515687) (lf 131955220676686) (lf 1515687) (lf 1515687)) (node (lf 16174932113) (lf 891820491177246788) (lf 16174932113) (lf 16174932113)) (node (lf 113643749955258445950943288) (lf 846774590507466788) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13892706439) (lf 79169937997840) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286613) (lf 981884780365316150) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725987057741) (lf 6567707497755597504520) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056415) (lf 846770194608521258) (lf 2056415) (lf 2056415))) (node (node (lf 1253401) (lf 8265123213309972791320) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 8043744299713359953998) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 6124985642184786214924) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 1044936275868319800) (lf 3227941) (lf 3227941))) (node (node (lf 221207) (lf 100067235512366) (lf 221207) (lf 221207)) (node (lf 118211393151111) (lf 9932890132) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911055) (lf 882786895388770324) (lf 16040911055) (lf 16040911055)) (node (lf 3342675) (lf 127550597431388) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 16643981364) (lf 2214830105) (lf 2214830105)) (node (lf 15638012041) (lf 778276) (lf 15638012041) (lf 15638012041)) (node (lf 7718199347) (lf 9002812830075578630164) (lf 7718199347) (lf 7718199347))) (node (node (lf 2885902347) (lf 16107462768) (lf 2885902347) (lf 2885902347)) (node (lf 1053944579064422562) (lf 95662612414510) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698569875) (lf 108864469827654) (lf 14698569875) (lf 14698569875)) (node (lf 16980599027) (lf 891820483057057828) (lf 16980599027) (lf 16980599027))) (node (node (lf 1204243) (lf 8855139800492854706200) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 123151745384512) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 7305676339897124077576) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050865) (lf 107764085456946) (lf 17249050865) (lf 17249050865))) (node (node (lf 828750302635262088) (lf 85766202359836) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 532543) (lf 860268901815189512) (lf 532543) (lf 532543)) (node (lf 136904835915977) (lf 7453286323483111211020) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 1044938474623041596) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 4630814725) (lf 4630814725)) (node (lf 1008894837687255184) (lf 136351925076026) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053955576127045770) (lf 93464864456746) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 112434676557187077582389300) (lf 882786898073387028) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 42332338626565) (lf 83572547584016) (lf 42332338626565) (lf 42332338626565)) (node (lf 1433745) (lf 5100798004) (lf 1433745) (lf 1433745)) (node (lf 118211661586583) (lf 1826908) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 884772) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944596496389) (lf 8264925054926368129048) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953542169) (lf 1135017065582264392) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876163) (lf 7305757404690416893960) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 9003056040948131495986) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 900805692481929244) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 1044909887320743944) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 9002857861673805905932) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 1044942872938086468) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 56628003266567) (lf 131954818023496) (lf 56628003266567) (lf 56628003266567)) (node (lf 12322920488879339913230) (lf 1098983324385181746) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130791) (lf 1098959680724369428) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973575) (lf 9664299024) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376418857106) (lf 131948912148532) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003407790235) (lf 630578717038575624) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007735) (lf 846767995585265702) (lf 1007735) (lf 1007735))) (node (node (lf 5838659603) (lf 1008889885857677336) (lf 5838659603) (lf 5838659603)) (node (lf 103916399583387) (lf 1117010363385823308) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693605) (lf 909801897694150664) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 891813888537444408) (lf 3424537) (lf 3424537))) (node (node (lf 103914654638221) (lf 8855401011470265925660) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768226848834) (lf 76973062479884) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1957999) (lf 127552744914956) (lf 1957999) (lf 1957999)) (node (lf 3260747) (lf 1044946171472969802) (lf 3260747) (lf 3260747)))) (node (node (node (lf 84122371432583) (lf 10469531676) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637733513) (lf 123159664394326) (lf 15637733513) (lf 15637733513)) (node (lf 131956429406408) (lf 13154902084) (lf 131956429406408) (lf 131956429406408)) (node (lf 13872528070710125199416) (lf 1044932977064558628) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035172900632860393480) (lf 927820693310636048) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 8855446061760190873654) (lf 64325255864341) (lf 64325255864341)) (node (lf 12839492374438441861196) (lf 81372987424776) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2023615) (lf 8560181056392919564330) (lf 2023615) (lf 2023615))) (node (node (lf 10330320810210796666888) (lf 95667980976156) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064504349) (lf 9150593980134220103758) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911047) (lf 7453151215494289850380) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 882808887232200764) (lf 3162407) (lf 3162407))) (node (node (lf 778255) (lf 113261375242286) (lf 778255) (lf 778255)) (node (lf 8486430125394151096454) (lf 1044940126843371540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1974385) (lf 81371108507668) (lf 1974385) (lf 1974385)) (lf 3490135))))) (node (node (node (node (node (lf 90117) (lf 3244381) (lf 90117) (lf 90117)) (node (lf 1564833) (lf 138550143057966) (lf 1564833) (lf 1564833)) (node (lf 40136939708425) (lf 93464864047140) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200723048) (lf 8560036929110215540756) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268778629) (lf 524323) (lf 10268778629) (lf 10268778629)) (node (lf 127555698213000) (lf 131956025983066) (lf 127555698213000) (lf 127555698213000)) (node (lf 131956429357200) (lf 1044942872669577284) (lf 131956429357200) (lf 131956429357200)) (node (lf 136905641238713) (lf 891813885987192868) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956877) (lf 1134986279256686608) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 102259682181178) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794719) (lf 828737101985251336) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 101167015591986) (lf 8658067577) (lf 8658067577))) (node (node (lf 84122774184073) (lf 109961632350236) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311901) (lf 9298167939321234718810) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266164902) (lf 882782497342259212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 891816086486958140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 113261912113206) (lf 4362346521) (lf 4362346521)) (node (lf 58829979639883) (lf 127550328922148) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880275) (lf 7231970434992514236436) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 117658683621428) (lf 13624254603) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 9150593962542034059310) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443285653) (lf 14966931530) (lf 16443285653) (lf 16443285653)) (node (lf 16846315707) (lf 107759387836452) (lf 16846315707) (lf 16846315707))) (node (node (lf 10403094675) (lf 10201071640) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1135026961187029056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 7305712368694143107080) (lf 843877) (lf 843877)) (node (lf 1157563659344281824) (lf 8560181060790966075442) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 6107144219) (lf 819740898383806492) (lf 6107144219) (lf 6107144219)) (node (lf 1564855) (lf 882810539452432392) (lf 1564855) (lf 1564855)) (node (lf 16712016101) (lf 7305739392490930634764) (lf 16712016101) (lf 16712016101)) (node (lf 3391803) (lf 891820485607211076) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 14362001472) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 882810542271004722) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980549875) (lf 111060607123476) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887797112474035109892) (lf 8264825971336519286800) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 32439284441139) (lf 131948912050228) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951382) (lf 1826924) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245757) (lf 127550597431332) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268876947) (lf 900803493190074392) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 8265123239698251857992) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 7305793433487435923464) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 8560136028093227171896) (lf 3244301) (lf 3244301))) (node (node (lf 51131384569877) (lf 9298059818845317169180) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940561512800755778) (lf 76972189581324) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1126030764498567338) (lf 8560172032700990390284) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293509) (lf 127556637229126) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 12282355879) (lf 14630469708) (lf 12282355879) (lf 12282355879)) (node (lf 13893165199) (lf 1044936275599810616) (lf 13893165199) (lf 13893165199)) (node (lf 16577781975) (lf 91265639432228) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 131951059927056) (lf 5301985295) (lf 5301985295)) (node (lf 33538661834789) (lf 837769591349788726) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956382669815962) (lf 7453115184498247565320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 11140956198) (lf 2105595) (lf 2105595))) (node (node (lf 14429659287) (lf 963853888912982040) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109979) (lf 1135026961187029068) (lf 138001260109979) (lf 138001260109979)) (node (lf 15638241477) (lf 9127690248) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 115461069619256) (lf 3522845) (lf 3522845))) (node (node (lf 846764701413228684) (lf 9150566931048665137180) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 118211393167559) (lf 860285395295158292) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449731119) (lf 1044912086612508684) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 14093746258) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 13422362676) (lf 1564827) (lf 1564827)) (node (lf 13490512069) (lf 107758515421220) (lf 13490512069) (lf 13490512069)) (node (lf 2105585) (lf 7231925398996240449556) (lf 2105585) (lf 2105585))) (node (node (lf 13490069641) (lf 1597516) (lf 13490069641) (lf 13490069641)) (node (lf 10994736874783047434250) (lf 136354475212896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470404365078690807826) (lf 945864786217418822) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1121531563521933496) (lf 882808885621522468) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 9731940489) (lf 8855401004873196158992) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 1116994970222952506) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843423) (lf 9127100424) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 7231970451485188653106) (lf 8658034801) (lf 8658034801))) (node (node (lf 101715631349909) (lf 119857237147676) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685099164) (lf 9298240000213807661152) (lf 12685099164) (lf 12685099164)) (node (lf 62129454227529) (lf 1044912086343516172) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440943) (lf 909830486070214716) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 6510092321) (lf 138550679928886) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233316286277107722) (lf 860285396771553322) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16309182643) (lf 846758101054357524) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 13086851136) (lf 13624369291) (lf 13624369291)) (node (lf 11745452199) (lf 1080963973643681844) (lf 11745452199) (lf 11745452199)) (node (lf 134154513055892) (lf 14094426194) (lf 134154513055892) (lf 134154513055892)) (node (lf 9298289549712696230074) (lf 1098987168514752548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161207443) (lf 119856968712216) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1135043453861691456) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 6936804508817045258248) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 115460666966066) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 85767007764508) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 909832137216704520) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175145161) (lf 8560117989505461846028) (lf 16175145161) (lf 16175145161)) (node (lf 3350935) (lf 9002920942854914785348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 1315079680977813508) (lf 16643981376) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59929625468997) (lf 945860937054306354) (lf 59929625468997) (lf 59929625468997)) (node (lf 16980549861) (lf 9932865556) (lf 16980549861) (lf 16980549861))) (node (node (lf 702640716170477700) (lf 702640711807500304) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878454323) (lf 963880277192015924) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133398278219) (lf 127550328922204) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975676) (lf 6936777503711955402790) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268876933) (lf 819738699360550936) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 981897974504865868) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 882780299929878536) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 107764488110136) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280076) (lf 1008892084881031196) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512599404548) (lf 891817738975625228) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930637) (lf 8560181039900245147660) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260743) (lf 1044943972449714246) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13745036271621) (lf 3539327) (lf 13745036271621) (lf 13745036271621)) (node (lf 15503646887) (lf 16912449612) (lf 15503646887) (lf 15503646887)) (node (lf 13893181585) (lf 105015977672764) (lf 13893181585) (lf 13893181585)) (node (lf 2039929) (lf 11408850980) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 79169132593168) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412517) (lf 1116992771199598646) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718605901) (lf 630578721870413832) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105535) (lf 7231952432688632627242) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 1116976278525280280) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 1117024657037197388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274567) (lf 1044909887589253128) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 134152767569976) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 9298239962830412316700) (lf 270351) (lf 270351)) (node (lf 118210990497927) (lf 909832138022010900) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194287) (lf 801722100888141844) (lf 16175194287) (lf 16175194287)) (node (lf 3195219) (lf 15570141288) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 1826967) (lf 14630469684) (lf 1826967) (lf 1826967)) (node (lf 15638012101) (lf 115461539381284) (lf 15638012101) (lf 15638012101)) (node (lf 7986896947) (lf 801722103706828820) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885787659) (lf 15033172003) (lf 2885787659) (lf 2885787659)) (node (lf 129204361715851) (lf 138555109113976) (lf 129204361715851) (lf 129204361715851)) (node (lf 16309215443) (lf 108858027245638) (lf 16309215443) (lf 16309215443)) (node (lf 8389615707) (lf 1044938474622779428) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715081) (lf 702645109048705048) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 113254932774976) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 7231871349203642138632) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 8560136024794692288562) (lf 8657969217) (lf 8657969217))) (node (node (lf 828750302635278484) (lf 138548935098396) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138551150198940) (lf 134153237332063) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196226605860044872) (lf 91268860657676) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162419) (lf 127555966140476) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3260781) (lf 4630618117) (lf 4630618117)) (node (lf 10805780625) (lf 113262180548666) (lf 10805780625) (lf 10805780625)) (node (lf 129207314768011) (lf 12819185706) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727597867061) (lf 107762072190996) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944059559947) (lf 138546787221539) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040452263) (lf 900822184887795764) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 1044950569250971730) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366109) (lf 111057922768932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7748434236364146507923) (lf 138548666662936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 1008916274136842312) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 8560117987306438590472) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 134152364916786) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 1080949679992602652) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 105012488011784) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 846753701934104588) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 134153572876356) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 117661166649416) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 97862910967858) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 81371108966420) (lf 8121147447) (lf 8121147447))) (node (node (lf 85771571798148) (lf 100065222246416) (lf 85771571798148) (lf 85771571798148)) (node (lf 837769598262853778) (lf 117653516156980) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357895706) (lf 1099005865245966440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 101166210285606) (lf 1056887) (lf 1056887))) (node (node (lf 3691192343) (lf 9150404799263056248856) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 981902372551442508) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258149) (lf 891787499184635912) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 9002893914660080746552) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186381) (lf 7896134290838605381660) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 14966423564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429788193594314408012) (lf 9002920912068589207564) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3162443) (lf 134153975529546) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205143286557491204) (lf 89620398735384) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368201) (lf 136353267253326) (lf 1368201) (lf 1368201)) (node (lf 16175079625) (lf 891820484734795844) (lf 16175079625) (lf 16175079625)) (node (lf 13872528070710259515448) (lf 891810587452260388) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13892968591) (lf 1008885487811166224) (lf 13892968591) (lf 13892968591)) (node (lf 64325524332597) (lf 1008906378532192310) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555702301) (lf 7231790284410349322248) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056383) (lf 7305793452179133595690) (lf 2056383) (lf 2056383))) (node (node (lf 13745439023113) (lf 8855446045267516456984) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026805) (lf 8265105228598277226574) (lf 35738222026805) (lf 35738222026805)) (node (lf 16577798375) (lf 6567707499954620760076) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 7305793462074738245692) (lf 3260709) (lf 3260709))) (node (node (lf 221199) (lf 11677466670) (lf 221199) (lf 221199)) (node (lf 127007486173319) (lf 14966489108) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911023) (lf 891794094777729044) (lf 16040911023) (lf 16040911023)) (node (lf 3359063) (lf 1099005860212703324) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 2214830097) (lf 16912449588) (lf 2214830097) (lf 2214830097)) (node (lf 1044945627757707400) (lf 1826852) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577896691) (lf 6936804515414115024916) (lf 16577896691) (lf 16577896691))) (node (node (lf 5033517067) (lf 16644333688) (lf 5033517067) (lf 5033517067)) (node (lf 1053937981793255562) (lf 1116988373153087534) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929206034056095482002) (lf 1098987173548294214) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 909834881834975268) (lf 16980599019) (lf 16980599019))) (node (node (lf 3422724115) (lf 9150287705672744402968) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 131948912148544) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 93467615510536) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 8560172053591711318066) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269787) (lf 85767007666204) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 666607518017028104) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 97865930522636) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 103361341521980) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 9463472261) (lf 9463472261)) (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (node (lf 1053962173196812426) (lf 105014769844266) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13724918087124272316468) (lf 9002893894868871446548) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 42333143965709) (lf 684626311687372816) (lf 42333143965709) (lf 42333143965709)) (node (lf 1974447) (lf 113254932676660) (lf 1974447) (lf 1974447)) (node (lf 135804116164759) (lf 15570821224) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419804) (lf 16375513124) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 29139004497941) (lf 9150368770466037219352) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023605) (lf 7896134315027861192776) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876131) (lf 103363220307976) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 1098976173398786098) (lf 3260681) (lf 3260681))) (node (node (lf 8043618171440365453450) (lf 7600959364060951412764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 105012488142856) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 7305793435686459179020) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 9003056050843736145988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 136352864600136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893198023) (lf 882810542673657912) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 765703198936973348) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154255887) (lf 113259361976336) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 138546787221556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126021967331868874) (lf 6789032397843495747592) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1007727) (lf 846767996659007526) (lf 1007727) (lf 1007727))) (node (node (lf 5838921751) (lf 1080947480969347096) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 1135024762163740748) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 909801898767892488) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 111063023042616) (lf 3473689) (lf 3473689))) (node (node (lf 103914386137229) (lf 9150548916650155622428) (lf 103914386137229) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 1098983321835044876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211051) (lf 9396125708) (lf 7584211051) (lf 7584211051)) (node (lf 3342667) (lf 9003056054142271029322) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9731907719) (lf 11678277678) (lf 9731907719) (lf 9731907719)) (node (lf 1515657) (lf 131955757547606) (lf 1515657) (lf 1515657)) (node (lf 123159128375440) (lf 13154115652) (lf 123159128375440) (lf 123159128375440)) (node (lf 136905775554793) (lf 97863783039012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224988445433233416) (lf 963849490866470928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 33538661720085) (lf 9150593966940080570422) (lf 33538661720085) (lf 33538661720085)) (node (lf 12839366271999406604316) (lf 8559955857719852957704) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1958111) (lf 11409260586) (lf 1958111) (lf 1958111))) (node (node (lf 10330428900450345598996) (lf 10469408796) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860085) (lf 8855446079352376918102) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 8560172059089269456956) (lf 3211559) (lf 3211559))) (node (node (lf 86441664369572614215221262) (lf 117659421818926) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466154191170060422) (lf 105013293449236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856946281) (lf 1098959680723779604) (lf 62129856946281) (lf 62129856946281)) (lf 3539287))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 155653) (lf 155653)) (node (lf 1826977) (lf 12214255668) (lf 1826977) (lf 1826977)) (node (lf 57729259986953) (lf 105015306240036) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200706664) (lf 93468420816916) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13490004101) (lf 1335360) (lf 13490004101) (lf 13490004101)) (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 107759388057668) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284712) (lf 12348489764) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731956873) (lf 7896134284241535614992) (lf 9731956873) (lf 9731956873)) (node (lf 93091568007182266614972436) (lf 900822185156345914) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 778331) (lf 846751500763168776) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 828760194145517618) (lf 8658067569) (lf 8658067569))) (node (node (lf 101715094462613) (lf 10469605404) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723570810909) (lf 9298239996915272777818) (lf 68723570810909) (lf 68723570810909)) (node (lf 1908841) (lf 909804095509135372) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 8560181066288524214332) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1089541) (lf 3228009) (lf 1089541) (lf 1089541)) (node (lf 6509830169) (lf 123157516910646) (lf 6509830169) (lf 6509830169)) (node (lf 99740291233317385855918146) (lf 12818677796) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880243) (lf 103364025614356) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 123156241842228) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 100059853537332) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16376283332) (lf 111057050501194) (lf 16376283332) (lf 16376283332)) (node (lf 16846250203) (lf 1098986069003108388) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013707411) (lf 109961363914776) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1080987063388209216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 97865662087176) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 9002902918560800620594) (lf 3162371) (lf 3162371))) (node (node (lf 3959644179) (lf 819740899189112860) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 882780300131205128) (lf 1564847) (lf 1564847)) (node (lf 15638241481) (lf 7453313345080875483148) (lf 15638241481) (lf 15638241481)) (node (lf 3440955) (lf 111063828348996) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3178869) (lf 13221666949) (lf 13221666949)) (node (lf 1368227) (lf 14630469696) (lf 1368227) (lf 1368227)) (node (lf 59929625469003) (lf 882803389875388466) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104933028069) (lf 909808494763917332) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321394720907) (lf 9150269686876188377104) (lf 86321394720907) (lf 86321394720907)) (node (lf 30240126951443) (lf 136347495432244) (lf 30240126951443) (lf 30240126951443)) (node (lf 1108007568553853078) (lf 16376127604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224719037) (lf 1099005860212703268) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537312403) (lf 1008889885857579032) (lf 10537312403) (lf 10537312403)) (node (lf 136901614297241) (lf 9298140907827865796680) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925283) (lf 7453367386077380771848) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 9002857885863061717048) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569869) (lf 927827290380402716) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953832472922519257092) (lf 860280996711710732) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129722712141) (lf 882782500026875916) (lf 62129722712141) (lf 62129722712141)) (node (lf 3342661) (lf 13288439878) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745419399) (lf 15033172044) (lf 11745419399) (lf 11745419399)) (node (lf 8781650092016033906830) (lf 105015709368376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781943) (lf 91266713174052) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 136349106503696) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834773) (lf 100060658925622) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555817037) (lf 76974940848136) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105591) (lf 134151559610406) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 981868287690899480) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 1080987063388209228) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547845) (lf 134149546344456) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 12348784696) (lf 3359007) (lf 3359007))) (node (node (lf 846763051944411276) (lf 8855446047466539712540) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127007486189767) (lf 801722103908155412) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194347) (lf 9003056020057410568204) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 15570108508) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 1826971) (lf 622644) (lf 1826971) (lf 1826971)) (node (lf 110514274869385) (lf 108864469516324) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990771) (lf 7305712375291212873748) (lf 1990771) (lf 1990771))) (node (node (lf 13490135177) (lf 13825761358) (lf 13490135177) (lf 13490135177)) (node (lf 10994736881380117200906) (lf 138553498501216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512451469747699730) (lf 13289119814) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153058410315186360) (lf 909830483788398628) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 9731940489) (lf 9298122862643030704144) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 109956263641152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 1044909887320260616) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 7453331380370105925682) (lf 8658034785) (lf 8658034785))) (node (node (lf 101715094446217) (lf 123155772080156) (lf 101715094446217) (lf 101715094446217)) (node (lf 16912982202) (lf 9298276029010826690656) (lf 16912982202) (lf 16912982202)) (node (lf 66528037642313) (lf 76973061996556) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457327) (lf 9002920938456868274236) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (node (lf 10805813401) (lf 12482773050) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 882798991828877354) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 9002857866071852417044) (lf 2007157) (lf 2007157))) (node (node (lf 13624500363) (lf 119857706909760) (lf 13624500363) (lf 13624500363)) (node (lf 11745452175) (lf 1116992771199516724) (lf 11745452175) (lf 11745452175)) (node (lf 134154513055892) (lf 14093639762) (lf 134154513055892) (lf 134154513055892)) (node (lf 2072701) (lf 13556596772) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 123155503644696) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 927851479636213832) (lf 35737953558581) (lf 35737953558581)) (node (lf 942187) (lf 7231952413996934955016) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 11946131506) (lf 3252619) (lf 3252619))) (node (node (lf 12550643867) (lf 963856087936139292) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 945830694914506760) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16712016073) (lf 828739304498331660) (lf 16712016073) (lf 16712016073)) (node (lf 3375425) (lf 13154091076) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 1315106070263537698) (lf 16912449600) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 51132458639373) (lf 12819251250) (lf 51132458639373) (lf 51132458639373)) (node (lf 1135043461982863588) (lf 127553281785876) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 79174300680324) (lf 8264843985735028801552) (lf 79174300680324) (lf 79174300680324)) (node (lf 92487031319405306755432466) (lf 1008916274136809524) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 67626206978131) (lf 7248535644) (lf 67626206978131) (lf 67626206978131)) (node (lf 140754468946108) (lf 97867675353126) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 10537312389) (lf 819738700165857304) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487979) (lf 1008919572671742028) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 8560172030501967134728) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 882806688208945208) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736230924) (lf 1080949679992700956) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369576645) (lf 909832137485139980) (lf 15369576645) (lf 15369576645)) (node (lf 110016824881924623630630988) (lf 111060070252556) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293511) (lf 13556744266) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852274697) (lf 1335363) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059360903) (lf 117661569302606) (lf 100617059360903) (lf 100617059360903)) (node (lf 16175079631) (lf 103360469106748) (lf 16175079631) (lf 16175079631)) (node (lf 66528306077753) (lf 1044928579017981988) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706443) (lf 79169937899536) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 1135007169977516086) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398229021) (lf 9002641686692668473352) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 101166478721066) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 1134990677303197720) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 1135039055815114828) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274535) (lf 9003056017858387312648) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 101162318266424) (lf 3178789) (lf 3178789))) (node (node (lf 516129) (lf 9298275991627431346204) (lf 516129) (lf 516129)) (node (lf 127007083520135) (lf 909808494965243924) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943823) (lf 828743699055018004) (lf 16040943823) (lf 16040943823)) (node (lf 3227987) (lf 134155988795496) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 8191210140627507527822) (lf 15033172020) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490495625) (lf 115455096930340) (lf 13490495625) (lf 13490495625)) (node (lf 8255332435) (lf 8560090972305744085012) (lf 8255332435) (lf 8255332435))) (node (node (lf 5033271307) (lf 15033720928) (lf 5033271307) (lf 5033271307)) (node (lf 129205167022219) (lf 95661807009838) (lf 129205167022219) (lf 129205167022219)) (node (lf 14430134419) (lf 1044943978019749958) (lf 14430134419) (lf 14430134419)) (node (lf 8389615675) (lf 103361341259812) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187977) (lf 702645109854011416) (lf 1187977) (lf 1187977)) (node (lf 101717107957911) (lf 117653516156992) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585337444088922204) (lf 747672312182259720) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8657838145) (lf 9002857882564526833714) (lf 8657838145) (lf 8657838145))) (node (node (lf 828746454143238280) (lf 783712102170083356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16912982172) (lf 860264503768612872) (lf 16912982172) (lf 16912982172)) (node (lf 13282196226605860028488) (lf 747674510131773452) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3227955) (lf 12617351228) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 15100813465) (lf 123157785346106) (lf 15100813465) (lf 15100813465)) (node (lf 1053962173398212802) (lf 14966669354) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528306044981) (lf 882786896999645204) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 42332338626571) (lf 138546787221571) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040452239) (lf 1135009369000722484) (lf 16040452239) (lf 16040452239)) (node (lf 12618104422856248573974) (lf 1564764) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366077) (lf 753700) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1220629) (lf 783709901536215064) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 1080973869248512072) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 828737105475076104) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 97863783383090) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 1116978477548437532) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 74773166784520) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 8560136003903971360780) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 1044942872669552708) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 119860189937736) (lf 1368103) (lf 1368103)) (node (lf 12322848423038629232654) (lf 1044940128856637490) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986667575) (lf 1044916484659019796) (lf 7986667575) (lf 7986667575))) (node (node (lf 1171471) (lf 9664200720) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 119852807847988) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855819) (lf 134153237332076) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056879) (lf 7231970444888118886438) (lf 1056879) (lf 1056879))) (node (node (lf 5838675991) (lf 900803493190172696) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648923) (lf 1008923970718318668) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 891787500258377736) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 108863999754296) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 8043744272225569259548) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 76972190040076) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590604) (lf 115458116829196) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3195211) (lf 1044946171204436042) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205143287027277830) (lf 1008895936929988632) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1908903) (lf 138552290541646) (lf 1908903) (lf 1908903)) (node (lf 15101141137) (lf 909834883244310596) (lf 15101141137) (lf 15101141137)) (node (lf 13872496543863466164280) (lf 11945787428) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7600842263877932630150) (lf 1116971880478670864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 1116992771199696950) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057693) (lf 7305577260705321746440) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 107763548586026) (lf 2023663) (lf 2023663))) (node (node (lf 31337759285257) (lf 9298167903037351002136) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 8855401038958056620110) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257863) (lf 6789068428839538032652) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 7453367414664683094076) (lf 3309861) (lf 3309861))) (node (node (lf 188431) (lf 109962840309806) (lf 188431) (lf 188431)) (node (lf 8486466157489772093634) (lf 105013293318164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040714415) (lf 9932406804) (lf 16040714415) (lf 16040714415)) (node (lf 3424599) (lf 1099005860212736104) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 4362346525) (lf 12214337590) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 12818546724) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 101165002326036) (lf 16846332147) (lf 16846332147))) (node (node (lf 9597722763) (lf 16644595832) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578863022218) (lf 7600959373956556062766) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443400389) (lf 945866978798223434) (lf 16443400389) (lf 16443400389)) (node (lf 16980599003) (lf 13153894436) (lf 16980599003) (lf 16980599003))) (node (node (lf 5570207763) (lf 95667712540696) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 136347495530560) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 8560054936911655288840) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018097) (lf 882803390747803698) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946378259) (lf 981870486713958428) (lf 1946378259) (lf 1946378259)) (node (lf 516151) (lf 105012487553032) (lf 516151) (lf 516151)) (node (lf 15638257865) (lf 9002812825677532119052) (lf 15638257865) (lf 15638257865)) (node (lf 3506487) (lf 1098981670956793916) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 13422362688) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 1098983323848310826) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936101522781798452) (lf 108861583835156) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 42333143932933) (lf 6715299469142098378768) (lf 42333143932933) (lf 42333143932933)) (node (lf 1974417) (lf 117653516058676) (lf 1974417) (lf 1974417)) (node (lf 135804116066455) (lf 15570108511) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419772) (lf 127550328897572) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182836929063844724740) (lf 9297942723055982067736) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 8265069196502723313736) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925351) (lf 846751502910849032) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 7231970454783723536440) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 7896107269240841109532) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 1098983321566609416) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 7453367388276404027404) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 1098986069003436100) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912193109418018) (lf 138551887888456) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16040714443) (lf 12348547128) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 801731996492808228) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 117657408552976) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286643) (lf 1008919572671742004) (lf 33538930286643) (lf 33538930286643)) (node (lf 999919527894007962) (lf 6936606350433440595976) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 974959) (lf 107763280150566) (lf 974959) (lf 974959))) (node (node (lf 10268893331) (lf 1116976278525181976) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393243) (lf 1008926169741606988) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852564517) (lf 115457848393736) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 909828285973217336) (lf 3490073) (lf 3490073))) (node (node (lf 6936696433977169445004) (lf 9298122869240100470812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 98531217785703672605851654) (lf 105013292859412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 134149814779916) (lf 7584211047) (lf 7584211047)) (node (lf 3359055) (lf 1098989367538319434) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10268778631) (lf 1335348) (lf 10268778631) (lf 10268778631)) (node (lf 1908921) (lf 136353804124246) (lf 1908921) (lf 1908921)) (node (lf 131955221397648) (lf 14966882372) (lf 131955221397648) (lf 131955221397648)) (node (lf 136905775554745) (lf 1098976173398310948) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1224996691971784716) (lf 981863889644388368) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 64325524299813) (lf 9150666024534118629430) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492374438441861148) (lf 9002677715489687502856) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958079) (lf 127554758180906) (lf 1958079) (lf 1958079))) (node (node (lf 10330428896601853558792) (lf 100066027552796) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 9150593984532266614870) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781959) (lf 8559955859918876213260) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 882808888305942588) (lf 3227943) (lf 3227943))) (node (node (lf 1319067) (lf 123156980039726) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 81371108990996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186217) (lf 6567788569145960087572) (lf 70926084186217) (lf 70926084186217)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3293533) (lf 286725) (lf 286725)) (node (lf 1269911) (lf 12482723892) (lf 1269911) (lf 1269911)) (node (lf 57729259970569) (lf 105015977410596) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974511) (lf 8560054943508725055508) (lf 1974511) (lf 1974511))) (node (node (lf 10268844169) (lf 548928) (lf 10268844169) (lf 10268844169)) (node (lf 58827831894059) (lf 138553095848026) (lf 58827831894059) (lf 58827831894059)) (node (lf 63227757748243) (lf 1098986074036666436) (lf 63227757748243) (lf 63227757748243)) (node (lf 9445854497302812360888) (lf 101161244229668) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187983) (lf 8043744265628499492880) (lf 1187983) (lf 1187983)) (node (lf 93091568025198314593222676) (lf 9298059835337991585850) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778327) (lf 882780298319003656) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 8560118010396182773810) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715094462601) (lf 113260167282716) (lf 101715094462601) (lf 101715094462601)) (node (lf 11658900734477227950108) (lf 9298276025712291807322) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 66528037642343) (lf 9395535884) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309867) (lf 111063291478076) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3260777) (lf 872488965) (lf 872488965)) (node (lf 4362346513) (lf 131953610063926) (lf 4362346513) (lf 4362346513)) (node (lf 99739700883462732043010058) (lf 12819152934) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846315731) (lf 846758099980615700) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 102265520652346) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594819598) (lf 100060658843700) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14094467220) (lf 111063493083210) (lf 14094467220) (lf 14094467220)) (node (lf 16846250171) (lf 13288128548) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161191059) (lf 10201169944) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1117024657037197376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 8560090965708674318344) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 111062620389426) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 9150404801462079504412) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 891817738707189768) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803273) (lf 101164465455116) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506491) (lf 909834883042984004) (lf 3506491) (lf 3506491)))) (node (node (node (lf 882786900221427845) (lf 3277173) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400995) (lf 15033172032) (lf 1400995) (lf 1400995)) (node (lf 51132458688525) (lf 891817741525762098) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980582645) (lf 8560199058696801173524) (lf 16980582645) (lf 16980582645))) (node (node (lf 86321394720901) (lf 85771570872336) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225610018867) (lf 138546787123252) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798001593970114710) (lf 16375513183) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754468946164) (lf 134148204101668) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 86321931657349) (lf 1080947480969248792) (lf 86321931657349) (lf 86321931657349)) (node (lf 16711622809) (lf 9150593976835685220424) (lf 16711622809) (lf 16711622809)) (node (lf 1990819) (lf 7748515291257270468616) (lf 1990819) (lf 1990819)) (node (lf 3326221) (lf 7305793459875714990136) (lf 3326221) (lf 3326221))) (node (node (lf 85835946946058649289785356) (lf 963856087936237596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 97926681079912863791333380) (lf 860285394758287372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478797) (lf 9002893890470824935436) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162439) (lf 134153707094086) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 16107044940) (lf 15503581351) (lf 15503581351)) (node (lf 15101190345) (lf 882808887433527356) (lf 15101190345) (lf 15101190345)) (node (lf 16577650871) (lf 1098969576328445988) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 138548129792016) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299827) (lf 1008906378532094006) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725987057755) (lf 630578720796672008) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 9003056034351061729318) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 1008889885857775640) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 1117015860944044108) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 134155989721284) (lf 1044909887320719368) (lf 134155989721284) (lf 134155989721284)) (node (lf 3408159) (lf 127555697705016) (lf 3408159) (lf 3408159))) (node (node (lf 846764701413179532) (lf 9150593952646429409308) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 113812943986823) (lf 860290892853379092) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175194343) (lf 1098955282677858316) (lf 16175194343) (lf 16175194343)) (node (lf 3539279) (lf 884828) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 1237135) (lf 13825065012) (lf 1237135) (lf 1237135)) (node (lf 15638012103) (lf 111063492804644) (lf 15638012103) (lf 15638012103)) (node (lf 7852679251) (lf 7453286327881157722132) (lf 7852679251) (lf 7852679251))) (node (node (lf 7379382255801213173892) (lf 14362632278) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816082649227) (lf 136355548954736) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668770955282) (lf 13288333382) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1153058410180968632) (lf 12616957988) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10805715085) (lf 85772107743256) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 1008916274136809536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 74774038741000) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 103366038880306) (lf 8658034753) (lf 8658034753))) (node (node (lf 6789122479188201341064) (lf 131951865233436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138551150198940) (lf 9298276037806919712880) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282160193960349040712) (lf 6567788564747913576460) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506479) (lf 115461338054716) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 109963645616186) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 891817740988891178) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867123) (lf 7305793440084505690132) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7453250302387237781643) (lf 123156241842240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 1135007169977434164) (lf 16040452267) (lf 16040452267)) (node (lf 16376168596) (lf 14966997074) (lf 16376168596) (lf 16376168596)) (node (lf 68727732084845) (lf 111056849027108) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14161240211) (lf 131951596797976) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 963880277192048712) (lf 31339772813337) (lf 31339772813337)) (node (lf 942115) (lf 7305739390291907379208) (lf 942115) (lf 942115)) (node (lf 3285391) (lf 127555295051826) (lf 3285391) (lf 3285391))) (node (node (lf 14698127515) (lf 981870486714056732) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 12818907144) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9150666052579048063176) (lf 7231970430594467725324) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408193) (lf 127556503011396) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 1315106069256880132) (lf 13422395464) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928551661581) (lf 11946156082) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023543) (lf 9932996628) (lf 2023543) (lf 2023543))) (node (node (lf 85771571798154) (lf 95667175669776) (lf 85771571798154) (lf 85771571798154)) (node (lf 102816619585683) (lf 1135017065582231604) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961290) (lf 127556167499880) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 139105000128700) (lf 801732000385220646) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 702645114753925252) (lf 8264961083723387158552) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 94905178124558541550665754) (lf 1117005965339246668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 882780301003620360) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 8560172056890246201400) (lf 3490065) (lf 3490065))) (node (node (lf 86322065875085) (lf 1116978477548535836) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495621) (lf 12818939916) (lf 13490495621) (lf 13490495621)) (node (lf 13429788193594314408036) (lf 909804096717406220) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 127556905664586) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9739988966106397196292) (lf 10939924496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 123159127523406) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15101190289) (lf 1044938474623066172) (lf 15101190289) (lf 15101190289)) (node (lf 13872528070710259515496) (lf 828760191729549348) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11745222791) (lf 1008885487811067920) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286629) (lf 900819986133090358) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718605853) (lf 666607514057605128) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 7453331375972059414570) (lf 2056431) (lf 2056431))) (node (node (lf 7896026202252887867526) (lf 7896134288639582126104) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 1135043453861691468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 666609713080860684) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 1098979471933538360) (lf 3195173) (lf 3195173))) (node (node (lf 778273) (lf 11677368366) (lf 778273) (lf 778273)) (node (lf 127008023109831) (lf 12819005460) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943791) (lf 846758097832935444) (lf 16040943791) (lf 16040943791)) (node (lf 3277139) (lf 16375513196) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 16107044916) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 1564708) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255332403) (lf 801722104780570644) (lf 8255332403) (lf 8255332403))) (node (node (lf 2885804043) (lf 15033172035) (lf 2885804043) (lf 2885804043)) (node (lf 837765199679471754) (lf 837765193303277614) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16309248211) (lf 1044943972181205062) (lf 16309248211) (lf 16309248211)) (node (lf 8255135803) (lf 1098981670956531748) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319057) (lf 8264843990133075312664) (lf 1319057) (lf 1319057)) (node (lf 135802102669491) (lf 119852807848000) (lf 135802102669491) (lf 135802102669491)) (node (lf 1585320401457348640) (lf 7231889363602151653384) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050873) (lf 7305793456577180106802) (lf 17249050873) (lf 17249050873))) (node (node (lf 828750302635278472) (lf 819740897712701468) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564735) (lf 630578720997998600) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 6936777489418304241676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 134153036005436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 15100813457) (lf 131953878499386) (lf 15100813457) (lf 15100813457)) (node (lf 981897982089117834) (lf 105014769713194) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13724936103172250681444) (lf 8560172037099036901396) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 42333143932939) (lf 5756068777307456864272) (lf 42333143932939) (lf 42333143932939)) (node (lf 8781505959233624260750) (lf 109955995140148) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 778332) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 15570108452) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944596496403) (lf 783709902341521432) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136281) (lf 1117002666804346952) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 7231970428395444469768) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 1098976173398655026) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 1134992876326354972) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 1044940126038065160) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 846753703007846412) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 107759388033092) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 30239724199943) (lf 123158724870216) (lf 30239724199943) (lf 30239724199943)) (node (lf 12322920488879339945998) (lf 105015306715186) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712130803) (lf 9003056024455457079316) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140973579) (lf 109960827043856) (lf 1140973579) (lf 1140973579)) (node (lf 1089971177395601554) (lf 123151745384500) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410684874907) (lf 5460866824533992112136) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056863) (lf 103365233573926) (lf 1056863) (lf 1056863))) (node (node (lf 3691175955) (lf 83567984508952) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393267) (lf 1080981565829988428) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693637) (lf 111059801817096) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 8560181064089500958776) (lf 3293461) (lf 3293461))) (node (node (lf 103914654638229) (lf 8265105201110486532124) (lf 103914654638229) (lf 103914654638229)) (node (lf 47834058006599) (lf 1044940126306500620) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788193594314358860) (lf 9395994636) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3244363) (lf 111057922916426) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205143287027277828) (lf 10940022812) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416508041) (lf 119861129461846) (lf 12416508041) (lf 12416508041)) (node (lf 16175079569) (lf 945863680263340100) (lf 16175079569) (lf 16175079569)) (node (lf 13872528070710259417144) (lf 97862709297188) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1187857) (lf 900799095412162576) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 8265123229802647207990) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718491165) (lf 7453151213295266594824) (lf 68725718491165) (lf 68725718491165)) (node (lf 2023647) (lf 8560172049193664806954) (lf 2023647) (lf 2023647))) (node (node (lf 84626873552489231146975240) (lf 9298239960631389061144) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 9298122896727891165262) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257831) (lf 7231790286609372577804) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 107764756545596) (lf 3326245) (lf 3326245))) (node (node (lf 778263) (lf 11677564974) (lf 778263) (lf 778263)) (node (lf 7896134315035445444742) (lf 81370236551188) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855513644349823500462) (lf 1044916484390027284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473751)))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (node (lf 6509830173) (lf 109963377180726) (lf 6509830173) (lf 6509830173)) (node (lf 50033081294923) (lf 6376095780) (lf 50033081294923) (lf 50033081294923)) (node (lf 16443662547) (lf 828743701471100948) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403029131) (lf 16912769148) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 1008901980485681198) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14161584277) (lf 13557555274) (lf 14161584277) (lf 14161584277)) (node (lf 16980598971) (lf 107758314094628) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570453523) (lf 10200973336) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418967) (lf 138546787221568) (lf 135801968418967) (lf 135801968418967)) (node (lf 17248821409) (lf 6936777487219280986120) (lf 17248821409) (lf 17248821409)) (node (lf 17249018081) (lf 9002893911361545863218) (lf 17249018081) (lf 17249018081))) (node (node (lf 1946378251) (lf 1008892084880834588) (lf 1946378251) (lf 1946378251)) (node (lf 516143) (lf 860280996443275272) (lf 516143) (lf 516143)) (node (lf 136905372803301) (lf 6936804511016068513804) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 108864805060676) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 319523) (lf 622656) (lf 319523) (lf 319523)) (node (lf 51132458688581) (lf 860288695843356722) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104933028083) (lf 8560181044298291658772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887580933094851559428) (lf 684626312492679184) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16107552912) (lf 119852807749684) (lf 16107552912) (lf 16107552912)) (node (lf 1108007568553951430) (lf 1564780) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658288700) (lf 7248511012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182836931262867980292) (lf 819738698689445912) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023577) (lf 8043744296414825070664) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990887) (lf 8560136001704948105224) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 103366441533496) (lf 3326217) (lf 3326217))) (node (node (lf 33537050976269) (lf 8043681221830785957916) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728707) (lf 860268902083624972) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 107761535320076) (lf 16846250155) (lf 16846250155)) (node (lf 3227973) (lf 115462009143366) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 13825065036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893197967) (lf 12819300408) (lf 13893197967) (lf 13893197967)) (node (lf 16577880279) (lf 846767993437601828) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723147) (lf 119856431841296) (lf 5301723147) (lf 5301723147)) (node (lf 31339638579237) (lf 1008926169741606964) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021967331868826) (lf 7231754255613330292744) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 909407) (lf 891803992932794406) (lf 909407) (lf 909407))) (node (node (lf 10268893319) (lf 8265042148516679974936) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 1080983764853276748) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 9127559176) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 8560199078488010473528) (lf 3391773) (lf 3391773))) (node (node (lf 720662262378037388) (lf 8265123215508996046876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821732469624815622) (lf 81370236092436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 1044912086343974924) (lf 7584211023) (lf 7584211023)) (node (lf 3408207) (lf 14093615186) (lf 3408207) (lf 3408207)))) (node (node (node (lf 110511187370119) (lf 12215148598) (lf 110511187370119) (lf 110511187370119)) (node (lf 1908873) (lf 138552827412566) (lf 1908873) (lf 1908873)) (node (lf 131956429406352) (lf 107758515617860) (lf 131956429406352) (lf 131956429406352)) (node (lf 141303956283625) (lf 846777889042399268) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1224996691971784712) (lf 1080943082922934288) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299797) (lf 9298276005921082507318) (lf 64325524299797) (lf 64325524299797)) (node (lf 12839492372788972978204) (lf 765686706262540296) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 9445859000902036996286) (lf 9003056036550084984874) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428900450345598984) (lf 102265050841116) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738221977629) (lf 8855446081551400173658) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781927) (lf 666609717912698892) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 9002893916859104002108) (lf 3309863) (lf 3309863))) (node (node (lf 1319063) (lf 131953073193006) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 1098983322371915796) (lf 1646665) (lf 1646665)) (node (lf 1657386792662171752) (lf 7231871355800711905300) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p31142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x369c01380ad1dda41447b5854b1d0a3da42da82e10ee21cb44188f65049f1acc22885d4800f41447b5853b0a7214dc2998c5f000e005c00e8091049e14ac296852f0c1e18447b18f0320923d2c742905f1eb602b40518eed1b4e00c4827876d0e4e1de43c1828d04e60d2c76982db061209840288f55081a0fec25c84b7064d417e00390491e960f3481a504987821d52630d0150f751d5682885850acd093e7b4824f1d090f0e1d883c2849f001c82885850ace093c20a90348e5f20b442b881a849f3d6c12782731da5093e00380a31b4e00c40568eed0b6a16148288567047a005c2a585390a6615b4170876d0e4e206c29883b31eaa10348244007a0a23dac2a5853b0a72001c7428c610eaa3d2c01f8f690046417c70e803520ce09cc769872f049d419e30786111ec604c478150658d6618f282fd0511ed6001c7428c610a7614e43aa8f4b007e008c0928f030c22152c7b4872f049b08f41265041847a00c4129472f8ee61cbc423904b0c79318629d853906020bac70e8f03007a04940114755a0821d5401d8da7089a3d923aad05f0eea1ccc3e187730e5e1d548208e8500720ec4003854b0a7614e429980230232318470e83c9027a0ffc20081711eaa023c1fc810d08b6369c2218f5a98c304643ba87330f861db439387e9076241447b5854b024a049c7818f630c2212341e484b118c1417e7428039047a152c128505d80764172820ce8500720ec411e90511ed6152c82f803d1c3a0c0482087c30e661dd4128505f9d0a00e411e800720a23dac2a5853b0a72008c82d87c30e661dd4128830105d638740928f02a0b70ec41e54c618a7214cc1ff840107f63d52003d05f1d0a00c46d38f69000e318479f4007a0b63bb482f80591eaa15ac02b8ed30092006474285b5000608fc8288f6b0a9614ec29b82fd049a1db439387790f061e4c130828d000e0c241a582db1e05416e02b8ed3047e41447b5854b1d0a0bf482d824ca0c71efc830c84b1061417e82f8057049e3b4a630c05500a6003462f8c6120c104260ec81090191418608580c903b2074c10a424f847e152c1278e84a0bf006402480591eaa3da43b6872710361e0c3bc80571da608fc2b583b3001a41447b5854b0a7614dc130830920b63bb42da85310c223c0c16d834b051a024c6d3905d8216033282dc5350a7601647aa856b00ae3b4c3b687270ef2012411f825f05420a6a35ac2fd0d6a18f2828cf6920a23a142b28f4b20b300e482750578f861ccc82ac77505c1414e229845b1eaa15ac02683dca0a31dd439987c31d0a15947a580390762152c8288f5b08820f2a828ce850aca3d2c01c83b10ac23d9c2a585390a660f241ff8401080e3d54698845b00b20fe2827c54b05c14136333816d0649411604f90448fa71f4c42b87baa0971acc7b2504988b60fe281acf691d0a024481a8e1d2092369c2248f690b660ed42b28f6b0a96127c7b28f630d66132c81290110855412674290351c3a3da42d983b5047a152c0488c5f18c2027c8228d310056127c1278f651ec61db422284cb0e4e1f4c21550359ed215947b5854b012208f401a90351b4e40fc3b687710e4e1cb43e98831209211147b250498b660ed421485d108a617e4088847ca06b3da42d980912069411e3e988570ed9411600b800f013a043404790438312060c10a50418ab600dc1e5503f8aba0c04129503d8cce05b4261503b876e183c08e848ea07304fc81bc773106e1d5281ac559006208f41da8449206a3dac18082530eda1dc4393872d0fa61d0c418842b018617542778f64a06b0ed424e8f631eca132c0e084470856030c819c7d310ae1d02818c67b0cfe1bfa817c04307a540b63ae881710a540ae1ce81530ca60c3c33b879910c62132811c69d09bd175e05080c88ba70ef481145258bae14942e95029a04e062c0a75027824608540c2814ea04b16cc22285d4a04717040568438a0431a9c1b4501f81420aac14d501d829e0074091810f0191048e09181210429400e3c9885710891b4628885f508c91b3e36786e30da11e0612490028e6b1cd43c047cd90161f3241cc8631071406e42b87d2a02b1c9c3e34007800e00141739014a033215c3c147d58f921f5280bc16304291fbe39787ee904715ac1ee472b8e56208a807c563201d40561a6861105991f2639587c8a0271f5c42587eca0231f4c42b882c8ef721643bd500f8772104c1e9500d90ae1de23cac7950f0b212c3c2500b90261d3641f874ca013059c0b58022a00f05a40b28022a00b057c0ae802295d71a740d784de92bb036c07f43ad87320eb24a9c12505ad252e4a9895d067a0cc44a5495d92a62bac197895c92a70cec196833912a5400e092862105ad40060ff820703c53ffe0d581af08753ff67fe8f61089e3d227fec44908863d427b7c2010412078a784cf6f05fa3a1a737ce6f1b6e11347cd4e6f889e112c6d94d518802101c6a842e1847a093a16ec2dd05c23c226cbcd971b020bac6dc42e185c23a5c16f8f1485bb39bc17982dd05de39f2170c2e105ee39c2784cffd1cdf3c2417382fd1cdd3c2674482e31e113ff673f8f0105d63d1202fc05b00be08527fdc34102c206521e2c3b1078935be7fd8ffd004e00ac6b74ffd9ff633bc0188cd69ff700a4017803519b13fe67fc8ddb089a3f9a7fcc44f0896375a7fbc22b0755) (ReplayFast.packedGroup 6 0x1cfa005c80b0015201e40588068e8b202c3a2483d907e20f23f1c83f0fc51e3641f878c8f2f21443cb47f590a21fd2423c85d10b51ff642e87fc8f4721743d1476b90c61daa398c8630e611fce43187f28fbb218c3ee47a190c61e823ccc8630f3120de41b8846900b20dc40247a9906e1ea2401c84b10051f5e42587d68e87212c3a1453190ae14c2392c8570e491fa642b87e88dc321ac370481f90ca1b8240ec8690dc1206e43386e08ed721843704531903614c23b4c81f0a611d9640e853083f71dac0fd475f8ed207ea398c76503f5002e398800a8e531ca400547258e4a002a28dc21f0a06146c407885d0ebe06840e4885b0d2a1afc40688630f420bb41a750ed88b610f229cc23d0aaa14e21a7c39b069d0d461cd835089a3141426844b38a0e12ca25ac50709691156284845488b3142422c4427876a109a215c3b5085510961da8424891f0edc24745198a06146228ac5030a29145e2818516a1c3091c87050df8a1a437a86bc22b21ad432e1d090caa047143481145218a161482851c50f214542ee12390baa1670e8485950538e2a414a83ec3bd20f941fe1de907ea10f18ac8435067877a419a820c559208143ae1189048a0a30e6c8285071877a41c23c1c3b30f0521661dc8858a05f0ee4817505f8a1a417a810c3a120410ade1d282b688cb14442324297848e0a5a14dc24705350a66123829887a70ee41e944db8a1a136a21ec3bd087910de1de8436886b0ef421a49538492254a191c3a306450c9e1d1832686530e8c194436f87420dba1b4c3a106d10d9e1d0836684df0914137429d848e0a72169c24905a50b5e12482d689370efc24d43fb87760fea263c50f098d131628784c48987143c261432187460c82192c3a306490b6e12482da85ab092416a42d984920b6214fc247053d0ff61dd83fc87f30eec1fc43f587760fd21fbc3bb07ed10e61de843888770ef421d44bf8a1e12fa260c50f0981138e28684e289bf143426f44dd8a1a1372270c50d09c13ffe1de8ffea1b70eec86d50d9868a4362854c247215140f6287903c83cf09240f3504d87464132807c043201d43a62b0864ca1cf20443acc8510eb143960a481908ecf1d9c0fd50e3806e0f22422c53f0c9918ee422863a8ff3205c3fc479b90a21e6a870c2ad014a0a6a86fc1b72045437602b80630835436e031858107f903be07780eb00450f261d883c8a1b30e8c32e81610649435e28187150a3143560b190c0a1a706dc0728214a1a3087c40c81c90ec71ee43b150cf845642f2866c233031d432e34f83688a3b140c28e50c98bce17942a450c78746058419050c59022213e428884e9ba711042278dd2a1871b9437686c6947328e44c850c18a1e198c1f484c4a17f106c22d83fca17b140c38a851920b20eb285dc3bd0b82152251cca4b06ea28e22ebc0410bad0dae1d0836aa17307f4103818e8a4308d429050b7a16a08b410381e08aff15fc2bd86fea16b08b40c750b38d3e0daa825c719209542c6414873d90161cf241cc233032d1e2641c8788a15f036c153436d87420db2856c3a10d3e0db2855c1ad03c542a62e080ad0539429e38186330d7d3e7e2a885908513090404982889ba317cc2f785489b9f0904049828c9b8b106c23083fc9b8337047d784051f3d370620384031f852b166d381751af525264a48ac51b8211046f04ac592922b1421f8dc49b7b101c2a883c8958b11144a44aad88ba10f24a4cdd11b9e112c6de493f929624fc4a48aa5067e2ab24a4c333066e2b1249fc94b129224fc19a8940a14b1bb4371868ca147058c2614fb7888e110c7db50a180660f2a84fc1fd040e064284ec3a10c3a18841b4509b8c3e129a1e5c55707951f0e40587c2a13307f410381968eaf202c3ab50978896113467546ab8a6a14dc35550958bc20e7c06d82a4a1271c241d550918aaa00ac396508fa0e61c5c37f508d856e029c0798438a117026c14550038c22046c31e900305991e4e42b8792a11329942e58a8c833306642ae85591f79066675185551d4906560ca81ff0331421e098849a861b0e74186508587a21ef2829c39920a5420e01683c6a1030eec02e80f307f941fe0518436a0fb06bc0d58436a0f7218c3c4507990ba1d7a83bc163032d41d641c87dca0e71a6c34c854881a713a453140cf819e003c0695071814610e2837c1f301f941b634e86cca0d7068c26950698bc2180a833c0a30875417e350849709bd41663da8815902e2052829c22b075d414634b81a7069d413e1d086a72097179437f50498a16148281ac50d07421aa437f4859808a0f4a418c5990d091f1e32386ca83cf18ac09882d683cb07940fe81e68e5f14c439785d484a3154c12847838ade01441ef475585c21ce603887338ede0f4642c8738800f001c1e8472d847a14e617e8252800f1dd439987c3000e3d9c2b18f4b07623a1401c854b0796001c7b385631e963da4206c44b1ec90f460038f670ac63d2c82c8e84800f001c6988539081a3d6c742854b0eaa3da417087710e5a20c42d990511ed60f341e89035209617542248da70e4f0444066468f8d3e1bfa345c68f0dca1a2a29cc02b1d09103620685390a6a1c9c1d98f5508b610e23bcc7190d8d1c9e20680071a62152c29c85351d0a10e4170876d0e4e1f1c829845b080a3d52295d0610ee110360038d310146)) (q (ReplayFast.packedGroup 6 0x4886112817b0eb2204428e521f83721aa426f521d8e2e191c344521b8e3e1a2290cc0e501ce008a88bc71f21d5072e88b83ae833f02dc0cf81caa42f199419452158e0e139c28c51998e2a1f748cc52138e3e4122908c715231d483e114919ca41b19540ad830e903f055432884b28f4b1e6c3d247a38f46207a905c55f079148262ef8600a40f0cdc0a98653061d48160e181c51af5214e3288fd710a620543fc851d03d212ca901d203150e13a44c9520389ce13d44c544c782da131a869c69321a53f5e32886729f4f25244328fa7089e3f5a095c12f02560852900c9330b9624ba8ffc491097d3fe67fc8faca3fb1c348aec22522b947ee11183810e120ce41d551f9874206b410a51f7835a0db28cac06d232947d613182b6a37b056c8de51f38b5e0a0a8f8c1d7024547be8e582dca3230e248c8510f8456443a8f6c1ad216545a611890aaa12b089c84a871320f61eb41d750e1841243841b6502b89ee172c382821f22d240ac869506f84361d3c3b0906ea3d702ec10d916923d3402c07e51e78286052c011475f8ebe03f28f2c22922aa03fa8f1c491098547568ea81b305a547860258260a3bf01b40bf51d583ce475416a51dd8b7e0a728edc13b043207228ecc21f22d11b0634986c0a3af05fc3ae879ca3ab18a426f51d3807a023a8e8c7e31025473e0d4814503bd473616190508dc3056c37051cb824a0b4a8e4c16d0989471e0b184c48dc3141c1cd865505860c343cf86e09543037406d8aa0a38b126c25650d38e0e434a8e1c6ed09bd47060d681e0a37f07d407f51bd8caa0c32850d0a1032e06540a59004a14301f40419005214146ee04791658032053a3f0d1650fc146e603380fea057204c36d902a8a3713d428d51b782c641928dac28d0096002c3c351b38e561ef28d8c03d2126008a407c80f0a3146be3ac87b1075d46b62be83faa35705840c951a989461b3a89ac29b052e170489a51a78fea20428b6d16d08ad461e1169186a34b445c82951a3875a46860e5919f8ec21ed28cec0dd01f9455e8ab83c8a3371fcc8ccc80d0a390d460d08350a32f06a40d5802286a30df41a8519582a605fa8c9c1af03c51d7e3a6875ea0eb41d422b47df8ffa1f7a8c8c1ad2159463e114851ca31b1b9437686cc906b030c2ea87471069462e38d9174a313197c37f5187829207728c2c41f2307178c22b51818c4a1bfa8bfc5e3054945f62c8917b8e561dba8bcc6a706d945de24884df0dda130a8bac69f0d9945ce392876d04a545c638d9048a2df0824856512d870644b28b6d0f501f945ae06d80fca2d313d43838518a28f0e0c8a343518d2a0d4280bc50f202d459e42387ae828f1a748954141828e050401151658fea12d28b1c06d01fd45860a48194a2bf08a4036915d8a3a439c0bf51398bc244e2417c72b105d44e63899138a2b71d643a5515984a6455e3bb87c4a2ab402c28e5153a0f61d228a8c20f031d453e34b841f09a545368038326a297038c22c5149a10603f28a3c21d09ea42f28a2c6a909c5450e32a815b0969442e2ef910aa283037422c84050c0544fe06d913aa27b0104065513b875a445c07e5139a23644de8808600a26b06e42704767a0f21d9a3b1c76310bd44ce32186c6a26308041078190a25f0584193512d8e120eb2895c1af09c144a62ef8456a24f16041fd5125834613bc34984d2a2471564890d041223f14ac2ea511d845a05240ef460583721aa427045ff8c0a1b542ff511b843a446638983aca22f1d3c3da51158456444e38a83ad22231ed440a851ca21f1c541d6510d902a1e3a885c0dd08ad44263a680fea20f20f4301510581460342881c69d09c144063db8842a1ff1c943dd50fd8eba1ed287dc51921f3205442050f7a10603fa87ac7dd0e9143ce2f182a6a1e31fbc3e0463b8fd218ea877c69309a143961078196a1a71464360880f908e203a85fd00b01fd42be3e18764a143008c0a18192a127014c02a8214a11b002c3b2506fa0de072a845c1fb1039420e3a88842a0d708b4872506587c6131241fc693107d412e06e80fea07f13d428c502b907a180280fc1310c560b6280ec6bf0aaa1b02801c04120393fde1de90be955b0ef45564fb78486400a6dec3bd21191d56015875490d70cdc81548698aaa419235ac55d0d69093e2aa824e90cf1434869486588923eda431c44f214121860168dbc90bb1a6c825485b873e42ba42bc39921250f2e1d883ca90a30ec4841484b8b6e422a41fc50520d5208e1d98822906300d481f4251847a0942084c03b0211205e32c88308f8f1c5c3e3480b848e407a125c23d04950ebe1cc83ae854b0e7c152428d84820a32145c24105151ffe113895c87b30ecc1ec43df87660f7a187c39d061d098611f826084bb08fc12e425f847e097a12dc23f04b50a9e1cf82a685470e7c1514429876a10a2188c39d06210aa61cf82a884a708f412942cd84860b323dcc3991fed0eae1cc83aa87530e641d443a787320e9a1e3c3b1078d12361db848c87b70ecc1ed43dd87660f721f0c3b307c112261db848889170edc24544d38a0a134a22bc50908ad133e28284ce8f6f1ee43db479f8f721e7a3c8c7b90f211d463dc875083f7205c0fd4761902e1d823f2c8170fc91f4640b87fe8e9f205c3a747ab902e1f423aec8170eb91dde3d587768e8f1eac3a3473f8f56) (ReplayFast.packedGroup 6 0x315c01c8ba104a12ede93d8bb717f230c46028c5700720b845d0c82304e62e82618c3a107460e9416a82d30a7e00641374bf987420e8c643925518852ede1d083a3188e495464d4baf87420e8c669925518a90f7e1ef8c81175730846678273176e49ec64a840300720b843ba87c310a221a62258cc88c2f024c06043df87be21a430b827317452e9e1398baa8c2f00e493d8273174e100430b476980720ec460e82430ed12b8e01c83b1183a090c22085b317f22b8c3b4cbaf0ed1307693d83a3074a15a42b5826f00ae2e9a5fcc441007249ec12987750f860f1c2008273174d2b8e1d083a305960b1c571486987be09cc5ce43dfa4f60f7c6388c0d0ff3101c3dec0390c2f455c17043df872e2fe46048b91184a184c1ef8c0e8c2700b42b58405009a0ecc12184410b660f1c3dd87c50f7a4054298873f10d10f7e0168b910ad6101402683b304860e5c5cf8c010b6a30ac41487650b1e164430c86170c261c2c2fd881d0ff230741e387bb0f8a405439f83df103e01ca60ec44b183930ae01684050f860f22411c02d080a1dd43e18851089e11044114bf998f22fae01583b320ae21825d7c77705c1208e2b58405009a1db43ba876f202a1cf4395882300e601c42c7822101ba17ec8b64b9f87420e945cac5c1015a0a7a434c72b10460f7c30c86170c2601cc2c785910bbe207c38587f9103918de2b583b3173d0936613927b0c6e152c2b18565074a0e8c299826f00ae0e8429a8017053e14dc00c82db049a012465d8c8d07420e9414f8baf180230f46158c3b00562e541758c3704a248f44344baf982e10140158cc5048215ac1d98b95189a0bac128876d173f405429888230b6e16d42298439194d2e563088c4c849b2ef45dd8ba7176e2e745cf8ba10b6a0ecc2b5823d0c220bac298876d04991cce2da85308c6f18dc6138273175d18de31b8c270dd60e8c37c8067172a104c3998beb17de09c43468c5f02ea255c4a6833512d52fae03387330dd60e8c37c84a30d0a0d2437586f90d0a0e8c62f927717af25ac413c82715e92e56033927b07420e8c1d28859205e0f4c006800f00220094137853d0a7e15dc14f82db172a32ec6468c1717de30cc62683b3009a08f42a9809305d2046c8b94b998a7a10e2413c333066e2c72399c2110406064439988588c6f309c1398827175e2e641e98273082618dc3998bd717f22fbc02683ff197633142b58beb0a9e20ac2c8827124ed2fe62098bd7009a1ccc1ff927d17de32ec65a8beb0f9e208c2299273193e111465f4beb80520e8c39f807302ea0d2462f4bd787421bac1d186f90cd61a1432082d517ae2fba5f4c7ef0f952f5e1ff80291976313460b856b05d22f362a9917d04a1209e613927b191918de5cc83d304e61ccc1ff927b0946127c64682030dd6412410586f309be1be434283a31976331465a8cab0ad6183c31b834924ed18de2a78591104e20dc31b84f109d62e025e5c02b04a11cce93d82110742080c1d181710322128c8e58c8d175e0ffc0268cbb198a313460b82eb005609443998072978b1ccc1704bc18a12038c0fd4bb382360ba481b4b99a4f60e841d183a5001a003c0088025008a00fc02183cf04de14f429f85690aee0b6c5ca8b99192a2fa46068c470aa6046c17482e10eea1d5c09f81c119212e665d98bf917322f742a98405009a0b843b687750ede405439e872b07ba01c42c7845301ee17e423e4bb387420e8c16d8bc1173a2e8408d82e904961dd43ab813f03822eca5e0c3b307420e8c16d83a5053e01345e0843b179a111c04a8c1d178a10146644bc5847a01341d983a107460b6c5f590150e4a0f7c08e811b0962126c6254bc1a4fa313460b823d05d2046c5e0825104a615746694bc18eda1dd43928757016e04fa5cac3a1074a0a7c5eb8bbf17962f1c5ca8bc1178a1014174804d08720944229876d202a208a5f5c76d24660b84174855318a92f365f58c8918622eac6078c4907660904049804d05d2046c0059232978b2f5c5df8bcb178e2f345ca8bc1178a0ecc12182e90236013404d82510017002c3ba527d8de6082c24e84dea4f70e8c1d292798b02018c137527798be33143368cbaa4eb169c342527387460e9421a84370a7a005c1375271811e49be00b80caa2b3456482d526da33e0722935c0950eea1d14061526988b6174a1ecc56b07b1499e02c83faa4cb02540615263837a0e421bec37d14591d763ce875d02f518e63b988370c71498608a808ea4bf0e841d181310c560b6a20bc41724bb00fc1e943918d5a0e4292dc74301811e560018005051a1e5416652598c120afa92bc3a1074a493a92ac62105a9494e04980c2a4a30d346e7c5b51b9d1d0e3a18770a49f028414b5037827a40dc128524d8cd60d22925c4050ad6492602683dea48f00d409e9245a06e094a921c4010ad63e7a920c039241548fe37586f90d1148f641b8772a477402c8c752398bc21802580c38110ad2ace5808ab706ee2aca580c37b07022c0291bc37702b61954161832d061a215c3cc87aca2771c4c113913aa46b00e482b83c2a30318a48c05233806a092a918c565205d48be321864b1ba148b611a816324574124914c6e5098919be328866ea307038c8c15227889e38ca407c16303211aee40786baa44b01cc3998252878b012c0168073210a0f12911c1550e1a))) (q (q (ReplayFast.packedGroup 6 0x100487152a18996111c4e4529f8a1e1434279929d89d22d4a4ebc50b0a1e14344e389d509ca275a94dc4e712d94a6630f849a8b9b16cc2e6529786e20772923c553023a491a94ac6210c9930ee01a8c3aa5271fcc4265291893a1a12947c77718794a360158c3ca517191c1ca475387a21d4a09ec03502794a268068736a50f028414d522580964892942c0a10e4d4a0e088847ea50309042a68732a4ff0b5c1b7527d867249ee0bd90fd07552e165c289eaa4ef46cc7cf5273803a053a938c04b0ea92e165c284e91715498e15f8271056d497e092814ea49b101c428524584561c541d7905921ad490e4e784e916cd48f606e91e4a1f343e43005233855609ba8d1c4cb185545fe310917d824a0b6240dc84f103545ce028856f07b9449e8628676800711042d987ed0fde1f5c3e0842b00060f2a883c5b3088a132c21250af95ae266c2748ad4a10f110c82d5057882a497282ac543093540e62868511087b02b42e0843c81c3188416c40df81be0384392503786a60e32816c40b094d34061a9838a99ab13a44b24c2f807230ba669c08708f5333e071917e99931bc437486c69977326428c4ca78e26177c1138c9b99220eba64cd0f90c051e8e34b87a32399325638983a89923441c3d94c8d84561c5434984e707022c04645d1670d7d32261df9086990f1c6c875417f8ca20554387833f075e1ec43ac87f5109e05fc25a84050ced320635481b906d931c62788673218a1462632c063224d317e862867298b71c74346468f8e321a3a62cc341064d315e8d9858e98ab014412f4c5198a20bac1768cee98a333c41808d0098971d1482a4c498aea0fe2623c5430539310e1a990a8987f2fa42444c3d8aa60b8261dd03904a530c62e0843a97ff45ec1704bfb812a11240604be78ada012c12f4429812a16cc2144be38ad6101402683dc97b710147e24bc78ada47825dfc56b080a16423bdc77b0e5110a6224842897770c4c16b4bb7889e0f1a263c667098d2e7629a853308b60fe45c9c01708711e4e018802b19bd0b3608f82e3059a1e4c12943978ef61dba04bcc17172231e404b8c4d072e0b8c1748be6872f31a401c855f04a61dd43e1905b0eae31345db811b027e070c65a428183220a040c9409798f2305c5c8809717f6157c01c87670eea1f0c82d8bb70ece0e5c62647678abe00e412943978236157c01c80570eea1d5c3e1813f20b6317c18582030dd641241d18cb509e6289204bcc1718f2157c01c8b91012e2f1c5df811b05d20e5c5ed9245187d0e5e30882e902362eea04bcc1718f22e4404b419f8e1e0eac0b9c8550ce5025e5f78c3117c6495c1b8855f00720ec402b823f072e2ffc08d8c3b187a2e4c66a82530eda1dd43ab87c3027e04f482d83c9037a05c410c844b07fe2e7402581730e4a025c04c8767033d30ee08d8c3a97ff157c01c8057047e315c62c88310eea1f0c82d844b18a12f8e5ff8be306023162618cc4317f730c45fd82e918ad30c62af8039185e2edc1748c309887157c01c82530eea1d5c3e1905b176e30fc08d8c3118ad30fe1d083a3027e04f40de8171071e191c1a44c3b8c222eea3c9c7930ed92eee01a855d1776094a61bc21d23452ef608880ce97770e843ba87730eae20dc09f92630c792e765de8b9d17752ffe17582e917fd30ae08f8c2a9863157c01c8c51089630be82b905a985718642474c27888216cc2ea4c25874230865038a0906ea25ea60ec377141121563db885498271c3c3398c0f90aa30363db83ae98131c3c1d74c05870628ea600c1bd07151cd639a87c497f3403412f4bf5802200740664beb8076023c5eec01701992eee01d92708d6b004400e80ca8a731ad491e8538976f2fec2258bf4975f141c2464bab87420e8c8e54ba78c1216ba5d1c04b00e52e461d083a323962e425d0c011003249825cfc011003a04440654b9d821a2ef25c8d25f07420e8c16a86210959093e2da824e8a5714ac2e84ae380560b823cac34d0f2921a62b5858e8f0f1e1c3a292528ff30ccc4694057984e09d402b429f8a860a7a3b4c2f704a51d9601683c9210a01c2126c73d07bd015e12680570eca154c2a88c088ecb32042af8c2080af093402b8c268c6f1f8c3fb461382aa3f5c2e3d02d02f50f7e026807284ef150c326424382e2493202bc3df00ae30c413b824318420bac62a4243986249ec2e38c0d184a301430882428b8f30c417582f704e230fa13bcc0905d6310a02bc3df24f6015c6388c81181215ac1398ba3080a00ac129876f0e561644336827118b5015e1ef927b00ae18445d58277181a1fe493d8c9915c61da45d385b5173e30ba13bcbab0b8e309401c8beb177609dc63282530cda1dbc39592428b8f2eac3088bb7048709cc5ce8b910ad6090c1d883970c26303c5cf8c010b6a30ac3b2405787be015c6108ccf0072094c3ba87c310d20f2a02bc3b124f6015c6068c47193208f401c925f1916183c129876d0eea1dcc3e1883710c20f2c31e8c1d0b8e14c202bc4011742015c6128039175d015e92f84010ad60ec41d083a3074a2edc609860f00ae09bc29e853f05b60074092829f17ba300401b82410b6a42bc1e4405788020ec41d083a3074a012400b801900ae0b6c5ce854310c20a7c3dd8c01048218da5dbc03908022ebe8ab825287bf0f7c5db8bae974349ec6218c47180a) (ReplayFast.packedGroup 6 0x4e6e381939989e214629cbc1a303f51d8e34984ef03461d8a56ac4f109ce2b529cad2e30ce94e4e2dd8298a7230cbc50e538f8dce1bd493a538d8fca1ed29c5c3d70a3a47448a55389810e05841a08838a70f08d43739048a70b08741bf83aaa707036c4fc53818a7e150c2fb476383921d8c85345c782a6194c2e3537f867228629bec44723054dee9bd897b06ea281a9bdc37f06e625fa9bcc64d05b94b6e1b492db06d54dc69b88328a3f70cfc8fd863302e54dde24984c2a6eb081c8115373897e127420d5371840e0dba9b7c485103d4db6020814ea6d709141248322a6d31bbc37386caa6cf15c42d752b18be24ac29b2c6e70dea16b43425363931e0e0c54850e7a1ce05e29b0c333145549ee19c927aa6bf0e144c0535d86e21b329add22f25514d667b48f4b089e369a93dc22324f54c76196931ca6af098c1a19314a4f704ec1bf927aa6ab0d1c9a75353947a0ccc50f43bf877e0eec25f535184920efc3158548a69f1b9c37a934d8b5a1a3244ec89b113a1522757c3351d5d4d2e17f8ebaa6930bb473a534787fa01841944ea99d52100c750534589e61462913d00909891b4e24990a28cf3393c9138d7a8ceb19e43698674a687124c25f45158e0e14529a0c21f119114562788514a67f058c8f1533d88a236fa99dc1a70fbf1f7c8a747e181c6056c3f053398d26068c35f876303911b6642788470db14bc619f92f08db318cc36c47e187ae19543f05337a66e0cfc19d891ea66f248c19e8a08a66b047461d533387062632998c64b2551171e2e38672873b194c282839ca65f1c3428e532d8176260a868c01d003203d272bc16d06511e8e6888df3080a07a21cec39d0f45390686885189a23395c720932d1d8907a60f48d108db31af436c8672a65b0bb41808e78a65707f426f47e18fc21162994c4f50706435a71ece331c7a1004726532782aa4c92394c3d10e514c961eb865109694c8e388851ca6431c4428a4e419cae37da6f9ce411be54c7e3cd830ea63b0dfc97a4dc183ea11626a8cdc11aa13a6620384051d312f362b58bcca63700e482d4ffd824605ba6d6c339066628126d2cffd1b5a36842208da48d5f1abc3b543e18ade0f8298cc44107954c5e015928d080a013439c531582da0c9a68acd5518aa34525fccbf90ed93f2e00c808e8f571eac4204d6b9ad63ee42018fca81f3402c07c4c558ade3152766ce0105d23b32985ce4d05d23cba8d9c12d2615411e10e838310ad3e7e7f58dd9089e3eba3fec7fd0f5d312e0188c4b0c2d3aae6b18fb108063f12628c13b02ed07a66288cfd05d234a20c0d047085505f60c081e902f9146e383851a9ce73e7c8d983c29be73aac6f982ed1ce54c0e04f93029d673a8c6c684431d65434e11290d2a6271c34893531183720dba74dce9b1d663a8c21f8ebea61f112c6c14d1198a23442986c3ab10aa19da62fc63318be14726a8cd611aa23522985c35505b14c26112865302a61c3428e88110eb21e6c42792cb02f60bb433953078e6e01c2982c7030c6619ca97dc70d24df089428e4e83801a49ba514d2fb14520cb45254e819d023a0c681530383a603223e6c44110a11e0e3bf87cd0f054c0622484569f7b003c7de52ff94b60cfc51e4e8388063a0a97ec0291a0d4bc611192f0a5f70cc419d8a1ca5f3286c2e58a0ca5ef0f5c25a52f584564bc2979c123029d3e8e20284071f45435e86b90590f714bc638a91110f714bbe8588070a5db04ac24d5127a24e1472975c263064d4ba61318c589d5f194c33b4e9b9d5e3a7c2228e9a9d5f11042258eaea5cf00b403892e5a10a2142862d0c50a394b8e427883a94774b8c1c0837314754b8e516837b14994b869708e9b0892360a970c44f0882361296fc0a101993f765358a3106ee28fa7dec017011d379e7de8fdd0886379a96ec12905ad315e1b691f7036a034209fc05907f1030e62b83c6801304fc00480c2a5b702a414d406f805601ba166c61905992ab62dc8aac9047155c41150d389ce434a5d9c035176546661119198a32b08848ca513f844e44fa28dc37b0a353ede1768fb69b7b0e946de518580620b82843c033210d438e2a890e28d1f0e843474c278aae309a5e0c39f1781453e0719184834f069c8a7516b844e45aa85ec22921793ce60b48f3898b3058462c479380721e4a896c21d2259464e1189192a5b308d483b48638762218a430c3b110c1212e120884a906308f441847b98e2a1ee2575c50d15d54b5e124824725ab0e34969c395035a0dba926c55124994b460219104a2b3157c8ac52cf812616d414551c98cce4722966c5710ae61bfa20bc563082d4b2e329830ca59314648e88458a58f1244962c1af09bd4b0e03083f6a583081c0ff81dea57f15e41fc52bd80ba085279cc269064d3c967928e1105c637d2792c2fb05ca39d2720cf2505d60ba47204f259c1a0c047924e579cae3ce41808e149caf0bac1748e5680df2f1403752bba3020b6295cc51101d2085295bc22302f522de10e8227044622da95ac8030fd93dd67ba844b08823e227bacf79088a3dd2959cd0b1a4a0b8c69d51418bbe03743da87b30e9e1f9441e914101fd4ac62f68548a55f0374956c5df08b1456601c9158a557028414e52a98dce1bbc36352a78e2e1a12952c21f039148561149214a5471c347eb519b8e1a08948cd881ea1c7)) (q (ReplayFast.packedGroup 6 0x141428184f8a1e3028c01143cb8a0a141c30790f1079513e635984f8a1e343c424454718fde51b25f4cbe928d9109628485050b6610921ecc5090a0e0f62213c095084d51be0e084faa8db1414283811d091547862138801a0362002146d0152495069602683da8133406404c828d034a1c9203cc079107110ae2d9842aa34f40348f044b5a646469c25a513781c644daa35c3a30cba1bfa618c0ad186151a603194688b2f167c2cb8548a543004c00f80cc80bf017c1374ef39de63bdc2028d169d5336fc6e484011bb13a660e092a09a13342474c8ea8a8d316041fc4d099a1a341c2008d08a8cf2974505863314b5519633184c4a3bb0d6c8ee5463a3020b52a30ce531c7210fc724545f89ee13ac4ce46278c4e188c37f545d8c3a186c37f545b8d3e0dbaa2cc145029a03ba879c0e321e5444638a9110a8af196432b8548a1071c4c3ff908320d151561d781f50f621d648ef41cb844e072aa29c345225d514632d8684a89f169c62d544d97f640cc21441cb839603faa25c65d25d10b16162830ca3bf08848ef50fda1fa4fb22d0c5990b414a8e388918e981f1c3419d8c0f2545512621784648b43168483954478e2e1b1aa22c6dd0c05510e19f9052a88308bc0ef543f9e063dac1758e8480ef12e403083fa80eb196c262400180ee000403a543d87ea4ed4a1dc57d0dfd50e696685ae960f2acc5835437a13e077aa1ac245056d509e85482b6a84309c4a105157844e455a9cac58d272a4fba94cc4af2532129a02ec05d07ed2c4611383ac8cdf16342f094270cdd2c1e5888373160d1e262f082a70f124fbe38593eea26f178c8c19137054d37062ef870b0b1a180c41d88410fea3702a19c1cb01f947ce12285410a7647ca6e0c7e51b8150c62c68676a85f282ca16ca3d07022972a15c27b032550a60a481e0a84f4b8c3014c1d940e307450d54258b7a10d2a11c6470d9d4fc638593f0a84309cc0c7541f8c8e4a9aa0ec70f222308ac888541b999e460c89bc7e50f1d092e38991370751002e005824aa8333fb42028fc696ff2dfc5c584ef13c9502e2af940a9193088446453778cbe4dda9e3c70b278d4d5e32e9356a687197c9a1514b8bc6452a9edc55923091b4e32f86d2a62b199c98a51ed871247b2638c70318e11bf69ed86fca237446c99152bf88c24afa873c22521cd490e9218b60a82f16e421a53f3947e4fcc4c254158ae217daa09d0fd074d504610384dea643200c3df50fb8156135c0dd4e8d9d1a360287cc71121f24c82300c71121f618024edc9db27d930363898223181a210a39cc553080a013439c540f8af211842fb515793b64462670cce1080233a20bfc22302fd276e88089da9d1b3a2c2218e8c80a3014484647678ece157c01c9156a81b154c7fa540b8aae154476154098aa615642af8fb88007000c61554078c2218f2037c04b00dd32ee3888cbaa80b15642a68eb6a80737d40ba8e848e7300ac39c8252a80338cc0ba8f4aa7ff40140cb53fd809a012c76f53fb806a33ca9fcc55904a54fd62ab8198a33f4fd451e4917922e467a88dc711193132463898c9122354fde8e89182a7eb260c1ba8a2e8b8f0cdc2e353bf84460cfc9f6519fa77e467a9f9c37514614fc6991858d19314fbe2c6860290eb08ac1118874a5ff4bfc49252a5834613a495253ed8e260eba91ac55f2469253619a833f1299444688890529b97100c6e553eba20244624edc7130c01269e4d391bd13b54f6e1dd83b90835245e9df8223043a245a965c1310955134634981a309de1342862c6f527b505ce32981732709317e3868c5e9f531c3486292a29f4f081c10780af200907c696581f1069d25260d7911c90cb25247d3886508a211347d4426180a2098281fc703207d4fa60ff90488ec70e143b141cd82760732899d331226643229f3c6330e06089c19d8b0110aa3f5a464c223043223229f2cac706622bb29f1c4e7135d4f86115851ca24f0234835482f905e173a07cc0f90a3123d63868651224d23169f088c511ea0cf445f48c586720cec46253e1943223ac19f88baa7bf194c19a930c87c301441f053dd8076023a1f8c3f100c94f6e23091c6978b2f1403953d9824e12929ebd01f22fe129a1c3c6b9070d4f566e484051bb144ce37786e722650aa607182a8a7a737d40188d7aa7a33d547b384011e950eae38983aaa79f13a458b53cd9b623e1c2218f76a797110c71c4e7ba01a2f1a6fccdf905da39ea9e4c62105ad4f1e386870f1649385e1758e16a61b1c3c98653c581ce01928fdc65123f54f0e01380291af54f0624a84c2a77f08ac10f822512254c2e9858eb6a77b3ecc1758f18a7770e1459553b99f263ddc2038d3aa76f158c9b353b58af20fd29d9c237209105a6073816900c9006e00d8017001a09a48038064936f26dc2748b22a6a33a9c68584051d6d489e7e08fe5080a357a1dfc3bf244d467e4ac82191361371631093508dfb37142bc841a839b0dfc9c2919f03991bee37e86ef0df61b9c96693670a6a17da9d8c4f709de2d729d7c37f070227b28d0c21d06fe46849c249eb86fe0e044f54fc98b7210e27dacfc908063ed29d6c09f013a08529d5c04301914ea6096835505a5370632883d71b8212d29d3c5bb05354e9616191bca74702a410a53a1894e12bc30f864ca6a34d44255539f880e33929cec66d1fd1) (q (ReplayFast.packedGroup 6 0x3e042008f92985f157c617525785fa0bec7285251a22e1932781cf0305d63daa8f4c02b0ab214ac17045d18b6611042e850638cba52aa3e6c5570f99355e6a48d570882358a445c5570ba2418c42843bda5ca01ca1dcc6ed0dc61a2200ac88b07720ef400a80218222219200ac88b00420ee400a83bd019a2192130c56f04c14736272933aa35708a407e4391845247a428c438787220e1a890c74d10261462882c6e309b543fe0b184c0a13708d490950878e361482812c20703fe07827d0c4051f411b4607986d09ceb0bf473a4f1581c2407c09690228b4f169ca4146738ca20cfc40f92930ce53ace1a291aa8c03172c3004e7d845a47e26f5d2e11d650b9617282fd070d0b961728dfb05ce37aa172c2e505fe39f272bc33b25e939061938e198afa199c9334e11843e13a47204e098afa196c93347bd8abe1ef2662ce511bea0bac7084cbf85ee0bbc7cb4cb58e2e1a3213bc53504ed2546098903c928f25444a38333065e2b0a60bc167182d32ae32d93c0993f1bd4373868c8c8b5024a058ea30a9a3a8231fc63f0c8a1522634ceb70cda3aea626c6e50985251e4a3832d12b52546555895106722ba261fc57d0cb60ff2619cdf705ca39e21ddc3bb07d21b4c2a440c38aa215b40614c2782da0ff2612c163182f196c2614c01a93e51425f7c229265d12ce32881550bbe037422b863709652f3e3338e569723101c93b924c8f0f1e1c6e747a5858647343d291bc890f01341db90150e4a121c9254ab5987e492a4d0d32d11ad265622d92c2906b42c42c8482d88b611ee23d82bd08f11ea622d94688e8302b42e0829a8d6f029c22f84368bab14fc29b85ae8b9f2e7422d83d3001a003c5cc83f887631144796424d849a1dd21c8c2eb05fa0c047044387870e0ba417d8f14870f38b41718e188593037410e83990a124fb465387b5272e0b22165c65d28a50b263d9883d0f6a1f943a78713044e48242ef80dd0a9a115c07e85b301661754808842a817f1944a184097a1361932001ccb5197e305c04b8c69017e2f3c0018c79008615641d0838b071a076c3568bef006a0b843b89061204a327c051872684b3191c36340bf874a0b2c6198093182e00c465f82c9070e1dd43a280bf01ee0e8404b8c6904b215643b89061057e17e465585ce870f305c9ed8cbe859732fc60b80310ab20964164809718d20e841d28b95193e0e3404a84490d5a20d2164c09718d20e84600425987420e942da85b318662e5464f40978406082c1b8809703c2309404b8bef05f6305a04bc3a10746472c6268097198a0b9c1b886f30dd6080c1058cb50d961adc55a8ac7069a0dd461989a124ae078a04bc003094631e2001ccbf0782000c5c88c4c8007305c12c80b1000630cc2ab83c10072025c16482530ee61ea416581bd03b631a465a834d070d0b2e0018c330aae00e416482530ee2418412c80b10782025c02094bb198a0b2c6139105193d0b2e35682cb18d20d344ca42cb87420e3a164c25901620f0404b8003186600e42ab83a105c631a40ed838f196a1ab4170844b28f109660018c330b6a155c1d88057179e113c0198093182e0b240de92530e821d1480c87751b9e4b3c12c82528593000c6198bcf182e421c63480930066113c2da85570762015c1d0882d2032373c96782590722448212cc23f05960b2429882590e4920b61d0882d07222fe2843d25105c640643b6904099571ab41c6499589420b346554003874a0e845ca8c9f0882155c1d88057047e0e8c92b8bcf006602540018bef023652f465a81c1132a2694843825721fd52f61d283a1172a495c00182030416077a001cc9f2976331465a84a11956132c00154bba976112c65a54bb982e0e841d1915906020bac5f791cb18993c061618f00a313143c8c4472da3020b6a0f5c16d0cce098c19441018aba1cb207dc0fb03d60402a22c70b0f621ecc427883d288a19daa5cc2030422064289dc709034613bc61b476581ba44ea1bdc551080e1d920f8c37b03e14e8e14b80a52745326632e868c915717843888c99254522a645588a9004546be11191aea96f255c572832f157152d62cd85a30a913ff67fe8214a967155c2a8855b1fe91d0e01882530e8602faa58c53307f552be51f8a69067e249aa56c53d0a6a16baa1ac247286952ae2d4871d06861a32a54c08d03291dee3bd825ea94f156429593daa94b0ccc4975305944228fc19a8a68a2f715b42c748c38446089c46147e18bc61f825fcc5b50ba9014611f805090af044489e46d98e120cec42b87b10db21eba426c553251a45ec5df479997f20b820f8c3310586194c34a81f1109a4c120f8c7990f4207c282cd2a320b24fb2a51c1af046207823afc0db0ebd528632d84bea93f19243208548a93b0e942f986fe836706dc0d950f1807643c2a4dc163293308b40c85497a91a152421684e0a92b141c4e354938c3a187c962549183721aa41b5485f90be1edc1d641cd86720732a47c65b20c9215642a8670836706cc011514583724512a46c6a10d4a1522a45c49116b952263bb93daa90f15cc32f8548a90b12445a54801884a200427c54838e3a5142a40c71f28a151fe051905ca8fb1dd440384faa8f7424463354798b6a447aa3bc0a3019951d61808bca884f14242828426a8e7183c282850709114ad628285070c1e13e495a848889f3) (ReplayFast.packedGroup 6 0x148e2ca85230b2515e62bc943a8c7f09d415b4015802a18fa600c0151801453600a94b4a2670054a4f50f1802a43c2889c015292d432600a948ca14f0054a4341b3802a06ca850c01528b1423e00a9196a0e70054a2b506d802a45322cbc0150b2d416600a93fe9f4f00547d35051802a44ca00dc015003540fe00a92b0a01300549ad5007802a48ba802c0152431050600a81409fff00548f34dd1802a3742780c01523613ba600a90a09d5f00548644dc5802a423a638c01520e530de00a90069187005480248a7802a4022011c0150045152600a8548913b005481885bf293d226e10592e48d2f14dc34b4891844e0eba447c38329c520fe275883e911b178499642e586e20b9205fc70b017d220634e86c6858b08ac82c415782ae0b1243ed2d7034d21be38a93e0820300c4080407982be01e2429c22b11851e9e05193aa8e6302848ee45cf8816173a077c015054221ec07746978a7e371234ac4ef2671134e1128c70839b088c0e644778e1a214a238c219207d0dce19b919486171c3c757423b867a4c220d3c4d30616069c238846d112a21bc11491131109069e11d81a70a8a007c21c814709a61a5443d8889111a22448e68895046211dc950837289a721d40888875034e08bc11d854511120dce0f281e31ffe46a4432430b8d2a22141b9887c834f21dc185886f0616227412482470476432c44294f3043a0924123823b219622040d0888910f60af444c8d1f0e26446444887b50d2e13b43e884d3186e069c05e944d22710c2e12482470476432c4408ee9110a229c44e81a30a0a21ec10d80db04760e7c447873103f6226c3d6878f0f4e21fc58883a720a21b54185885a911f0924122906d10fe2f3c44781551e0141b60a98f01a10e21c2774c89d0476347c448489b90f6036c1cf8249048a1cc43d68b11074e1c3c19592e11135347e38d906c914f229c1ba8884914f0924123823b219653cc453489f85c637f244ec8950492091c11d90cb110a21dca7994e1111121d643d886d85420afa34ac249048e08ec86588808a831c2489f434f89de476a143c3731e0108ee43e8885113e50a41438877047644b43d788470492091416e93790c5a4b84a71887f11223c04a658880847744b43d788470f5a1e842a382490a7615142a0824704f609f443e823b1102532c1b488910dda1a4437184ef29c6429c316868511390a1e44f9429110a1c24a1a888129ee0cac13d827d07521eb43d0887d04771a54384886d0492091411d887f179e21d41a0888f113647ec438423b90f6092411d8245048e0b0c7748e711d963c4c1a78d1f050e095c946802b01321db2a7bd4351102227ca1488850492091443e93791e024b8443f4f01865a3c02a1ac249048e4a4aa14c8850492091ca14838306ce06b443b53798a8e092429d9378915f1c848754875849209141a192e090e721d4457822510e550a6a7b8884a25308b4a1447958f6a1f948c142cd8c321e54166487ba252225443d82b9286953fe0b18074a9fb191c3455435a9fa2214437822b2646204c388887b20b20caca1a883d0e9a09142ef904b0c06019c2c28282a9fb21ec15d8898a86b50d444654fba8b60e2aa7cc0dd039553de1bb8880a283089c3899140a9eb163464854f390ee0dd444054f181ba4bdaa77c22727d953b637786cca25321ec44482bb2251494610782b6a2db151c29d9250a2530ae42a29435003e10e49509129113253b4643886f10ee50d405d821b111a22442ef80dd083e45b2a76c71b0d3a219426d849d0d8d44a644c94ed286a21bc446889f01ba1c14904884110861f943db9129083e2244a658881110a0ddc58854ed8b96227aa1ac0f30bea50d2a75c3d310c953a627390cea9cf3e7474882eb1e21539627781c8a9c713bc35f54e189e6433aa65c1b92995537e2f782b6a5ef1c3c0e552118462077a3f9c1ad071a07921ebc3d70fba1fcc22c86dd25ed3eae7d592108b43005432386ed0b424a9aa6ec36b06ce16fc94354db8bbe326aa6cc0a32279386670c912ea9af15b42a98590a9ab1bd43738684a9a719642c14c8b8e12322c1d454d187022742a67c0150d461a9c2cb40518ade0142a66c21f043a086c47954cb8492091c354836ea993124461240f9843e13cc05d80f899371c4c64d4d3f9a7e34dc2028f7a9a7f100c2008d3ea28345049f654c780da072aa62c22321fa4ada606cc0d2659530e2ad83c8a2eb0e248ba52758e2248827a3c4051e8d34ce38e92749a5f34bc2008d329eaf100c2038f56a983197490e54bf8e2e4eca9a6c71d0b521a1a6f3c5e11bcd454e3ff915310b53be62038ef8a3a31c7415f4faba0161ffa7c5c71f2699379e12a82a69ba7197419343bd805a0ef26e3cde71ba63eac2248dc69eeb3dd47c58f7d087e3e6a394c72900e5359e11193ec9aa7352c6a984011acd145e8e88516a97b0e24a5e4c0f8456303aa5ec71922e952ee17f92f08cdf1c2c33754ab87020cec3dc539b844a4e6aa54c26f05054e2e2f1938aa2770e0c89d5479845a0774a29c207032550c623c8483281703a423254098b5a1a2a9e0c34729514e5e38481caa65f0f5c8a5532d8e26180a7c6c4431f1949b61c090ce9e5349b4588483f883e20fa0e4c21d0346072235fc6930e121afa6cecf291b3a110c78f52e5841a1bfa970c65d06454a4e0d68366a4ef))))) (q (q (q (ReplayFast.packedGroup 6 0x2b744cf8ae128c7177c64849c9939244caa2ec49d0981516616782950045515e5148a051412513619a8a1891a72354469833511c950f60d984dea87702bc0115439a192136a3abc2f505f23aea004c02f0eae1d1400454359ba60c9c2b985ae8c7718ec2465429914e1302a03c5b3294d2b568998ad4830316cc0c054038156029c66953ff86023e5a53fccc305ad28ae53f8a5d14ea280c3f08a2aa7ef432427053cf8742533c37f49a5812a26929d6d01f0c0a32229d1c10504294de6662937586020ba4799535d836a06c401151ad8d12195c16b44bd897a46b298dcd3b08063e020a0c0410306062473981410196073c64552f3815610ea976c333067e2bd2972d3f723b145461009150a5a70e8c0b08214a59b4b4c1b452bb868a530294fc0ed01ca120294dc22f195d0bb61c382ed1bdd4a0e1a9901e828314ec73980410282032a93dd1e324b71b9482452258dfe07b495f522182c6064a905c55f263547e607782b6a3e30aac3a0462b826218ac5dd5197a42e059424d51958992126a8c0c1cf04294596453814d2581424e054821498a3087419c8c50a10b296452785cb14b941be1a38194a09f10e421b85bd09bd411632d868ca087500c68541ed83da41ba81cc1ed232915e60f68578913b07b444e503183da518a73ec1ed1cf93ff60f68ffca05307b49d1472d83da1cb2813c1ed2939400e0f692ba9e0307b4a1c4e7383da4eb2313c1ed0c4d38460f6945c9b8b07b4a1e405f83da017a66ac1ed28d5334e0f69042999307b4966468f83da1a3a661c1ed230132e60f691f0995f07b48fc412b83da04aa651c1ed1e01322e0f6909290bb07b442e457f83da15fa63ec1ed1b8930d60f69030983707b48274bf383da41125e9c1ed20512e8e0f69026824707b40914b0383da400a37fc1ed0dfd08560f6821495cf07b431392ec95ab41cc34449d783da073c97943f983da41bc1fc49c983da16ec44e49c5867e44423a1c1bf0e85269682089158062496a45ec76f0e5621a240dc1a31c211f1e01592248ea700ac90590850ea51e9622792348ea700ac5d146f780660f22378c01d05391ba600691648aa322f419688be8a2300f4046925e83db07b465c450f84aa0a0a286d2e509ea139c4ce413d8ea604f2285c32f15cd0d3601e814e859b0d3416644ff8aa239ca12cca13142a139c50d420d8aba0baca0342058446322a0f6c50b253e2994286929f03da275c102820d26f2084c0aa871524f62612109d3cf1355083666a891483db081494f850d03da084c1068ad5253e143419c84ca842707b4102929f295e1bc4374825883db13fc94f86f103da2b5450c87c706e2084a0f6d29f0a1a4dd437886e90d9a13fc0f6929f0a1e1bdc286837107124bd458a8b17163a2c0c323934d06861e9457244ffa53e08142878a61147e2834493822b0e1a1334a5d8fa884274bd455c4205840a084c893850b0a22334c109906a89972c5c2738b1e840b132c10241eda53e142c53281ed09974a7c28680d283db4a7c28681ed26ea142c53241ed8d5a07b494f850d0a22206c66484a10c8e306c63e8caf0072157c82d87c1100a13fc2658ca3207210d466191971869206e37886e90a03128c36344cd82aa4882106d29b12c9081694f850b13964ffc37886e913564d7488a41eda53e0814106928303be50a45e989cd0de24ffc37489c50bbe1c44363850d253e27244eb93ff0a0218b43239379139e19445f98915134a11dc7d48fd7099a07b440d49a58426081437b832b06622694a10832697e7089419e8fa897a74a0c5f981c117a550a65f9820d040a4a0c0ef929f0a16272c109851126f204ec4b3847f022a06429ffd29f0a1614344e8c9d116d22d7427789ca93a32d8c4e884e713912d8e27484f516c52b5694f850b0a1a2b5456d53e182222fd29bcd29f0a16143485752838a161444941537594c6139c53549c5a53e142c286851116962d3427489c4a53f4a7c651844519852f760068bdca53f1434288907f253d4d6e09a84a8a53f330c2288bd293af4a7c4eb53398c8e430a996c2d90651457e27892449c2f1c1c8af4df99bf20c0470b41cd8e1213dc05d81cca61313c486b514581da03c47ff482190422efa32fc65f02ce130256fc1b90d5232041b5874103ce451256acad515ae13ac56f52e5933e13bc56f52d78e42148290cc65b0d11090e946802b0eda1dd43b7900d0e7a1cac5e383090485322e0aa927c90eb1a4c2778c8a869f068c1a7453b90ea14ec2369218a57b08b488e814928a54ac62e589da8ffb13bc3fe52a384361d8a950c491098121b63da8815254514ee43d853b0bf221b2121c591048601ca917c15302aa164a29dc53b243322540d38371222a221241fc37122291f7e3ef883e91132194444453b8a8a007c21c92a10a76004c44c888908e653aa8b3c8c30321126624c8145094d41be03092bc992b02ec83746bd8e0a18cc19d86bd22ce32528fdd08f03bd42e611690b903b939c616c82dc85db3a5c1768e70a3cf03c401151b1818a031c4615129835e44a2877c49126ea478a3fec1a321de1ff4823465f897e472432f82d6a32f15643df906117f21ab413b448f823a123a1aec35d071d46561a092f28553178c15450f78e0a172c360400b847a002a3c1d04903fe478a300c4f10c011656110806d21ee4fba2c9c78304c1) (ReplayFast.packedGroup 6 0x126a4e7cb6f163a0e0c4e74f1396da2c6c3fe8b5e9c5338a417d82e31c2938a678982e91c5128c69e9802f1b0d146e5358a65141a261428d8a3093c3144c4f050f7848e51623a1c2fb0e853ca60b0932c890f113c2434cab8422546a5b1c4f316c52e2e27590f68c7f17d431f46738e1e19ca34bc5430d2d222e31495848ef71c2c5c543698c520da20b3c1671955022e0428081011614ec011405784aa015a297c21b1e5108fe11f877a890f16d444542418a5e121a04cc241013149f6111927ca86f08b4a1b55a194ca567e8888a3e9c430bec17e8e20ab3b32046445531857a14eca98559b814a02a46694e7785fa0b9c73b5537864a4dac61b54c1aa6e091419053bba77626d2154d07b0fba0aa48c18285083a170a8e6c321064e0924a85506da6d641b255fc4491f992ac654a8ab1157e2b048e68abaa63b530498e8aa7289a2ae298ecae515ea2c7498e89ce95cb0cec1988ae4a9832d9c56b833b163149fe31384c28a17142c4a7d27f128a0cb44a7527f86660ce4554523fa982005491f4f5d88823d72582c12d04292bbe00e81b524fd07c65648b37160a2ce40f88aeeab333c94acbce251d1e0ba478755958e0618cc33855938c963abaabbd5771a79564645384c2ab1f3f9475a8fc1262e357aa98ceaf2a61269622489a4ab1b08944ab557baaf6338c2208ceaaaf7113c2218d5a8257129c0959298aaef3e64748884d1f051aee38386baaad328f452d833b14154dfe52d8a3d066a287a99bd33712624dfc52553a3925a2a2c19f8a468227044c9d15563947a55ecab14c5f98be1bfaaaeca5714ba28f4a17955c983b286cabb8a08947728ec60e535faad24d7c52646d984460e0436c558ba0e6507aac4c7190d994cce9998a469a73342467a82fb1a71561e52b9111147956161ab82d4ab0702ac21b40c7818a031c01151599d1e45647bb5581949a13c451f557f86ae400a94dc39525360e32abec32b222155ee4c1837f1415301610e83ae86eb0dd460255798c8e507c3768bd6aaef0e0c4bd5575a2222a2aab9d111125955c6499956f89e2249a999d333151955b63878709152555ae52e8383130555a61c0837f13250ea638783a8aacf299488a8a3ea9f753ec1ca457f947a445452b405780ae15faab2ca1522222822ab1ca3d25ea295aab0c1d31bc5557e2bc9512a92f525c1c6555da612293aaadc14907294e3e2f3938eaab306cc26e5557840e02bc61b436986c604b416d41b186da06c453f8368aaab0e8c61b8023042a04b419452f383664bcaaa9c2d725a9554689986848cc7198c2c1552f82ce54baaa7c5492a23198ca8853cfa0e64f3aaa6c3a10429552e3239446aa9301840b183fcaa8f14f41fe41bb86d206eaaa2c8c30046048c0c955438b7e0a62028c3b300a155062b283d2aa7f2f3ca3491c8aa7b358c7f58eb90e723f12a9dcb33219e2c32717c065211d2f5e38c86c8929b2c348888b32904f2f5c413894d12ad209e7178826aa7312dc2535537aa160c923aec1530eba481aa9ac29106a654cea858328aa63170c2a4552f892a1302a96d1b3042919de385867697171c343818b8aa7eb156c2af93f51d8d54ae2b086c31e0154a61b786a325d9549e2b08e110c9954960518464aa47384431384aa970b10fc7e849e1970a13d427389e0aa431bd43738688aa3f1a8c353914c92a32544826551da55231f2a32c57528c940a61d086ff198b306c6624f598dda547269acf511a6a100c7ac4da39b4640a29f1c4f527c554762e1950aaa3704a453f53118d524c42a80c1d92a01034673980d0a71f1794899938e9df3005c77c5519801a0332a8bc1ed07f9545661f841aaa2707b41fd4dcba09e21926ddd50b0dfd33866dd8ce1080e372a9bcc1ed07ed4d266b18fb1080e3faa8c4cb9f26d936ee6dd8dc3080a337a32fc1e70cbd142e560850b12b13316351854898bf4624331854891d7194c1988c5e91d333149bc93491d7522ee47588bb066623a26bcc2e91af154461f48582a5134a2403953d5a7aa3392a87c46921b55436587806d12b14f2e11288bea5db1a9c2a4417582ea358a562cac519c938be9768e2e9c934f2c7244e3f9aee35fc2208d789c5f0cdc5724cf599ea38dc67d84031c7d33d67178407080233d2717ccf3080a38baa85c6650cc215221acc2a110f60e94147835911860852a84c1b309c1541e02180ccaa0b0a8443d85f30bde540e89994d4aa032fd4066816f1ce553ae2de86fea1cf439c93754cb8cfa1a0437f4fa39d6e3a742008ea69ee7342c75b84071d393be600e816e9de7330c4a94db586b20e2a6d1c359042935ae6da94cb1b5d3556a758d3a99b7336c6d084031b4512f603084bc9a7f3cfc7c9866d1f2d346e2038d1a9a3b35ac7d18d4f0802355268ccef31a3a3be468c4d1d8802100c68e4d399a7e34e47b9539f9bb24e7c6df54f78b0631c2a6ec0a129ba0a5aa79c09f019105d60ba8e4ea9d705d471254e38e2e1b22a67c209040207827c2c04325bd34e67c284071a713d167a283011c35532e2038cdca98341cc63e51a388ca11fa809d01323450be617c8e96a97739cc06645a98b521c748529063296b15fc137549fa11e0852a4ec1250045378e0878103042936366f18d8d0a9a362a6f1c5530ab2378aa4bc22f035a077aa46c0e105aa0594a1a54878e2e51ae63886c695bb)) (q (ReplayFast.packedGroup 6 0x57ec5c6421f843e1472777c44d24693a4e29f8c89232d33be016803719dd040e9b6810328c92ac65588ab89cf7319481e92788e6b1cd45e34e5f84ee54cc1a44d9788c6106a44dc20706aa0ca233bd2e30ced0d8e18a831706c6226c10a4d05874228ea37bd3af2775185e6c086171d26397c7458d05178e1cd437b46178f263eec73d40c19b2e3c2c0198d971e161bdc3e287470182185c7774e8d8f02079c2534db99d1a365c78584431b720bac786563588ca479e07691e6aa0354040a681e49cf70b843de876d1ef63b5473d8d36ab3b40fc23e42ed8f7a0bb47854dafab3a407a176c7bd05d936066c087bd1b5d58ce3738582ac633e9c0c84f8d88fa4ecc23c4e3b87de198a6dccf8d1b7131e617d82fd1c75301e63c87bd180d229e05788a6a8770f9c231845b2875456607680ae8f3315b43cc4767a2b21d9c7bb4f0b9d163c2c1758f7e86c708541b195c2ac5f30dc194562da88a359a7ddd4b30aba154c7dd4e979d2e48d47bf55118dde5442b15ce910f7a3de2880d10127d9317e3728c5eac5306bc26e4c5f8dda1bd462f562787ca11fab12c95305ae05740c854e792a632ac0c850fb9cea539a097c12f21f51d7e1cf875eac4702ec07d5101a20217fab10cdf705fe3b12b0fd61f05aa4e04818561f86da06c410493812bdd1bdea5986f68377131495086ed03753cde26a92989cef39dcb0f8f369cef0bec73b4eef812a3bbab0fc2e9246a3c2a79bcdef246a388a73bc2e3246a382a73ace771d820b8c79b42e7ac3e58841738e74ac433ccc1718ebaac3f3e5c78782eb1d1d553637686f50df2317a9f2d54d05ad1d9e3b38d87089a3ad2886ce911bde07046c05097829242d2519c86f221a43ca1bbca7514820ddc51945bd8b7a41c254dca9515360cf449b472d83aa52ea378d0971a9e114466f45bf8b7e0d84378872c89c7432427140518c320142717c1e31ede0fd47174b2ba7ca2caab0ec1492171586e4f9914b1481586647080bb13194b963a0886495772b04563899915764b9454a43f988c60fe2b0bca4715160cd4512561583da08541fc80ed0045584e0f68215014a008ab08c30b12f949464618064a1270294849513d941a29a419d8a3e9eaf39cc89e49a1824a400a45dc9a1149d15462a888ba972749446e943f787ea0fdc29e8b929a5f0af488b80ce9a5b34b47ab8d2eac1f0cfc5345501a002078c7b78e2e87e334c41f88f4a929f44544a75361819e033400b95008d0f4ce434350bf92664d845264515844201b406d90bf0a295836487833312f91fe63fc88b8ac17249c51f960986662882b03ca4d22222a329c1d04b270603fa9a9d11512451fe63fc88d482d74d4c49240f182d603c2295c5b50a5558162278d4aaa4b0274a924f5385fa3d4a1f8c4031ea903c607883f09e8f235488888e09a5b3d3c7a38d2caaaf083caab5603840242840ef5601948227cc8a78a44abff260405d88d4abfb47dc64094249edb39bc6d78f7d08a23de27aec58320513d268d5920f270510fe21f8f4908963d727b0c145039e07b4011443f9ea23db421f8f60abf713bc5c055f98c120a0aafbcd1f2531519635a936c9deb190c32585489a373bf468d8ef49e933d342228f48a4ff39cc06550a7a8ca1524853927e8a5715642958252a6374c6c7bb55f580da3eaaaf9cf4b246a3a12af8cf3d246a39faaeed4692bb957be58282d6abdb1ef479e55c58bea11fa65fccbf2b895526aa4841a897b12f423255eb8aea1192af4c39506d52276123889c8407080c1088196a1cb080487255e78aea544aaf2c40f00c9578e14982b6a84f17d436880f3284d578606d90beabbf076c06755dda62a0fd4961857d064d575e2fa95d6aa330fec00b9518abb711047e655d9857a033a5edcfeb17b6358a753cd0b080a3a9aaebc0f3056d546615e951907f5543ea87841aab770a44add55d58dfe15e433455d3aa160c8aae8c1111f09043e2dd85bf1869040e081810f0245573e0ed91889607040c58155cd855e4e9aae5c65b18b5572638e8cd4ab8f04b41b64cbf997e3a3c1798eba9e8b3d1473f55c59d0a3cfc17e8f6aab872c1416c4c1785ae079c60b55c1a7da0ebc9e38b889e57046c08e8f2aab7f38cc74e82e91e3156f67968e4b05d23ad2ad2d21f2b492c1e8888a48959f0fbc94c4ab395662c1c5674f319d72393c1748f30ab7703bca6f54f7a55253daa68c1b32b0526ae2ae8ff486b70d6c1c6499b93562ae44cd838315b53c7e18a835504290bb617e82e31e3d0b9617282ec9357534458f8385135553461bf94d0ab7338a474955b78dce0adaadac6f90dd61a12ad9c1d903a608527acc6f51eb121162998844ab630b649c09002960b04a45825511aa2231c2ad7c5e70b054b1e37692c699331c7c64c55ad8cba1a12ad5c1af2881392681f84649c7f38fc7248449089e38c2ad4c5b90869569e9e486212a9b04b4094954d05a95696962838eab471c4ca7c4ecf91923b3aa75d3811c2116e62dc94eaa9af0fa46004bffa9ae154c5ff4127824e0d32965c12525953b3e09d86949b1f363c1d88ece973355ac51e413f88b62e6409f5585840211926ddc3a31b750b6e6eb81bf1c950a7e1af829f05b555ceab989229e271bb43718684939b3c4c4e64b9588f2119461894911729546e5349459924e28fc4e28a64892f125ca1c532d8a7e) (ReplayFast.packedGroup 6 0x31488e46af8bf61aba315c8532795124e42993e3044223ca093c4af0926052409387190c4f189c3674493824e1c6425785ab04e20aec23486070ace18ac2498bab13424b2c18b868e8c57220429d84a50d9e1b1c0eb86f30d325444573449388e616ac093871904e212bc09a832b0a76124c313c38b0d3e1b1a249c56717ae55e4a889222824f12bc2498bab024e182c303838d2aaa4b2a249c127095e556c2d5827b04e2106c234860b0c0e0e541c681d103ae0e8425281ed09260d2461f8d328927106c5e78e9307fa199481a43618d6e560c80b4127895e0ffc2398469024e05240c2818b0296050c0c68493175649fc5d585f90c16181c4d08a7f2cde0c5c4ef95a90dfe21941b0899b1de23e6c7bc8db3090e34f2249c4af024e06340a1814908e60ffc29d84a50b560d1c1a0841b0c16181c06785670926124486a84b713be40a42d3ca3b1f21124e249849b13be189c6828f908927524424984d517065982249c8650a35049e29d84a50b56049c80f862b03ce0c5c3058607183659c42b38492824f16ac78684a508d212bc1ff95150b4e1c7469995b529aa3c4c40b95ad0c4e049c13d82bb093644ac56f8ff717ba28ec1738766aa2b11cc257813506560d241388bcf2445049e09386e92a29488e1739222ace7076ca325671991259bc80f50d1855a0d62573cae721a2126ab37d035062e5242749c41b1d2615f41fe550f94d6261451f87fd14c54f8e42993cb12b11476383851c936f4f8c4db534784421d7a749c41b1912543c7499346acdb4bd4ac04e4588961104722566b9a9e35142248cdeab23007424a95908cbf472432f55fd85ce254c67652cba59629faab8d5fd07154f66ab8892c93d3139454344cb899613c44f453cb84524f2a53fd3d914fd281e503933b933a2852503ca0f141a27bc509933b140d1cb606780410e59488e50c891f1422488c50a5669a09e1372b33ca09142a28348af8a1aaccb036c07188daacc7027407a56618c4e5752b2fca0925ea2852813c665204d58ce9f99566abfb4c4418b9034abc74d64af948b7916e244a7a0cd651a4a0bac6854f059bba366c1758d8696e7140c283850916e501fe03f91669d0f3d0474382e31e09566e02b826e98d71b94b194b638b02106a591c9df18d527a626584e51645277e5b19203139627a427589dea1931bfc2c190c8878b34ec7bb8ed7279a0f126cecab921ae2b5a4ccc9991431274687d8d9d13a155feacd8ffe9e131c442664ec18e3e1a322ccd0730d1a166456a4ded9d223c4416f8f4085e73c246f682f305de3b029e7d1ef2cba0b741d08cc2a6f3229c26049af936213944d74e9983ca3e446d88f8f1f0e3a647124f539c4e3a441748f108487154c1214e779cee44324ebc2ef1ea5167e2cf93ce8417082c4eb51efa3de0be25b4ce8326f12d8e5b18b68aa9f174cafe429f81520a7a09fc411027d2e1e3718b869c7717c471d55358e3e4112075c0eb2bc518fe079863ea93b0924a4e48998a760af444c548d8c4252329e7c71d279d54ae362952aa073091ca9a49d783fa275a79ec3a320711af61c086bc859b0b8c1664b878dde55fa4f6c5db0bba14c24f3c2f71e79124e249954e93c72e1c4f389ed09ce278ab2ec2f912a60b72453c207041e229a6bacd9f038a070c6ba565b8e7234f2583cb07151159664f9911113f9595e84781e2acab09c4aeb82bea4e7003c93955c7ab9a1bfa5c6c14d028a008a5c3cb8d09ea13a45c34e1b85ae571c16a4d9f9c363d040e08d9eaca726341bf8a46aa2f52e47444def9bde0afa162c981131a263c16288c6a10313b44c6475d9f3a1d74ab94f9d943a444451245bf8b7e1bfa365c71b0d953d1684082be9d13427c20d880f2a2d04b616b82d5025a42b273ec5850a1f019c2874e2d84c60afa710c2b5057d37ee8be895302c239f26dccdfb143136766dc8d9d1bd537ee48f8a15138a28226f7c263262924d649a8a189bdb3a4417b8f9c85f337b47168dfb05f237ba6fdc2f305e237ea6f6cf451c423a2417f8decaca301fc011554d8dca5532b27c08d22c159364f384ed1701592e23f840f08c958fe8be963ea68308a49a055edabda39fa784cf091e81592627984e513c538b617a82ef05ee38b2b23d0dd04dd3d367a687bd1d0d0c86191832127d31b949f4564583ce12a2b21c41b08ce0ff2b20c275262958fe16e8a3b1a7e2862aa4d549032d4ec61358326926b2a6c19f89349333266419f8910a6972c141694ced99da495c9a58df496d34ec45b4563d90b2079237bc6f714314ffe1388328a15f1b6c1255081a102436c15b48cb9206232c27788fc933b26748574ced9c4a4ffc747499d89ca13cc4ce4cd799b2335c1808ceca4ef49dc241563ba366077ab1cc4850ff958de6d88f87088e3e42b1ac40b239157ee29d840b2c6a11faa59d14508c95066a0c8d64a4ef102c8d14fcba4ee3dda3ccc0310f313eee0088fca9d4b3eeca598ea50a9e3a8227fc56d09fd555618b83570dfd388e71183011efd4f661d082d29b3b0bf41718d9ca7773a7478c82e31eed0d761c783a106b94ebe06d92f6a6f314ec35a90f0a5734ae49bc536d83863932691c4011a450d7610a835d0dfd4b8e2528f0d0935494600d95549ec307547b04b839a0a301a5b4cb6909da2e0a8cbc2d30c520db2786d3d9095d3c2e9288022971b))) (q (q (ReplayFast.packedGroup 6 0x13c08a81492582065a02fc8c31ffe064a027c1150222000411981971072065424f804f082611ac23a868b032a0584108820704660ae4141805f0a7e254c41b86cf2cba58fc90f82590a7120de34580f7071653ec90f85d3106e286499d8f65273a214a41bc68b1e0a20dc3b3931d287d20e600089ab10b201e441c85330ac6058415c94a8935700040ca49a58a7e14dc2d794a8810f579c63282828003021c088800113430524a1b499d8aba1d522a7c0d11d86155476240d18aa6153c2a68ec680df506403788a31d6d01be75382eb1a4a101479040018002052c0a180d1034e4014119899d17562e8c037840b031a06149c4827123964f140da949c933b0344000806f093e050c0a5804f08ea102c4ce899f865655924cec18d030a43ec0d3823304e24f14011899d0d9e277a4cec8670de650f2308cfeb1ac63ae498b8fc481a300040378475093e050c0a58185009e08cc1c583a1243e0d54068846b020e2e8cac18610915b2a048408a648c230cacab283711e0a20dc3b39566859b3bec7c88f2d1fce3ad47ef85b505990d561d0824906aa40145e945399e5a357c7f38fe91bae3e4475a8611004e14e2429c8531bbd22a690f90a9053a1a9426d48a385d63cba429cebd1fe226947ea48379e5a3fa41758eb480df00040a5804f057a4e241a382b900de0f4c29b8772902f4d7c14f4773865657f414f406f84e200049c48111020e052c24f818d0656013c119817101ee0dc41ca838b22e20e8490f8ba3036a4ea41e9854b0a6a10ecab28f052ace01bc3b3c451088e3f42037cee11abe01bc75a473b95ba2b02338c58d288919be544858d15150da61b4961e8c7b465cb124001800208cc08a9131213e4b4c195804f0c7a11d42e4c5c92ac918f608a82b920de000402782332262427c969832b057a0a7c2e4d64505c90a7e50b897b141628244f78a190bc2163410e8c9a84a3292c4c88a6929c22a2a000c29f079e0ffc119811503220574407804f02e203dc13e82b9072a0e2c356834b0b92091c680874122ce02846b788e904a2358400083d10ede18f47628ec31bee39e42aa8fb68c7b094c9fc89aa84a312a46b78605093618341288d0b1d7200042a6873b106e18f475d42518aa609443ba87730e7a20dc000863d1a522ecc67e45c9822a44c4119909f25a6013cb2294fa8b8b35b467d83011a190a7e11981150322057c898909f25a6203ca5c804f057a0ae41ca9171053e14cc29b83fb2bde53ec3a084792552119214fc39507161a7c119819102ba44c484f92d3101e013c1e9800f0952079ca7d829b226a4152109c39507161a7ca2340c594c229a45278a671b82297a05ec215160a0a7a027c4a3009e04540ca404f8946013c06283470179031e7488f111c4e2ecc7cc40bd817a013c195849d0946159494a864d04ee1874043909f2462137c1ca836b1476031c23784351d31031eacb965e817b013c25180bd018b021c9189436817b031411991710c86191c027832b093a128c0b880bd2712021cb12827d018e392c7ef8eb51fca56f492340c78aca021c8988233213e203ca5c9389018d05ce2f08c90818f18b415e80c71e4a565c36286c32abe084c5c48af9164a27949e3817284273c94acb930b05720e2ca2d82470e8239241098b4716fa2bec55187e116f1084e2c69562818f2864570899f15522b04566821d0ca616349b6930c818b013c24e84a30aca408c92e909e817b08cc8b88647009e128c2b2823324ba0f4c898880f213e004496993c9065618b415e82b901124914ade8ab714322b0c55e866f152902264ce8213027a303c3b3404f894615941198089213e06440ae815f017a013c88e80c70a8e4f04326404f817a128c044909f009e417c2b288a2809f02f406284a3079e11d44ef8089226208cc84f92d3032205749e4832b0c5a0af49e08817009e2b5a05ec0c509460224119909f032205740af83cf093a191c8119171017a447444a80c6817b02248988233213e4b4c0c8815d27920cac31682bd10a62994027ca15151222a40c881512262427c969880f0b9217145458a47150222544498897144a29e44c693c7073208749c285050346459c32987b10f6a4684048879b109e07ec05e83b102ae483433882c70ada013c84648a99d7e394c1748f3490a70af442993c72c9a2d9a429c233011206440a89131213e4b4c407885315ae2c6457989cb16aa2d7410e938503461ec43da879b274a2c24859945b06b211ac54f8bc11699214e4c684ed1501205e9af83951ea51d9e2898816818b031428984a30aca1d9c0448233213e06440ae815f10a622a488e80c70a8e228a454d09f13be417c451c3470c99214e04491310466427c969819102ba4f249e095bd14311d9e06284a3011244c4119909f25a606440ae93c9079e127432390230ecd205eb2492428ecf28641198191213e0cac3b340c5902e128c0448565079e12741ff866b226208cc84f92d3032205749e4832b0c5a193482f80c4902f128c04491310466427c969819102ba4f241e783ff065612743169023018904f609e929d138d04f627984e513a903162898233213e0644407817101ee1d9c09e899d018a44748d8822b1f52228a09ece4b1abe3ad4795813d00011d9eade8f2525ea03160af815d0426447406291b11152139445642138a26084c27989ae818b) (ReplayFast.packedGroup 6 0x2684000413da6be3072082c98306fe28f2063c44b185d0226196833b15f9021ea268aaa80f3228497a88a480cb112c5c240018222019406381a70002083c07280e71ffe04148664001822a01940ca80c704664264969820320ee000415e82b9053e18b4250878100f211ac23a83690b0a16742d6808704ee43a439185f71c21021e81190b3010e02245588c21219e1cea044d4571d0d021e04488ac80f301940ca823321324b4c14f87810572031c0d380791ffe080c83b82bd010e04f41768a3b04de1904324909b0cd6069c23c903f08ca10c4217914d13be55da137c9a5108a09ba176c2bd06d60d9c37186ef27662e5209ec23300ca065414f909925a61e04063800122e2191c859813c853f019415c80c7034e08cc0cb815d21324b4c1018001057a0a7c1ff846b08ea50241b485a50b3a1b3c39181bb05ba2834432841d0e822aeca94937b28ae57b214fc06505720654063823321324b4c15e82ed053e426c032819505da0af411980c700f241dc84c92d3034e0ae414f83b929c628ec8e5868b05ba080caf395211ffe11e4232842f04b23e4214fd1cb05ba515c14f42ed80ca031c119909925a6000417683b906d60d560f384a485db01940ca82b90466426496980c715be01e415e82ed06d61a8c032823320ee000497142ed934a254a137c26f21d20a0a0ddd5ef270229fa09ed45726b258ca063c115018e421c1ca40c786aa052c1c583a1072a0ae40dd837100ca000411982bd020e4b4c80b82ed08d60d941238d010ba6416414a83690b0a16942ce8ef50bee152482f923f10ca031c98e813d287e2ae209ed0d7045604f447a924286d355245b1828286cb4b4c1c583a1042a53ec12495ef1f4e150c82f843485db0e2c1d0821502be405c9698395010e11e4176928b2a421c5c4408cab08ca30c4a7d42ed8d3e47cc4d2905915de1d04176435580ca0652176c465266240fa0ddc1150375094699c921c8377019484c417396962c4c3fe8b5081e338a461995b880cb0454119806522e200041958171057a0d1c15c827104fa0e5423a8538818f272c5b28b1902e62a7a060ca2d06f22602032c27d018e0614000806526ee05c49c48347057209c44a982510182128485186ed231a09dc96d8a3b277211dc28d40c1818e052c0a1818500ca09c412881a7200a08cc0608ba30df21bac1d086f323c61b2451d8b228183030406381850296050c0328347057209c49bb938904a2069c15e80a900464f141f587728183031c0a58143065606140328347057209c49bb938912a609440d3900504661d4c9bb81430296000415e80c108364a840dd91c7053e02ac8c689d0818300042b381a7057a03dc07883ff08d60fac1dd94d10366408450382ed1bd64fcc06040f18ace069c14f847901e238ec22d8461036615242e1869b13a10946119839507160e84083901704a20a6687f91c70942430a128c38b036a06e41d0800104660a6423583eb06c2094214cc001057a11e4078845b04a322247ff406584fa019205ec5a129c50196128824700ca031c0008107083611ac0a1814b030a08cc15e9389068e0ae414c83a1017a584c39180a906ca0a6c9d385432ba90a6614b8299002e551a05ec23306aa00042e983d5057a0e8456f869f017a4b6c2a185bb2baa1c04367862d10ca0dec0448a6486ab0e2c1d08da284a301942358001018e106c08383ff02960cac1198171057a4e241a382b904a20e54391956526be301c5d1835506d20b9a1aacc0721b6211413b94eb0bee58ac23b95d513be1aa428d425180ca11ac00080c7029608cc07b825106aa1e04367437b93ee297c51f8a67130a29942f080e3043a4b221aac32b2aca069c86586cf094258cc4328355204606cc024837a88ef11dcb1584511b010dee7cf92b306f64eea1aad4252b061b343758ba284a30194063800108d6050c0a58135057a0dc41c583552622516cac1886504a2298c4c28a65278e206a26bd18d283d0f1699c941e8763135c26c94cb09490196063814b02860d1c13e827105720ec40c28001046605c415e8545020e069c032802306560f14055875380062e8a2a2c0c70296050c1c5835507420ec40c2832b000208cc15c8271020e368c0328ba3262206d47ff8545087621946a8894c8c7b319415b95d727690ec6632832b000205c415e8347057209f41d8847908b60f161e2829f2ca62194acf43c5a7720f121d8c001057a11e422d837104232194ab340c7842208cc0c8816102ba52e44078001057209f406383b108d63a2429e829915be4a621d8c0c70466064413e827105720d1c108816102ba427c89894b9101e0cac0008171057a0ec48b88539902e4ee484284779d2a3df46a087531db50ec61d892990e462b7c9a59543272611da1d8c741076111deaaf8b948763440c09540c78466064413e82b9068e00040238211034e459c0b0815f02ba427c407832b02e20af431e963106ce0ec41ff846b08ea3fdc29e8435095e5594316884521be1214063965314724dec23b8a42818f3604063853908a239bc7be45399cee26121d8c995053e34e451e8a1f14b227d44c1919f149e28bc89c8d8105860ec2108c2330322058484f91312972203c00083950716129c34f81e729f60ae43a084e10255013e5078a11140a1f844f74001809e0524000821102160652108c2330002)) (q (ReplayFast.packedGroup 6 0x30bc74246118c223fe2312c6e729d91846308933d1f61185e0a681df0086129a308c44d0896376a28dc4910f064124376932a89af1bfc18b9030877700ac5e243b186b20ada1bcc9812282231a1b2c05301e90ca64e1879513710bfe036957284972f9c6a44169879e011a05ec0011605013e13e80bd0d9e05a40278111045e0ae405e911706560af48558a3b0495059e1b89566817b013c15c816906563c4ca2391170179040e03890b1177d02f61b88610809f013c0b4834305da0bfc000810302ce069c05e8f13027a0d949b2846b0dd249cc19584a503ce041c08b8329292212447fe851b07622192194c9df086e0ca21b2c1a700021ba407b849f008a102c92f943d13be0d920b3c2bd1e26135c09e8167277242147ca4167834e000437480f7093e01141e9814f24be50f4299816713be0fec1b2d0fb06f10bfe109816885db0af423784750e3e3e32172c2ed128a088c560416984fa05a214dc0450ced05a6000834905ca0a6c088804f04e2041c15c8117024605a417f4329a1f620d217fc32b05fe1b3c0008db92a363a941a48309065603dc19483ff08d6185c51d8caf2a9e0c541dd4329800236e415e824b0e76581c5839659285e18cc2f0939485ff0af4367813d049505a60d38001008a053c3679657215605a42e782ff147658da172c00106920a6c08882b908ea013c19583290d9e11bc11b82e5057a0d92194c47508de08dc138810706510d9609e93b906c90ca60d3849f008a0f4c79e903d200214cc717429b8652013c14d8107022e074410a8151009e0dc409a832b0f55184615e824a865309c408b80010692041c027829b03a2085440b82b9062a0cac2378475065211d48b882bd01ee1894308806f2109205e0838117009e0a6c0e8821502a20dc409a832b102e1eae00085452cbe1eacab94817809e041c15c8117053645c41b8832b057a092c0e880010692085418a92d50dc643aa14dc04f020e045c091800106920ae41389273029e0e541c58013008a3c7c2b38bcf102e36d414d87410a7a150c9fb849b0949205e1c5869f21864dc23fec6ff063252d23cac4f709d626fa172c1e3215641f44328fdd05c90b6e3ca920505b51e567128db103823e42027c27d009d0b961728a688dc31b7498946778ac60f4a2e4c4451f4910bea5883d28813388c74542ff94d20004a2c42ed844a08ac4a040d186264f92027c04f085e034408882b905da0d0c19585c885db19dc1ea832b00020af4b2c873b160e1784ab282ed08b6546c17f83c108120794ab142ed857a2c1c00081e50d9e245cab1813d05d9013e21781170572041c15e847508de1b841a1804e86530d2419488170cca0fd2194c349102e02a496183288dc311d421782b906561e52217c0d1085e19de20584ae895b0e54960929a885f10bc06883d502220ae419584ad08b619dc1a195650dd61c5c1b88001057a5964ab98b071f3a17840a987ab027651443b983890d8e1a443fe8a47145a290c38886e08ffb44443898a350dc229e23b9c98d222a2602375d4970729092eb2c9567160e1784125467786e20cac00085452a36596439d95730bc21bac432424bac0e172c3b9824a895b10bc06883d5022e044415c810704e212b433b94970fc3430c95347ab8f5649d452347ab8e2649f233bc39507161c5c34f94511b8912b61b8832b000219dc2a296590e7655ccab285e111d20c5418b82151136407c25686eb8782102452b92f1147910262c693ef0f561022217c46f08ea034408b82b9020e09c4000842f06921c7ca408f131b8910be3758bcf07ea4b0c21792b885cb000415e8a3f149e249c53382230ce20e9a0ddc8650189034608b82b9020e03443f0834303760cac676956483770af423a846f009f1c7c0dd82e52902013a3f0c0d105721f843fe40a9862a02a241ad3cd1b39205e5e7816d015302a410a47fd800233b46dc47e1865611d43cacced0c49034608b82b9020e09c406883430f2a0cacab288e9062a0c5c10a889b203e12a23cac117020e11bc3758475065623a431246eb857a0c54375871b25351bae18a8b052b620b44a96462580020af450c89ef1412282c50b891f0b1a178460640d18222045c15c81070f2a00041a4866b1ade0cac07b956501a209249d493e50a7e14dc312951d0dd51e5600083490cd635bc15e80f708de1c7c0dd80d10e3e11bc23a9451009d03466f981e91a221e8c2b5804d00e2034441a404f809e282a125d0f90496291a3b9c24b2cda291a3a9c41d0f2919deb2c8f9d0a8a09bc2f0873b0b1a4fbc32986768e7755d452542ed8b1a4fc417646eba8820e52365d36314911b2627988ac81834dec0608c208d53570c194437d86fa2932351ca3f21ae2992311c6c7218653da2c8c4b70afa188c334454580020af44978a89151e4bc45244539a5de164217fcdc7279a0bfc71f44d98ab2447c9ed44798d3e1b2a23bc71b276510c62bc83fa885f14fc8d9921687770eec9e68deb05c6363a1ddcdeb24e255ecb35437b9bf23cec76382e91cb106669fa8198848b0914031802286f33e0c7cc965b1d210da6367813c86cf02ac21c436594b2260c51e89f51732421489c42ed931a291c544946314dd0a7e19a8a4084df4dfcac340a981520d7c62395c28467188409641bb960a06ea000c11502220002101cfb91e3a38e45d98ea28003) (q (ReplayFast.packedGroup 6 0x25fc9bd838b05863102186c30d0a2604f43b9430d930244444e58991061a0de64bd832d12f90b161bc899100d2243c00085f90a2626044e182c486f301a44878001118e08a499188190f6e17e4289837912fa2604162832d12f50de6388830d00d2243c00088c7130204f4588430d8cba01a44878345243908fe1ea84be81af1c1c06b8e1682a7204c0fa910880d3260403489ab1319035e0fa91e480d3035c4bc8069131205544c08153118e269411f898300da477c3ad874d0ffd08fe4c089a502a6231c11f94ef0e9508fe4c080d712f2054c46380db0f6a1ecc3a787e5107a119c239916b130e26144c785df08ae1c4c2249238836305548ef41778446194419f8c1282a711d44c180d712f201a44c4815505da26440a993250c6e4cba0a9c46f130d035e4c080d702a60aec1ee898e82a7035c4c885ad03623c4ca238069131226440bb897b02a60d0c4be82bb1302263c6b387b10f364e944bf91bd05821ebc4238993027a0e54a48898b171626120d8c0d713220aec0a98981131e359c3d6871300d226240bb834312fa19541cc83a50a0e0054a6586910ed6177c4d7417781ae26442d6871f00d226247c594091932429432b865912fa260411183a510ee25ec94591330c8e264c0bb9237052225fa0bbc97b12fa005470d81b1050e25fa0a9c0d7130205c4195833f2c1a264408dc65d1f15035e4c089a500d226244c182b9118e26040aa91df0eb21ec4a7782bb131d01a62f3898f01ae260c43b83791322005438f865b00d20e9437f85a1132611d44638467130e08840b8898126ae58342f2898480d3179c4c783791322035c4c18475118e119c4c385df01ba1424110865b10f225e41cf89810e263e2c195834311224254a7c8ca713b625f43da806900d615342da81530fca07ec95780991041035e06b88c7130a179c4c7846f130e08dc1ff81711302088c08d832b2c1a57748e4411b8bca45c44c940d780da179c4c7817113021c4c06b89790bc2036c8a981cb04aa0cac98a960c81af179c4c789810e2605c41bc8991044201b44c28879054220ec4c985cb26ae25f4b06815303960ebc4ed80d701b21ec43da86dd0bba1d643cd874f061a05dc18780fb023600bc11f483b86f226441d2898126ae00541bc89910e3e196c37f869b0bce263c389806d044205c443b897d2c1a054c1d787b10eb245c4a0f864702ee07fc09a90a70ac612ba2f3c37913221c7c15e88c7044211cc4c1806d08da261c82481ff00ea0f5482587490fba452c15d897886f30de44c185e70e9711cc4c745e793020de44c183dd88ce261c4c285df13ea0f722f2c5df25610de62f28379118d179615e898f0b1a26042cbc33f2c590de6185898086e725744bc430b844201b4387833f28aa072a00ac9b9130600544c8830b131e0af42f485eb118e261c4bc8379121e01b4110904b0e961d243ac87f50fba0dcc993914b12fa26241ea91c886f30de49c3898c86f30c2c4c785eb12f217a44c382bd118e00544c889b91306176437a870d231e48f4408880d109e41ec3ee885b22960954202898118b25842185c015132226e44c185d90dea4fbc42087e506f2231c2cb890f06163704957898907aa471a2cbc379118e00544c885d91372260c9f788410e9e01b411085952096036c4a24379802a26444dc89830b1a1764000890f1302088c19f8c9a802b00544c6909b06f10f5e06e904b07ae1d221bcc015131a1b9c9d985972a420cac1bc8585121e181c4c785d9118e088464d89808b2f0de42c2890f0c0e263c00a898d0dce1764323897b13261c1430193b31086231c4c087b7067222421bcc607131e00544c689b913061b9c37a85970bda0de44c345978b2e17c44c38607131e00544c689b913061b9c37a83798d1a0cac9d983788b2f1b9c37a88772aa100564dc898310ee144c41d890f0002231c11489d1131e17a42f285eb0bce261c4bc801513261c1c9c5950313121b4c2cb40158bce17943778015288d27464e8851310760d1c48749d18a2620ec48785d90002231c1148c9f0b0a446a4dcc8771372263c4e8938f132127464dc898f08e6272c4c649b993a21b9c4dc8521131926e62fc89cb137127d606e8221140d27464fa898f13a2243c41d8467130e176423a8985118e088406e8981140f0cfc9df8a0593b61ed43a787e5260203f24fac90f08e620ea4e8c87713224e3c4dcc9910b5a26449aa898f1322243c41d8475118e088437a8ec106561764a0f89851326172c4ed8980935f119c4c3483b935e26321eec475118d0c2e4c385f512f2036c487830b131a0f7439bc9b923550c2e2fa89790bd2263c2ec86f508ce43144c1898927de16343c4883b04aa213c05f832b225e25f4185898087bb243c4c385f512f2036c2f4898f0bb21bd411493f1130646dc4c48bef1156204440688130b0e1fd483d874d10b603fc12a804b004e01cc62c873712fa40541ee91429397260488889c3867625ea4dcc74d10262fba4d7c981135744444d2c33912f525164bc85f5130d2506356823526be2604984898c914b29847848a649143103c624488d85a60b5400e8c469113178483480e320e90c8e9b583230c421522429d1dd2b8d20e69f5888c906f20dc58c822312cd20de115958c906b2c644b3833915ad205e5248001057a529451347ab9446460c4f847839e96) (ReplayFast.packedGroup 6 0x1014026802b07760b843aa884d108208843b6870b0c260a324c0d4890fb525fe01d947692fb0b7c799497b9f7e35742028fe0915b0fbca5046c98176234a069c015115a1b24069463d841208040ef405d98ca575c02e863c923327845bf45afa6ce57ac2d748ef8a762e32341c919210e27922cfcae1057a23ba1d0ca19155e0cd45634359844620e2140c22d000214ec0f081e5213e027c0d4803b2ca1061e116814912fa0a040a4906f12fa052410783a1045a3acc0d68001030e09e41dc952106b20dbc15b91d119550d6604181490742061c1dc86832a4225f4107822d000214ec4618359052a167c15f4683830e0004a3c897b23ed0e864be8149045a1a0c0c98eb3041e569c4be81ad000214ec2cd856107422724a94497d82920d1c0ca8083045a05241a381931d661a2c852820f128a25f462d8659000214ec4618295226525f60a48347032a020c0a4822d068e064c0ca8eb30d164294107894512fa51e40008359057d25f6000897b80764b7a4a2c1ad128925e614782be92bb0aac1414945ab4e0dba4a0c65b25225282187ccc3061d00c60188bfe92770be450c49358a923744075490f8dca0c5c53f48c784aa4c5245ec4a510b212a243ccc5f097d21de100820f032521a600e800f051e47e23b4d5571eb20c9a296c1bf0029094e01882f704a614b489144b38aba00ac3b443df977e21a45f1924b09660f7a420c553251a101445e483b8aa6101402683ba9043070400a420b8dd2014c006820b03aa322a40bc2bd102d0fe60ec83f92b651e666b28fb3080e3fb23b9c45b08351dae49a8a9b06760ce449d474babb63f9a07ec0fd2356124a37ccc7908111b4e02583ba8d5314ec008801917ea47ea31ccbf505b118deb1d81e484cf099c15b45e7a8c2391471a84451c611796283850516a5099613282be8037006c1a4458b857e0ac414144bd8d8e1a1c34d86992299123e6e882be88af4c8482d4423a7fe0d221eec03124d64612129c55d05ee18e412943a5a0fe560c0ef43a38bbe27d206fc11d005215ac80a87e913da14c45f1848f0846037c22b439d841e12f21bcd21309010dce1bf801486c70454027436189ee13cc546430f86c64f92186c1e505b60052162c27d07b90a660f3921f23a9049e15e812684bf32bc35441cba0921c8423e412f88f622bc23e40d9a05e4974a1b4015802a26444c0897b067604ba034c27f03290056162898f13020054034890f0002231c06c81cb0b0a420c4bc944b06f1072e06c82c5131e0a644c0871300d2243c00088c7044e0054345897b0c8e0cb409e897d1622512c3da874f06e50366034890f0002231c00a8981058a263c38981cb01b207d411393ed0f6a1d3c3ff80fb06e61ecc41e87b10f360a64a25897d061a16142ff8c9b0dba1774187825f201a09fc3b693db1a050c36034890f0002231c00a8981058a263c38981cb01b2089c9f687b50e9e1ffc07d82990d16191c945813d1a563d0c046827313063b4473f858b0f310a661958069121e0a64097c069121e00044638981044e0b144c793ed0f6620f4186898d210e264c09789830b1a17fc2e58984825f0c34097898c858b179c03492d7121d04be239812f13090a661a38990825f263c034890f210e264c00088c71302119c11385e5130d0056186898d00d2243c00a909b13210056034890f210e264c4bd80151312000446393e7130100560338069121e0b144c18015131e04bc87f8299093e0b0e2d5841a853301a448782c5130604bc0b192a1131643fc00a898f08e626340338195065626044bd865f0b56261420d84e5093a39d486b412f92f601a4487816300ce04bc0c894b9032a00544c782c5130601a4487832b02c643040008877130a25044c9840b024e3bd4a9c885c825f0b144c18069121e0b0c4c8800112f604bc4c08985019e0cec2059358825f01a4487897b058a260c1f189870586264400a898f08e626343868163130204bc1d286f907460e844bc91e312fa25fc9bd85e3073a262a097c069121e062c1628983002a263c0b1800110ee3d5c4c2818b02960fac1f180010816049c25090a310ca1bb4a1e8360802b0b0c4c882c5130601a448786d300ce000446386370dda1be4333897d0ed641dc407832b12a600544c3812f07aa4abc3f387b70e9504be16289830586264431b86ed0df2199c4be876b00d2243c033880f0da6254c00a80010bf248b423f401580d2243c0b1801510ee0f8c8a292a108ca43fc80b8c31025e0a64966476b8e1601a448781630002231c11a8981131a0cd492294ef0f6a1ecc3a7876b130e0f8c950898b09ca26123b5c83d00d2243c00088c7241e482422889848e9753bc4c0463780d2243c8e383d50002231c162898302c641944c392af0fce1edc161899112f6260419d94ee85870b144c18069121e058c00088c700ea0b0c32d948f07aa264c8f18987131618dc4c792af0fba203490a909b131918de034890f058a260c32d8347289d0b16034890f02c6019c00088c712f60b144c883470cb64b6490e91e3131a26049af920321790b16034890f058a263c96b85e7861a2632162c58d0bce0b144c645e78e1601a4487806712f60004463908725b2264c19583410c6625f44c0865310aa53ba1eec2752bf10b0e034890f184a196c00a88770e2e168466a86ff12f6079c4be83a11302)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x119c5868505162e07e435488f10762255c2ca842f16391aa62848b130a0611bc58c442f8e3e146a1d8c505162e141c58a8503163208d40b1927a85031e2c42d4203a5f2285a0c9ccaf181d057e00082bd128e446c285407f801a005c03f415da9de4e34957405f844e50ca012c14902ba00942398c87045a0004875805f095e0a04373827b04e20f3c15f838d22620ec20aec025190e08b400093c1108a4124140805f0dca1b8c0468467071a09c462c9131286e09f44a28f852a2d0366000853b010601f45764025804a09ec02f4025845a00940ae81492936427c06c853317a505760a48001045a412437181cb004a116c895949b0d524a62012c22d0002072c82486e70dc6426c4578c8702e248b40a481952932427c898943702c20574812846528ee009402184af0c2e04ac30f93c9085a193487495530a96354494390850542080c0b883c90f761f14138900d0e7e34549fe807280bf000429d822d21d6052491092bd0dc61b9c0ca81930076057c0ae805f21e244ac94c8415039610bca9244cd890a134225ad14d2149037e0f68c48805308940aa86510e164c8c25a915d10222034026884f0fba05543288225096a466c3858fd711ea13348ae860f0b1200a406f930690ab1c3c42a8a9a9937156488f82e08ffb09ac1348c710ff92a568c685831529322e29d82bf1ba2498a159c2b3057d320602b959b0a9237442e14c7d93220052366c71b0d9931e66dd8a7e98d33f9c0e08dda8d8f1c6c363869f0d9e321c1c545f38be6099a5e5c015043a086c46a424d979600ac1264aab8a423ef2001c0031555317e001940287f3000c1fc4c518006424a12fc00304bd21e6001887890a7000c42940bd800602f226bc00309ad10c600184308153000c054430f80060c3a623c0031e3d1ff600187fc9883000caaa4c3580064d82619c0032afd308600190c88b7f000c2df49c38006270a60ec0032975306e00196149827000caea4c0f8006570a44ec0031139043e001810e960b000c5824c0d800656ca2dcc0030b71301e00195a88257000c09541138006044a602c0032a892ffe001956097e7000ca954bd78006548a5e9c0032a252f160019526977f000ca6545a9800616a25d5c00324492e8e0018de283db000c0f64579800615e25cac00320052e460018f009717000c7394b87800638425c2c0031b892e0e0018cd296ff000c6644b7d800632e25bcc0031945219e001886696c7000c645485d800621725a9c00318f92d1e0018c34964b000c5e941238006048a37fc0030dfd085600182149647478c248941096130b7c17a8e151c1610047064b0385ee39422bbc22122c504b609690ca868b0b2c86c83450aee2c0c8bf8b2504f206522bbcb0321b20b4458482cb068a000429d8649164a15dc59185490b7645e413c9098964b0b2c1a2865d0002316c7164b23800615dc9768c3496130d1432e8b09030e48741ca4b09a5760e32583c18707192c0e32e82cb068a00049a68e2c940b089c2ef80dd140a53ba1becc811a3e464c1bac01506ea0df257ec6ed19891ee674a87bd1ef91b869f8858d0dc10eae1d587b916c92bee10d821d12ae0004478436380060d8a57cd609296d2bce34685a315a92bbe00190932a892bb6001822d293d2b9e11a8ee895c3196c8f14adf8e2e191c001865b06c61a2256ec011059e54da1fbc45b07ed2b4655c8ad915a2568c4764aafa4f240f486d4aa5808651da027c003009d26a619c8a3c9347011492f4997932e268c5528383155d268e1c2837f15d9265e4d18997070226a256bc22121fa477a566cf771f2a1e947474ac78c0e503a560cc691d092af6001804324fd254620c95e4848b254412245eb8bd65712464ca49057a235245fd1af256d090e025856d04851f1e2ac87c6916f22fc46488b6957701f4041802290c70454141455f8abe00e417087750f86218a555ccc90d192aa63898c048cbf197c6d741c3838638ac6bf81c51ca52a8e22d9070953f11ec093847e83872a7c0e181bf1bc12a7e6db81c11f352a6e10e8c088207101402681028f174c7c3c5430582760dfc1834303860a0c0c09a9296952b31c43664a43814e479c21c4a399f9e11147f24a2d821a05045164a358c0e120a516c415144b082c8e94a11a0761fc43bb8830940f000415e9200926b2eac779401f803e24d20c0c5590301082e001820a8ba3155c2e8472d80061cb24fac0112b21125e29f84968283000c0a0490f80062fca440c71b110118ae37a890e858b09fc162439d8dea0e72076c0ed2891124e24985130c551bce3798b868bdf321c8b640eb8bde03aa064c04101920754001918093db08ac289891700024d024f2d2951cbd27860d3950093a30e1476749cba0a657024e4c5612919270e0208f60937340bcb1e44978a6e125a4d7c0031ead26ae0a49220934b054c8fe48bf8432086c10e88be9327257415f49919aea367c6d481bf1c3d263e111837f282631424c6c22d23f50bfe17f8f46931708a48aa80fc931300940648d6e930f261c389870916d9261e58d8705163d26161a393dc930748ec8d54755947e27dc7d58a648c27184c21443bda14a327c2e140c3809600b42ab924d080e15b43dd80c325ce0ef45c8900d0bfa08842e38bc689b3417c8894181889202549ed81810b6611241ee84ef09b1184e94787da851b) (ReplayFast.packedGroup 6 0x69401984010d5112ce60f88f5182106962598c7b034a2f44080856507fe49742518bf1176232dc65e88f5080a32842e78c8e8967040463d81a507fe12cc33b801309f219fc33d86410b72453227cc1a507fe31ec5e884b30cee004c0808565093a09fc2c284a30c12173c13e94ad10f2065427c8cb708a2330227cc50716ae2d644b18597076112ce63d810109462f442828503096613e45f68ca5182211440e0947d27b513e62ca8bdf11ea307a259c101094633345fe88f51951115e3718b2287b3141428389d50bca02ec48341a5834a31ea1e5c9d3169202ec4824337835e48420d2c3cb0202142428285070a06159419b81a508ae12cc1ec8b43167a2d044589493035e444c81f81df07de56121ecd2c10202102c1ec44b3866e4b0428485050a0e08c40ef81af0966102c23390eb24522dc2259c1010a0a141c59f849d189a43aa22bc3372582040428285070b9e115c11881df20fa06bc233945d167d115e2e7833725821414283850308ae2d0c9508b4088af173c960810107b351740f2837117a21b7c283850316aa2dcc228846908d62dec4849157164106961e58337037a2f445fb8c1f005e06941ec8ca5089233321ecc1010aca415c5da85cf192612741ed41a58202159482b8bb507b232942e78c93034a1f3c3bb928d1996104c52743d9884e40cc9324337820215945e8905707b2102c209849d08ae2e6c5d48bad17d20cda22bcbf1191e0f6e0d287cb28e232b21ecc1010aca0f4c24e801307b22fc40e08cb687b304042b285090a0a141c28189bb138226f44df87ef07de173ca1c43cb8202128c63d433787b206945dc411f8c32047c5d7420d880223c4871410182022f4466383db198232dc1e58ca1041a51fc5d8420d841a173c647833717e2331c2848be30f9e1ddca3a8c1887b708348078cbc866f04441068a2d201e010c663833717620f6c6688c2328e61fc43bb84b32122318c63781db2b9e1096065818503162e2a1edc20d145a0cdc5d88cc70c1e141428383db156a323a1edc20d198e173c6508cb7079633020d2c5090a0e069219bccad093e08361ed820d005a331c19b8cb687b704045e48cc7190a31fc35983db0a0a140c21284fd037a033a212ccc7190a31fc1e58c7502022f2410683db10121ddc25794d903b6115a106c3db0202331c1068bc9190a31fc5d283cb12fe31d21e5c445100108361e583db0a7610946668bb509f22fdc60f8039041a329405194d9039e07540a28b7889f333341ed8037041a25fc65244259832331c01c8337866e33021e5c101079600e45e143db87b60444080898087b704041ed842488af51ec60543378ab60cda1edc02d07b510960888bc887b704441e5ccc70ab604045ec8bd5066f112c22b84f8849f00b401b8b9a841b10943e993188217042c5b44101998e33042aa820d0066113c1e5905b0f8220145cb8cb1041a331c66080330aaa113c82d87c1100a2e5c3e287770f76406460f904102020bac6368c53203e4a0c1a58dcf1871083619b87db1982331c24f83db17be2fdc3598b9710122014403877710662124080824f041a38945f0928317c90f6e6638cc10fb21f6c19b849f07b632dc6608cc70a0e1acc2288b97101220143bb88331062093c6018c31188a220460743db982232945f68b97102220c219bc7d91982331c19b8c9d28e61fb44018b9719490cde3ed8cc1198e141c28185cf066e0f6c4358b5508a232da435c4c1097e081c8e143db8b9e0f6c3f7d1ff0dca146a1edc88107b6330466385090a0a07bc0fb81f90a0e1fbc5a48b77167611442e58b751962307c15e92d7142224140bc896e8fdf141c236846f10d61fbc47d890d0b96242a3f7c50713b22d6c35987ee93b302ec4ee85cb13b121ae11892c50dc6412219bc5050a0e29dc2e784c7066d1fbe6588c2d183d131e26093e9097d0cde26385050a062d7457b845129422e0487f897119260cdc3e787cb0eee1fbc9ed947318290cde19b81ef03ee1b5c28383e110d6481c92591d6988b12445ad47db9982331c6058c490fb530b6a3994890fe11f6e3ed8c77256a31fa3edcc7f0d6613e44048805100e1ddc41988490202093c1068c67185a4a0c62247d9998e3304224850908521f6440284f90fb631fa607c5050a0e140ca458b548fb7112428484290fb2201427c87ef28e632c460f850908521f6c3bb8831093e2fda1f0c5090a0e0f8247ac0950a12141422391e111e92e5e22884f887b733045cb83ff198e14242838c0f18b231842098415192e2ee402683db0f961fbc209947319661d2c2288cca98c331641ff85090a0e31cc6418419174a01341ed87cf0eee15548c28c0a98b3102c2078c829893114463f4c0f972e0ffc63d840b082a323c5d883d90f9e1ddc9468c188d5323c4354474b8a0e140c5db84670e9612445aa4bb78a121414283948516912e5e1ff8cc70066530c3e08cc1100a113c27c8cb695db0ffc1ec85c9196610645d64981822a2e5a47ac5050a06111ca3748f198c20f62408c77710111e2e20083d88e9714142818a808e7f10a480885d08d53155c5db45c98a12141c026840307b5109622084248b2b14244c0842880cb01942e48fb0885f1d2c7d643b18dbe10bc1d88b1a82f301b42bb915b02f110be2818b190a0e2c542828b170e42146a1d8c5091626140c58c8507162a)) (q (ReplayFast.packedGroup 6 0x1b0c323801120ae0f4c20584132a5e19a402b8283069244c493142b38c421594124848e803f15943108249003e123c00f862105ae0d4c2b291b30d8a1b0c12483c11b76127418e8f5920461adca6f82be803f188416b801f06a615948d986c501ea092475783c11882128c24e831f1eb2408c35b843720ae085423681950471007e2b2801f06260c7418d82b2803f092431085650d861b1400f800f057e3abc62083d3082a57e200fd027003d06ee07a80ce82cb1b14361824900ae0c742dc8ef481eb18840dd838905b22fd40dd838901ea188416c801d203e46cc82781bb071245fc310863704023c5416c801d01ea2ab485482d507820c7415b82bf0d8a1b0c26b8011003209244c6901f08d23eec0b28561050505961e984a681eb06ec310838905b20b5400c801d0d8a1b0c0b2831709ae214c07a82b50c96322a15ac6210492564a07ac2b501ea38820b2c62103760e2416c8bf502c90fb6156829682cb06ec1c4917f0c4218dc10082d904920b540b2801d203e321c32582b30dea3d6414b82bb24ee129a159c62104920f041938eaf056506ee32581ba81eb17a407a41bb83761c641f6917522fe07921f6c1bb0e3245d422541bb8c8e18848c6844d03ca1e048bf84a1094605348c88aeb207a122c79c81e5029a46442458f6f1bf618948c6824904e209ec13e8489002e464415f82910a9243b41f683f30375122e4bc949c8913092400d858321ee1522226d18d190e1884124844b232245d496f801100820afc81282ab0522152416b92eb04fa31acb1384828897188431c444381b6262a217c001057d109e0f68c3e88033abc15f43f9854221ec6e843e1a16e4094a6780d8800b00149a343db800a1aba1ecc0050ebd0f2e002908a83f700140fd43c3800a20721e0c6c50d861bfa1d8c30b148d0d3674d85e705f63dd213cc71709790646960822d0322077c10480d880ab01548e9424f912a4444442420d800224b20fcca3b1eea4ee459c8b311666139ca9d411f894e0af408f86ef0e3a0cac81a84d5019e43ac51d8f752772253203ac67d0e3a0af429d81f9041a40bc127820f299e01d435a82792531093e81782bd049d09e637782711841093e25386ef019e2fd4812812f00ea3cdc232420d83f2191c30e86ef0e3a19f433582bd0a7611a423980cf17ea09ec2de841b1f0a1274b14820b17763d745ca420ba52628ecabb959904b107e637782bd0082128ca3b81f908ca082c13d841a8417462415e812e83f30af4107872c80cb019421741ef857a02845ee905d246657e20dfc561170e15220bcc1d307f1040652e88e700da24ca002c005196e33040638c18800b040463d8565000a05e46478c7b034b102c817411f882201649ee406180c2006402081cf03aa306a002c11f000a040465684a117e1047e08f81a5041a32f208fc11f18f50696660827f0b0a047c63d81a5000a155c0f7844b037e0f0c3dd90150e962bb20f7c1a5000a07bc12783c90f7640542e48bb483df04042508cb0837f05e405886df0a1207bc0fc86d70a062ccc596846d08de2cd447b91490c05069608f8c7b08062ec208fc101000a1274656400582f2040424280050aca128c8178bf120ae0ffc1ed8bb0800b31ec00287bb202a0692002c5050a0e06fca36811f09161224002852707920ffc201817917e22ec4627810d0082243c0a0820b293906fe3f587c9034b17241f0878b176230a413c8cbc82f305e45f88bd1034a3304227834d076211b423781be876305e40d283c1176e129a0dfcbd1034a0f64660844f069a0f2c23e845b08022f440d28cc1089e0d341d881790a0e17945ab8337037e271a200c3b10a0a07e436b922d2392115c598896515e223f419994c687b30f2c1a685090a0e119c27c8bb709fa2d221e5cbd107960f64213901b0f7605e40d2920b09662f7a1ecc3cb02f206945e885050a0632945f681c109f620143e0920b18210d3628184f914c907deb0c8a64837f2f4436f81c1037e324c2008c9082f307dc0bc834d0202141c28184a10796136c26e86ed040e478c5aa41f782f20d34282850307962d720bcc1010a12141428381f702f20f642508b7121461b9429043d983ee0d3408084a1220a14820bcc1f700020d3409a810108ce0f6425083cb02f10f660fb8025046a00045e8810109420f6492d90a283ef0d3409a81010a0a12841e5844308da119c23783b102f225942f28b5f207a07dc1998af082f3141c26d84570dc62cbc0bc88fa88870d341e585090a0e110c22b8b4888870d341e585090a0a2d2a1e5c1a517a2110c2268ca4869b13e409a81010c5a14140f786d70a0612841a683cb207a13f428d845b294243fc25f84c10dda081c26f8af71702171c4b8451b89f20404250834d026a0f2c27e85090a062d320fbc1f7298913f62848505098e116c5a584578a361b9422b43cb8dbe142428383cb16922d5c2f28b1508ce11bc90f8b2f11f605e4371871f258a2d64a4a93f329e905e628381ef03ee07e4290817912c50f2e283850316a90d3627c85070a060d345aa872107950d3627c85090a0a0d3423687210a362d2a1a6c2bd0a76040425084f9034a0f0428485050a062d345ae845d08b603b4234842d21fe4a8443c952f22ca2ccc2b0834d1aa10f2e15e8bd10a12141c23690eb079513e60d28bd1089e1134666440197a2) (ReplayFast.packedGroup 6 0x54841b881110ae211ec2f6845d2ace219433b8013226507be15c837102220af437d93b708ba08420cfca89222a2922093c83913f9033615c82bd0df6045c909847a80eb089c0cf4061857a01d4066860900c21c7429d860704e2534c09386470cfa0e343249028824f01d415e8bf5019a0d1cb3990630c121c743428f130cae430caa98f85095d033603a90630c120af462d868b214a195c32c864717ea07bcaa940758576182415e807517ba16a414182bd0c1201d48318c5b0cb207bc345853b12fe049a03ac27b019a11cc1a390630c12018438e866b057a14ec20d8043128207e496f8bdd019e2fd4a3b908f14fe05bc39680751e261b3c270820a80eb2efc2b2807483f30af429d938e819b0334697847a819b0cac3048061057a11a42f4846d2a4a417406680431aa2561a097d00b0a39049e1de9132823f282c065c9a91249016e02d82b12cc5027e387805e813b0af4067860b013a0af45ee84691546028c83e84890a7a0ff425b904e813b027c2058607013a11cc2088061023e14cc2be81272932032a093d025024e025e1e08096823f102c15e8bdd013a11cc234841100c20ff4a4d80ca813f11a420584112bf2436c04e819508e6018430582bb155e12dc24480ca813b11a420882bd00820274afc80cd057a033c86d81d5171612e415d8aae813b11cc2058061013a07540e781ed013e028c5c5818501970194a8d409f857a23ba04ec2bd07e5018615e811f00820184234812f1d061ad40658c3f013a027c592944e825f01842398469057a1c7408f812f0a7607540e78427091234cca27938f00821c740ea81f9094258a4107832b0c8e18b40ed82bd25be0c3c9498a3b1eea12ca0fcc2bd0e590186304871d057a047c0308489028204bc020868518b6191c1f981d503b6445c51a847b08c64b7c1879293094258a40fc40618a761964030412f8a76102c807902f094614cc3428061889a0184741411f8c120fa408f902f246214cca419518823f0fa430386090e3a0af429d84bd09160fbc342941f023e19241c680cf17ea40a481a8acf025d0fbe33e84ae823f1824abc83e9097a122c38e8607057a2f74067844d0dfe0fbc894811e87df182438e83e9057a2f7422686850c921224067812f21d62fd4abc84bd0916123c303853b03f24a641f79028897b0fa43048c650cb609c462d43e98c121c7423483e921b609c482244b3acce298c51f8a65191a29aa1f4c3e90e3a181c2058bd708e611a420882bd0a7657e454f867d0c8e1924814838d2bf20cac15e8bf505b212ca1f4c71d0c0e102c2398609057a14ec299853d0cb20fa42cc8aa32b16129c25e8bf5071a40d494c44bda75a0cac259d5992ccd123e02c89848917316c70495f8891316e4551444d8dda196c218444b80a61192212c149032110067b48f6508a2369a1fcceb908a2361a1f9c041084a51920a0c14114490c7e01593fa85af0af429d838d15fa4b52084cfbd00764f74981810916c50b5617a8b02856708d49694249abc22fba0b2c63f21521b42094c13b06fe3892089c111003e191c089840101c21a7c36680010c22546a089c01f01a7128c088830c803f188412486c30d8a46cc089864705aa034c00f8001069209f418a8ba302520f3c251944107160b3c8028117188d04a620d85790565007e069864b0d8a1884124801f1d1a4f5c1f98c4081a70b54323811302523a349eb835301a606ec16b816507810b5e069864b0c4209241f9416587fe1bd418e95f9057e47d487293372bc5034e16a81291d1a4f5c16783890c8e192c089862123661b1412480d320461814250816505ae1994a85831f056610cc5d18047200a254401142d782524f5c36281130c96191c1c48e8d0c4246cc16b80d30c0a0b5415c82bd04920f0479c85b9207e505437e42d782da430498a8275056504a624e86212366408c00f84a30c8e1b1416b82d9071604a45ff944085af0e24069d3b300024cdc0698f6485ab044c08a801f1d1a4f5c16783530c9606ec07a86c50d86188416a83f907820c7404291f885ab0454124827b057e09cc042808b0a221da4757931518f210cc94c42c59c6a38e42288d768567045420d8117020e11ac0f68c270429044e361954b0c420acc16b801925ba46cc36286c31d1a007c15e800117e60d2408982b92b350ace32582b307820c7418f83170c4246cc16282d5003d0b16159862107820c7418f831723660b1416ac2bd17e6044e0898282858b0acc1e086c50d860c7418f831703760b141418e4105aa4f44308913c85ab55a4af142b38c960acc310824905a90ace08a8001057a2fcc2ec86212366112c141831b02ca2e8c99b82b288971b149d98621236618b419583151746112c1c4917f2881112e1b895630a8a4e5439d42c5858a2e42200c117020e2c121f9d00708010b566e88400856b111c2288d5a85673a147b28f691b4e06047ad40579236244c19d8910803f007c07a838a803f15940dd862123661b14361837101ea18b41a9801f002204c4167902300ae191c159832b0692421c1e9817104923abc0988019003a0ffc23485ab08161054827952f29ce320410b801501a61a8c15a80bb2c3223747d488e4856b36346c48d950da6339a159c01f059e015c2b286c50d860064304905705060aecacd405785660f04310801f059e04941a985650d8a))) (q (q (ReplayFast.packedGroup 6 0x941a4413986e200ec205846701d6115c81e84a1027207841d281ad00ca3f7209cc0eb027904de23a84731bde00ec208907708ea14ec20583eb01d604e487586e3032606ac5c6813683270dc40f181e10082270c0508c57147504e61b880eb027212843c090490dca1b8c261820706d60dd209cc03b082241dc205813788ae119c1c1805a816702cc5b68b510592240a01dc4c72456058c23a91c9268654bc23980eb08ae119c24e84a10976412490986e321d20e0c09c937300ce123400a92c1204a00ec96f955281ab08d4407405b81d6119c09b88af0462445c87585ef08ea1b9437189f502e6127430f90e908360f5425c81f300b652bc4c3827104be2f3c06a94cf0c6e0dc40588a3f00be24041d4805f0f6a23fc47c87e52559016e82693150c6e016c0c941f3a95e0d2420d83ff050649e4158895d195e3f74aa995f082e740b4263413788e603ac4c3899b002a18b422b8467026e11d4909865b03fe131426183d507d622842429535065608444e6817303e61ed45548b1f162e274455c41f38bbe00543b087e508b24abc0f988cb23b623b209bc0eb133600543168457295e084409b83951c4908464ab896d10ea259209bc987096204ec1a78ab901662b6a075cc8708ea033c8b881ff21820a5409b84730c8e0d442148467210e11d41498211190e005424680670836129c24a853b1dea08040b4827512a2008c0759258891b52bc568813b12ae25ac46094f112c110a614a8351094e45c40ff90c1026e11d429d864b18e21b3400f8ef503fa1c6c64384b70dfe16eca7d4211852a0d448b881ff218204dc23a853b0c9631c4366801f0c8e421c22b846704220e0e49f834926b241fc21f4351a2e207fc8608295026e102c26e4295a2e207fc86084750a7611cc8438c8708ae119c93986e9086e0a541a8864b09423bd463884c70986104445086f50b86191c1a4899286a345c40ff90c108ea14ec38d846728d6430c1e684c51142159a14acc87210e1ba48b881ff218211d429d871b08ce472481e9635114212842b3946a852745c40ff90c108ea14ec84381370c8e192c63886cd003e04e4108d04d0cce4ffa09cc93f0692387209bc4750a761c6c10884ae81670cfc54d87af108e1ed43e887610e1e086425883830166068c27784d1111e0724892913b0d821214316862f026a04dc09c841d016212ac24687f10fda1d1c3eb8429052603dc5fd429388a61eb43d087b50a7611f420583cd079e130443c937928520544142829505262f041a88a9681670e0c19f8a9b0f6620f43da87e50e9e1c3c10c845709622d7c28d8b3108ce2d2c2ef847513b6180c47e85870eca412c88592af016649243ea842a8a37115c5af833f0ce22a6a1a7c1bd163a2dbc4e7912d0f6a1ebc3b087d1108e2d841a784ef039213444478693026e183c80e863a891314f429a8ba6882708b40a4880e84f3058c8bb4165a58242d2093c60902ca049c38f84130ac609f41e980130b362b542a1848904ea09e2244c4130ac60f4c00980cd2b3909e62098165024e1c7c2cd82791f1a0594093871f0826158c1e9827d10b248640098ad50a86004490984a903fa444c24d4279882605942cd81270e3e22749d9851b1f19049e2098483057205942cd84130906033423d827d0ac60f4c009800d201e161428e83fb281612241e9801304f20f4c00683fb28161d0400088590a4e216425483d3001a0fec48b83950cbe04f40cf812711d217844f7451d82ca104c241827d0ac621648078adf09061474293d49703c914762418395027a09d400a9567262a0d844c880010a16205c867902b1499146eaeb9258895b1c3c3848b8e82cb146c13e84130ac62e9c2ba9367295a0f4c0078859201e147436384130ac609f4807851b02ca216415c8107095a21644dc82f9027a27bc1018a17141244e400a451d890650c4000843b2b5614741ca82f91b71147636783712ace4cdc200451b8826158c2ea8859201e19345f9830c82cb49642b1900f082621641e9800f090611f428d8ba70aea15cc9b394ad02ca1b4421d90350e360e54186451b974e14f419b9211087608242d7451186020b547b54509922a4f6a283c4db258a1e9a282ca391fe10d5e37f835717290ca6282832909de13b459c450596621e545a24503815a22a461844fd809e0a0a27dc2f712f913e65bf85790835137624e84c689af023484c44d5840212fe15f827529bd12f62908348896713c44f4448f8412580a07fc0db01fe43d48c140098012369c20a8007205d002670e848f093a3dac742830110621dd400481c11ec9002605884010011123e254856520ad0f762ac83dc8147028c245c0430e4d122633f803288bb2c1c1ca444d872a22ec5cc80cf1b6100ce33d85b9037d00b6019802d00723362213ca7312520cfc52043f3844e088449143ef865a24820afd3370c8e1c5c1958c870d0e430c2c283ef057a0fcc43d887326d6251c2f0815e87e74cdc323832b04f10fbe29d827887af0554110806d07ad0fa653284f514d50d6ea8f90a4861f4fcc88a4211879a51aa105c6470b42511a0fcc1fd28a507be1e0835b177d03360f7846f019907be06681ef034e044415e85d90b0a17b422e827d041621940fc420b8ae21b9c37a8af3276d07e600082bd106e299488d8a6683df09f40f74127a236049c52341ef83de) (ReplayFast.packedGroup 6 0x9c4020811103b6069c0e781d50422028482488af0dce0afc0078149069230dc26c40a1842204440a480b10656028415d84931e8e1cecb2c80db01fa1d3440987b317de302452340a18222076c0e781d50141084608881db039e075488b806101430afc05095d708fd028602094770142084415695cd03da468a26cd0a10429132e0f58348898f339cb028d68864f3dec76a82431a6d01fe000853b00fd0b0e04e82c28113022419343a187422cac196833b15fd13165668db089830d1ca0444bb813a5462214c4fb1e050f7622483dc80071964001400f801e10a225bc231239d0fb605283ec863f007c94a403980720c7a258c21915f512b600e8adc892f151c24b44ababf6120a109d28b0425125619c898e88b3091c619444194fe0c741ab43db96123e8a1dec0c711c90d3e06388d0853b0abc14e869b0dfd0a9e383939883eb01b49cb81f515ad099e31687050b0a0f6c327868484b3196c8774035806a546a120c7550525070e0e1803514d228fc532913d2839070e39085210c1211b415d85f9006a249c5348a5f052628fc4fb83f301ba0cfc60485e30f6a1eb43a7907b054e09541418067209500d60938167082a00d434586410086018408892df0a761a2c2b28c9f154a0afc2c58267077a152201ac12702ce00d464c84150d16128c22c4035806a0af4093868b29fa128c293801513360e541208203038500d60938167082a1a2c25190a50a7600d41a78458806b049c0b3868b0946102c20a849d29fa0f3c1ff80350a76429433584590cba3ce4a1e849504b2110224ac195092a410c003883505ea0ce42658e4a892b261c41b896912ce25b44608957070221b41d64459832a112a220ceb51f822f347f24167824e1a2c251923108821a2c22c816703c9116600a928b05b5112eb05800688831a2c2b2925d09460654918911719320054b05928b132110fe31592d4885702849d54429803a02848fc441785ea0bbc712440d81b6089c3898b1110721eb42c2907b1bce0a0a044d0c70cc245f2043c08715d22b0c1988b26810f022404343df875a446425643d992360ce44da43cb8cba168c5a943bf867229321dac4d925310ea60c2818b042900b601687931a0e009c6c140558306015201ad3d3006a28c21d2d4d50bda17c489943838c4e0e521a8c13d072a01ea1a7d38f2b910ac637f90a5113a1a2214ac65d20d9091698a8245077d0a4e53382bd11b1094e963933e84431c3c3858a4883e71c2442f86be836b3adc17d8e4c821b1754874407b84f609fc03d868b093a15942518415205e06d203dc41500f609fc0f984a31a7e127c01f822124c101ee086827f034e00fc0f9849f00b2005ca14807b094634fc1108a7d1262239452d83d714e5088636781a7029201f40ac8a192ab20bcc00a8a8509de2a4a0f9c27f007e10541e9856503e506d67128f951d1e001c7c782db280a0a52086c415007e069c149841724ba14d429b8565021a08840a19145170606343458d3f143239c40da81b926ba10ec0ee4221a4ba1594110410d84a604345f54253a4ba159420b827b1f223e546d88e8f1f2e34fc00386b308a2094a14ac2f526690a4e2fa85e9022a0afa120ce25221a0bd46cf415980fa0562110c27f04f607ca108c1a70bae02840e781d5293a008ca6e82ad024507ce69f868b1275078e03e8c0483bb016422541738e6a21820accc5f1ffd0466b2a8f44818f02ec00a40b3803a21a416c4099a2fa21a4a4e407193da53344d840078166001c03890571a6101c604c800700e240bc059cf4b1d0a3da40638f6480e301c47b381271e963da420683ff2be502660388f67024e4d643c1407180e2001c059902f1e96026473e8ed31d0a3da494695f3104611047aa87a91eb502ce04c80710802293a04cce7d1da63a1401580711ed2001c202840702323d547a58f5b28d240bc22986131b4d01c60388f5b07fe3da42a68e7d1da631748f88e851dda08f401585b5251a1db43ba876f202a1cf439580b31eaa0ecc026856b262e213441d884117c6492c1ef80990a6208842fe85fb01ba19440aa8615079502ce1ff8f690b9e3d2c20695f280e33da42d983b50b0a01c4033854d1d0a08f401581731eaa106c2b581591b4e4a3422480950eda02cc2984159809a3a14015823d1ed216cc1da80b11f0a3bb4946809b262e20ec3b682212032405439280991096492c0ac83d882e70ffc7b4840b1e961104af94137813a106a08cc405080e3d542e78f4a8167183402683b3202a406c3928241249610ac08c8f6309624652038c1111b4e0ffc7b480711e961e9474240719ece0454698802707fe03dc2058f55009a01c41e8876f251a3a12032c1d103ae085202dd07d0462528c83f81dc8077484c01d840b082201940f180b30942203c2f3805a816740f482486e521460d2423380eb08e611d409b903d20921c0437290a3098624fc0a881e300ca00ec205862d08ae12c421f8173116e0054108834f01662c5c34a8b1e82e700ec20581e308ce11cc23a8137207a05cc82486e52146130c49f843f040e0fac45084110a760ffc30b81f31326229a0f9d5cf2be1078e075845708ce09dc21a40658076115c233813500ca560c35b8215097205ca032c1e30076102c03241e38076104409a880f00b504e601c8cee806f00dc01a92fc826f03ac09e8139026e)) (q (ReplayFast.packedGroup 6 0x3dc26a92128647069c13e859b0cf619fc57941bf821a09f40d3859b04ea16b433d867f0066158420c8323037e03342a84419821a09d42d6867f00660dac9d9855086d7043c13e8561286a4b84103917913910a1e019892c821b09f400340698cf609f490e40338c12158401984190aea2e9c33f80010a42120a019c27d00d200cc30484190002421c241403384fe09f484c81490832182413a810d059600cc3778781094609f41ca836b06ea4c6c5058a3d145e0a1c50f403384fa09fc304810d0b3619fc87280010a7600cc232847c8833106425180010a761584267859d04fa09fc872860909a2421c3218ef50c4a12fc85d964a89a309f426b80010832052426786c50d862dfc26885ad0ac20c7ca7d44d18a7649641c582af052206fa267c41902920e5413e8561083216b494a8275218e135c3048149099e193482f84d113c61c8c48c877b178a17644f1827d0b0a180c00388432c2e0e843db89b729561432268c5ad0ac209f426b9295099a193482f827708ce001c21a8f752279133e2d6827d099e37b42d684cf04ea09fc1ff81711a7a3b647cd87c71d21133e13e84d70ac213363268a3b0c3a0daa20cc27d08320652099d09f000214ec78588c30265131e113822b11c100de01b8df0896b463442e4153845249bc0a990e6892b0f041c740939672249c5868ac90db22cda005c97b26163adc6b08e4d1dfa3f0c1db811d0126013400544718c0a44ac1c541db8082076c8c443eb872a08c41f5442b81821a7c09e440d829251e2201c6470fc2191c29d85a30b36521a056c6470c123c4c3bc40a5814a02b423243eb8fe6077a1cbd06b029240921a8d26721322f4a198ca5714ba24948698a54853f314455d427984f2348c69342798806101c791422f819e2f7401293dc81cf0dfc72b40e5845e082407280e7171a077a136c7b5081a1d3c8dc4259801a005c136906c84a70094493423f94460a7c5394219910a21fc19988708417062c11c41dd80960e5c12d41d58d421a9425a408f811e077424041a38ab250320cfcd551e7d058e19f8b6a81ab404c88340c9908a590a02fc05f01aa24bc11f8a4880bf035449780c914f6058c0d1805f11c611d4a5f8a5903aa2a3a02fc1a3033e06f453380d5125e032453d88990856086452c8467149229c406e805f0e1e082c547421980da06c43ad874d2c45068e0cf81bd0346238c21580cf14ce2a4427b8dd68347068c23a8a8f01aa24bc0648a7b14b207560bf8a4883472a4450b82ed033e03544978a6711c607345244163833e06f45338a8909e6058a0cfca4901aa067c11f892e833f067c547801503aa068c54841d5802a321c23841a38346445c54441a3a2be299a0cfc015019229ec06a892f02aa067c5448c8715221c0c524822302ee0cfc60488bf0c5a1ec409a87f526de12a20cfca4901aa067c548815f14ce24bc0648a7b288649143d884e50fea2a0c0ea881e833f03544978a67092a4e6a0b1ca49098e433a06ac00111c603548438a9102c62a3c38180250d96292458887b5002a299c0c3c4f71929058e84d80d582c62a2400088e31492443c3da881501aa2fbc1a38a8e81ab2a240b18a49221e1ed440a800111c603545f78a8e81ab285c54481631492443c3da874f0f621e6c06a800111c6032453d8345032a289c033832d248a38749d28a3701f6061c410416395122924abe837101aa0f8426340d58292285c5248373033d032610c892f019203540a48015093e428c612903d0dca2a3c51385211512133c0b140d5843224bc2668a49002a086449780d5210e2a24267800111c6086c38a9245065606540338a672242588a06ac0c9043224bc1298a8906a20352064c219125e000447180c91512009400a821b210e115c5488a83034613bc52486cb0e1207cc297862d026a12ba064c219125e133400a825301922a0c12c84af026a1b3c1b892a520f21ebc8878a4884b313441298647151e285c524833b2489058e50b833104b1032610c892f0002238c0b1889904f2532499f8491254208240db84a5094e03247ff918d07d601642158bf3273e2962268c219125e133400a84cf89e6299a266c163029208b4a15841284a708644978a91099a13d4273801504a62a0a266c4cd14921b2c86744cd899a0cac12c44cd843224bc11689aa84330864524823f08e34444544445584fa590211fc339142d086610c8a490446445c22b8a8f15060cfc60487b50fa21f9411f8a590616238c2378a6714e2453c15c89fe847f321c548845715061a4c87586e508ce11d453888e314ce107c06e84eb099e1154242823e8433005410c8a9114921b2c2388a2706664ca454484d9225a1ebc42387b50fa21d84277888f09a20724316848526b511c610c8a91002a292489687b50fa205b42388a8f15c21332238c21915220054524912d0f6a2054238833f1512115c81e96391505136622b8a82899b40f42668a828433086450b449590321edca218a4884b34914524421984322a2400a8a4906720dcc92284e9150609649788a8e8433005410c847701d629244718a5906720dcc1d3806d0f6a12543a791be898f29241b98a168857031c533434f869e2832159d09921ca0aca152c85b236a0a92108c043085653cc1b741db8002062c0c289ae83ab121457541cf82924f0207ec025148d028637884c68083) (q (ReplayFast.packedGroup 6 0xcc211bc00b25c908861478852820f045c08381150686569c027420d86560454027862d0126000415e805f041a599cb0382211516457c5254221846e291c1108922846f1af41c090ae844313c426986dd21f1083615e805f0126172cb03417b96ca444458d4175a7d617fa010c00b004105be52389fd14de29946b387531b4902be94f80ae81d3024c15e80e882cf3afc6c4844f1d3d044e00083630692044c1388bce81a704d4083809306e201940a8817a812b00cc02740799fa63fa46ee81811d7501360009336806b013c003401388923562005c127002600d400583631581002e0058013024e045420583ff01ee01e46b08fed1f8601344ce40798026045401a809500f2359204ac00b0816004c01a80f7012a1ce47e380798cda01e204ac00b0816004c01a8363000e19b419e883b1f8d00d60058013024e11ac01a807986c6001a01ac093022a0cac34584fd057209545258a01151628cc539401b924e04ec00a4013806a045c08381110946002c205846b024e00040b386472582057c10a907d01a6007c1e7800706e2045c08382150222024c08a800101ee006c84780792ace025400995bc82cf024c0b384a302220c34000928b2a35059e08884a3061a00d408884a30016102c093811501ee007cac7809508a20fe46ec8ce5262e37220b1c09300024d4c1064035806a0e5406940e980be093cab340959e6254f201ac1110946149a009c451088a36646bc8d848017049c01a800b012a48c424e85650946191c1e9800d0022004c293809308f60e943408bbf0c8e19f4074820702c652844568c0108b6138c35389df092a169a0b1c001068605ba074c09308f603a408b835d061902561b18034801700d408a804f012a00d40939231093a159425183d3001a004c049903d065611ec15c8093022a35bc15e830d063e1bac36286430d8610c481f940b0e82017cac3873b0b1a002c9ea4095806a00041a44035812a024c0008034812b049c000809529fa037a04ac12700020254251868b01bf4cdc0034095857a049c08a811105720a0c049800100be025473d8c65093a12443458007061a4e8c1b884b3049e3f9a04ac2bd00be049c08a81110126000407b8007061a563c1b893d9049e05d2049c16702c6037c04a82d901260ae4088846f022a00049ea82ed05060954191841d03331dac89b842682cf11d404a809308de51a443141638126037c071c1110801037e04a82d9012611d4237811501be1c7c0b3836a81bf000449382bd01be038c0b18b1a81c7000406f8827124e0b6404982b908de0af4b078a9916262c7407182d3118e1e2206fc2d90002249c15e8a6900be28fc062c6711acd025600082bd0b0a0bb404a892714d2017c2cb8a3e812b11d4176848908de08dc04a80df06ce049c0104095857a0bb4093858501260ae4088846f000202541ac8865083a017c3b5842711121c4c1108a4a812b049c0cc82d901260ae4088846f022a03dc0628e8119b634d42848c4b13ee297c04a941a818b0af423a82ed08de0004413845501890daea9a8d51214a2e121acc12726b10b66176809308ea000497f80068333066401986448263326432e80332435024e23a8115022211bc098809281cb000460385b908723be44334093809e09f411b8001057a484c23b93b30dc60b64422827707ea0e5443e852701ca053425184a1003650f46a88435210a219404943238ece489a16cc04f108a0fd416c827113c10b6613e82bd027a3e4c7c08f951a761014842413185da11d408a804f0656044411b846f00020d248e4903d2a7e05b433384850c3e12740898131252a0b645ce810723c62194657950e85a70cfc58d8b151b822c4a0bdc001057a249c41b817b0eb21ec41d58b1924ea2c6a0a9c06d02a50b360a4815e85630494680835303ae0fb405482d2853f4a4c00a42878c161c8a127d0890b964454526424d8e76561c3708a4727da19c439d42479d7e11246c4422b80ee12e49964219871e28ec7e541bfa7a209fc1f8419f880a09320acc0010a7603cc57795d6821f062401e818d000214ec62f845f1809043632381430312484c25084a3068a1e040c1818d000214ec01990a5053e00040a4853b021a277c0ac84da821b191416640cd855e16fa02bc99900ae0cf41ec40bd864202f2019c033021902f649f800680d3079463e403380d200cc99b40698c12017c33f80690a7609f433d859b15e6043c2d69259097e18fc100837880d3043c06680330b5a09fc2cd81bf00d209f415c82750cf619fc2c28219034e2bcc2dc836b033e04f411584a3017a4f3457c8f3e84330dc41ca911713fa0d6452340cd8e220334087c59b0cf619fc13e8247021e2bca066c513006616b403482750cf619fc13e824f071a086497084ad019a0d5a10cc59b0b5a19ec33f827d050e086457942878d4e0ac2127c0330b5a09fc2cd81bf00d209d433d867f04fa15840d38af30b720dac0cf813d002a08ac09a84a30942206ca1c8f7514c5067e0d3819f14760d6c8fb419f833e128c79f8f7515f1086610c824e8457069c2d6827d033e03341ba951f168d06fe01981bf050e161415c805f0456248a158c0cd168d08ae3238933045655bc65d85e112390a1e0df85ad0a26120492c859b0cf619fc13e863f0bea0ac20dfc033037e24b488b928a837f0a1c191810f037e) (ReplayFast.packedGroup 6 0x14ec30480cf190e05e413881db037615940d28a9483770cacad0834d133d05e615e8075019e04bc067820d000d01d615e80752bbe033c0978195026f057c0034075844a1b0c38c82bd019e09ec64380750376182409b857903a6076423d8bab02f2116c1ce41bb857a033c643827b2bbe06ec1958609046e01346848cf504260ba4ab2423784f60b0a03ac2bb057a033ca5e924f190e09c4aef82250d8606ec316832b0c1201841b886ad0a7617e40218aa5093a1594918850720a2190c0d2953107fe11a41e086630ad2193c3328c3502e201d49858f312b7a50142c78825046e418422285cc846f3c9c7568bb31c8501d650c8ab125ea01d42cf42258c121c6415e853b2552577c0678271190e07641129507045e02741e68622845f2e2c817847b095214cc03b9524844b0af43048779019e1a646438bf52bbe1a7429d87190ace51ac311809d08f638ec8e2421984f604ba109c2791e363c5c2028d20830f124c39d8f472ae60bfc1d889a525f502b60b0812f212d013610986ad015a28f4ab482bd11ae296c1138c090f6a013410c956b002a061c5274219804a561a026c0ad14b628f4ab482bd11ae089c60487b5102a249497d8a5708da0aec527804d115e031a109c0ad147a55a415e821308da0aec10c88bb009b235c52d804d013d08666438a5c8427295c51e80ad2ad24442056c21904260cac056955c843302b410c42138c121a2c323821304330af488b844c8427191ca17857e841b0cac0af82cd216d07ee8f6838901ea1b3a0fcc0010905068e019828280b7119c02d416580ce0024097860902ca068c15e82bb179600540f181f9260a28fca0e8a6883f30af40fc88e51496280438a80db01f107e627982bd0bf21c3428c88130e9a588c46488d32839078e4709617148e27f49d78a8a834f1c3c54541a384e63862097c007025e01f415e853b0106423c046822d0292000ca2b816125a6307431e412f800e4cdc15d811108d2057c00482bd00ce418c097411580122a2c523870f057a019c08893a308d204520b7c229234a412a0b2ce0918b5044600182bd05760024033800709264e8c3b588c504920442097c4930ff242fc285812f2705000e304800320ae1594345400382ca002415e8a3508f614ec62d8e09000601f408794b28007316c7048009057a1c7451a847b02ca21dc23281f900c24af485280030d1614ec15d8741094e05bc216913282df316c70490a52b960af4644836f29fa0864226416580c2418c308844a82c70aec00485f900ce090209fca4f14be0a4c1eb8a60801311cc39082bd027e00fc87592d7237604fc82b92d7024e15943459337001104fe30482bb04e604fc033846d08e6001c15e822f0bf221945278a5f147e0a4c4fb87ff0e921f749978a612b964c54982413f857a11cc30482bb02c604fc96b8fbc827f418c15e872108e604fc236822f000e14ec1b2816521d605ac3fc8ea9018e582a0b1c2bd0e4211cc09f846d083a08bc15d8609000e14ecab48ea902c60d948758bcb02ca1dac213811711890596041823503c5058e05380ab1f7a08d401292d3002a1b24982413f955604fa08bc0ff0a1e44da08aca4711c253e453741138aca0c7a088ca4b11ca2a2c7d58a00820f02ec8ce4103844e036c13683ac81ef05241f040e9a62a05b40a4822d2841034e0a4816480af02ec02b40c59aa63ed42038fa081270494220404f8a7e09ac4a9404d81b6037454e40298a223872010c55d0345002e0d081fa8003000401491110002002c0498a6480030314010800102be013438b86268017031400581150222013c9ac40c58042191c04980012a3618b406280d3057a013401480210016024c0008973171205dc5bd811102264d62062c04d018a18b40698029012600044968a8b02ee29e40008093125a11ac02680210016044415c811302dd038e1b98a1481a701348888028818b034c049802900020af488880e302f6249c59980c516cd034e000832b012600a415e911100be295c4968a8b0cde165a014c093148e00040148922806b084ca1140299412008408a8029143a0cbc11d8a4b0c8e00d2014c2bd00be089401080290cba0ae44f985e1223616141a18cb480530c2415e805f044a000407b933714961b8451e846b0572089452092fb101a1f7483d86e11106221c4f9961b21e600a42c94021800203a4010891f12660e040b1402181a603a40108339141903a60108a3e81cb285419c892c81a7034c09e8093004200541f486a281a7044429380e5004203a40698f9481cb045c0888371215628ea04ac13d035a28ea010c0930002008417282bd00be285450d86010bc20ae44f740218126000415e805f01ca0254010862d0206041c491892d27b249b2083c339148e560411286bb0db61802081ca4d067224ca04ac2bd00be281c2e583be804300040729337012a002c0498115281211ec08f8eab08b60082072c0e3012b04440058115012a039405040958222045404a800b1f3d039608a800b012a024c088886501ca0ffc4168d5081cb03dc08a800b0222083404a864510ca19ac016810301ca012c2b6853881cb083408381110126045404a804f057209c41a18237049e069c33e86810b72045c15e800b05a611ac20d94d701c90b4e23d908508b63b7a127c09300020af41b8838d25aa4c44a12846b210a))))) (q (q (q (ReplayFast.packedGroup 6 0x5974a2f8a1a802f421c00682b321ca09b401285210dce01cc232801708324dfc9ac40738a421b8c11a800d21ca048c84c819725b20d444ca85330a7e2114270849b1179005e1f88eab010e172c1d0400d831a01f4004826d030600f411a827302b20692005c00b08ce1484371800d002e0fdc270847f0106427a00bc00d0a421b8c0a583f708fd003663285210e3e1b8c3728025046a45c40068017003201640f6839d078206e49f983f709b6127c24b838f1e5207c413e93b8801708d40e585210e02009400a84b1046a45c40b88a3f07fe1044207840b00160034024801700fe07b41ce8135033606e419593f3075e1ed43b081c7071e34ec013807307a219143b78ae31d1d002e86d85210e3e1b9c371870107fa072429e840f004a0054258823522e228fc0a1836b029606dc23f899b108a49a405380f3075a36f410a92d30f6a05440d883951a7e0b4c5858aa100150726299840b0a421c7c11a9171274106c614c93110c0a119c2e941a18b3619643464129872e04a44d0419d81b606840ce82a4827f16b41e2413b865e0b4423e4129829201dc0ca403582e206f41b9821d006a0e540949273027618b4251813f036104ee0de8035072a1c7c0b8813b0d12548432e93ce827f484c0fe905f10ae0804250864909be22a40ea84e30bf204fa0d8c1bd24e6215c7b68a6314d60df40f9413b837a00d409d837309ce0cac1d387b50ec206c40e6837d039106c619581bd06e6139c38f8035072a04a490983a70f621d643d681fd24e6215c1cc8457027e49cc42b86e9072a0cac1da8f6d049e2984535827d03623a5c7c982670f710ed6093849f008a3c4c23b413f88ae017c239846d027e59a424f8f6c839b2a1c15e81cd14c50df627784ed14d509e6a1183628437543413c4165811a0592083c21b020d08ce00f82328627144c22141ef8cfa07ba182c37106f90bce30484be8593098c26e4245940a0b22116c3390609035e03680d68457199c12241df8b360f2a0c8c3ff01b200940fc40d98292036403a819081b303640a4822d071a06b411581de81b30524a67902501b20e5a16bc0a906260ada096d09d0259032613d811080e30efc4f680c900e10b0e1188cae853b005c26a91170dd10a5e6df8e9d1f5e00c476e422f85e608bc50c4293a172057a117cf65273a3f920e9c3bd14d104e614e829682570aec93c40f389a22c92064c227052500e631284e4806f04e401c803680ef2ef406481fb190e08ac03b81a504e24f840e9804104d61244a1395d125560f941f18535076903265de8041045e12bc117822b04fa0fe413d8bbd03b2032413e822b04f608bc20d8077034a2ef402081d904d6124407983e30ee61cc4895812a845f01dc0d28271177a010c2459285001e124437390eb04d508ae03b81a527c22ef40e9804104da124407987312ba23034117845b09c208ac253422f977a01dc0d2826d092257440fc8025190e09c413e827b0082509c36883530a0612146a89085222e132c257862d1e6228644a18acb0ce62ada03bc22f00c201d413e827b177a010445782c3009a11ec6a88463181a12bc4228077094d08be3038bbd0082076424588af05ae48c411742d7a7c210fc37986ed2ba2182c03a827104fa0274ad783cd05ad10feae886070c1601d49f0843f0dfd032601d91170191061e51c8fea800300040c34211800208420fdc00103f5078e00081e288070004263420b8002082a120c0010805075612081d489eb0904785408f8002023a122c24104890f2e12083ca877b00041de43b584820ed21adc24106b501c60008070891b000424641938482064a1a7c001069d04660008118891f090424744bf800212fa275c00124b1050600081408213000408440f5800203d2080c0010201110e000844280ab000402a44e780022f2a272c2411529138e0008c8a83ef00040fb44dd84821ff226cc0010bd513561208ae689a7000455e44d18482290a267c2412a6512e60008a9e896b09049ae44b380022622256c0011c5912ae00091d285ff000417f41cb8002072a254c0010b151256120962e84cb000413244938002498a248c0012ca91226000849289070004b32448184822e3223fc2412a1111f612095d288ef0904a1e4475800249da237c001095511ae120925088ab09048f3444d84822792225c2412a991106120943a88730004b0c442d800257fa20cc00129b110061208ef487f300045ee43f58002234a1f6c0010ff10fa60008f4687c309046dd43df84824bca1ecc2412a150f4e1209144878309048b343bf800253320d9c24103650ec612090a08757090484743a5848241ca1cec24120b10e6e00088c48713090481f4379848240221bac241200d0dae1208ffe86cf09046384365848230da11cc0010471008e120802286c70004473435d800223421acc00111c10d3600088b8867b000446a433180022392197c2410a910c8e00088ce85db000446d42e58002235a16cc00111ed0b4e0008900857f000447d42bd8002237a15cc00111b90a4e00088cc84f30004479426d800211f2135c00108fd093e00088d8849300044814241800214ea11dc0b3053908966348e4e842708741ef400b8736002a106c4a3032906ee0008992834b000415f4179809a2962067c553251a461466e407580ea562434e84b520ce1b3c38c8625057a) (ReplayFast.packedGroup 6 0x11b412081a708da06f4071846d037a07dc15d913f13f9018e2368a65147e004c535957d010e0aec234846d009a01fc0318a3f0c0e57e406a8c650256199c347830e810f0aec234846d009a01fc0318a3f01b202b4afc927901a901fe0748a3e802711a4026846d0576004c51f80e9002628fc234846d010e036403f40878026018c51f8469009a11b415d95f901aa04ac056807f802a451c532406384f6058a009c469009a1824236801300c6021c13d821902ca2ef403f8ea8810f018c00986090bf2021c053819508b605245de8864810f018c00986ad08d20134304846d01b22ef403f813d072a35aa031c01308d2013430480c900c6021c68e86b90189021e22d8013057611a40648063009a11b400188651aae02c4030840705fe3ec43b5839b27461ac41894063857611a4026846d016d004e234804d08da0aec031801306e2021c21280b7891202dc4f9833d148e145449140b78e1244541d6835913fa24b43da80db0e9e15da043c06308da021a009c06308da004c043c01509ee375c03fc01503ee451c216401380c611a40268609043201fc24f814900264f545ed8451244d004e234804d08da0aec22d8e7b002657e419582fe80ff0794031c469009a11b43038061177a40bc24582190a66549425d8413266e0002004c27b001101260f68022800701fc0318003046e012203fc06301620124001847300fd018e031804900060cac23995a080c718246ec8609016e021a024c60900c62ef402480ed085a3762076c609010e018c5de8049057628e4273801500060cac07680f31bb21f9c05d87b715360e9c82383bd06e209e2079c46d083a376405d832323060bb2076c063177a1824024801500060344a7084391bb1034600a837f133d02fea11813c8093018c001832b0c1228fc00a8049017e249c1a380d106fe2832068c47b0bd2005451f821d1f260e541c5868f0c9e44549868b66817f012451f82bb0bf203440bc40498c1211b40318015147e08745de82bb0006012404385f902f2093c4fb8a5f017e01b44938347068228345348a2106fe4f7a05fcd0d01fe501c67440638006036402480870bf205e430488af08f6018c51c845b1aa2028c05f4063809217e40bc8609124e3584036824e809309ec001c5f90092000cafc80630c12021c51c80ed0f52029a076c0ed0c12028c6ec40ed8c123fac03184510c123f9202bc057073501263048feb00c6182402480bf9bb202de2288fe4813b24a489b891c810f18247f5404980c60274043400380c618240978003082a02fa001c12f177a018c3048049001204bc00a811100fa020c23d8003177a018c304810f01da550482b8dd90a96074c0fb80c7016e10b456094e10e863932076c12f177a018c3048f9e817f3e7c085818680c7058c0e195f9017e0aec51f89f700c6093c1ff82550c1217e4a348a5f1a3a342489b85e30b6647a48a9406388da28fc15d80bf00c603a649380d193ee2994afa824e80c7114c51f82bb017e0ffcafc81c30c1217e406a812b0f52018c2c083fb01a203a47af95d91e9e3dc439f8daa81ab17a4304846d038617e468e8d2d1a1203540a4803719ea454417a84650a561d0468c40d5802a2ef467093db0ee2299483091470a490346afc812b068a44f205fc0bf0386182406a80d11b1648d46e140d58c123ee491a8ec281a328fc15d804d08e602fc23481c30c1217e40688ea1294e27dc52f824f080616cc08b40d1805a182432285f90f4a0f1c68687bf090e418473687410ba23ac205fcbbd009a11cc030951b2b4202b498240a7883635440bc4087977a04bc30485f9010e05e40c380a31aa1021e3048bbd025e106c051818680ff18241958dd91fd6028c51c95a080df01bc13640738482074a037c00908f500be0e0802f24a5005e251830c801b05840c7800b846a005c005800d03b6219442c849f0a6e072c229834112a601bc3b38abf1fcd01be6ed8dd51b36373406a8dd68027004c6738ce3088a33aa009c2b500263f9a024ca391bb214142238fd8801b005c03980250832421c024800b001a08d40b8861110b2127c25180450536173c0a185350a6e03cc26880ab087613d40dc95a501a228ec7478f9300de34ec0cf8f8080e71b8c2904049a10e012401283948093005c0ed800b001a08d4012817100fe216424f84a3008a421c0a1854b0a6a14840e5807308aa1b8c69d8e8f0752021c1ef80490775021e26d83291b663e6c2248f8880ff005c00581db004a3db48438b9880e7467c23c8b988017005c006823500e6050c0a5852108ae072c373800b07a603b413884f480e7421c039807f25ae009400b832b026a283400a8a3f0962261c4cd83af0f6a1d84053808716be1d8c5b640a796c253945b740878b1a261c2588a3f075e1ecc41e87b1109e4fbc88086dd0bb61774aca8855116a22cc31a86310e5d01ce00b807f030a04d45648025002a08d48438521039601cc371808703720d040f84087842a117c270407f868e005e96b9087004a005c00a800d0566426496c909b0a421b8c51f899b04261ec43cd884f00fe021c00a84b1147e2d6457a8b6f246e0cb458591bd058257a2043cae5000d01fe56c8ac915a628645538335017d01ce59c82d9166e4a8c5984017a13600341599099004a005c0938859093e128c84385210a6e1b8c26f8395045e)) (q (ReplayFast.packedGroup 6 0x5443a79127020e0052009c33d045228fc4f98a4104aa09c4026913721e6292c3c7870d102a1d3c28c84471e91001600685f9001205e400082bb000a00d4888832b2bf20954b278013064628cc176401380261d343c68f49018e297c87989f6809b13041a281a1041a591a01ac0050bf200240bc84730806000415d8a6f06b227f4532804d006a1ed43a787e5020e46748a7801501622524540404d8bf200240bc847314ca0aec4fe8359000229bc006832b2bf20954879878f0e9e041c00a81cf015a585a002c5f9001205e4239840300020aec0028a6f06b227f453280030f66039401ac403075e30241d3870915160dc4a118a8c800717e4001874d0fc646748259183229602c42238841048d00160028015001a000415d80130f1a1f8c01a832305da43cc12a95f90656093c8c1841d229e0af40a3915f06c500d6009874d00020aec7a487150bf200240bc84730806003400082bb006a02e4888832b2bf209540268449088e1464406907b00c21dac879842680c317e400480030cd6148c4158777187a3ae2026c00d065657e412a80010576066404e83332332418c3d54035800a00342fc800900020aec0018a5f13ee249c2f189c50a4620a43a2803502de454c19582552bf100d6013919924ca460a002c5f9001205e423980010576182401a804d00c20014009874d1e9202ec1e2951a800b06f4537889313fa225c53281f7125a178c083806b0e9241ec3ee90f3199e460c8a5922f0b6e026c0ce800480c306f403089fd151a07dc999854080c306f438a914714d6280c063836109060e42026c1bd0bf200240bc84730806000415d93830e9a1ecc8968013057600049c1874920f617e40048179177a003423980030c1229bc4fe8a6503ee03fc8798d8d19d61084417917a8027204c437400d8bf200240bc847300021824033808d043200540068013006b0d64127834d29c2451c4e2837106c6508c19840138c1200042fc800902f211cc033808d04320054006848904f60aec9c1874d10261ecc896801329fa418c53a8a8d217e05ba009c4892a36045438a9344801b290419e8a47147e03748f580f9149a1c341e28a4a8013000415d80030c120ffc006806704f6002410c82730192020c03e816500e200540098a4113e60cf452381172706013420e874d148a204c0d991d922062932009c3ff00264e0c3a4874d0fba204c3d9912d006a0904a7f8345145500d601a8a6f13fa078c997931514f100d638a821e80270c8c17683590e2a4e2c15c931529fe0cc41fa941c801b000415d86090026003419182ed006a57e412a90f30f1e20543f2932f0572001c437835925b254d41cd4035801a004c1ff803501b20d1c00a835d0662039c96b8358806b0cac000800d05da0aec1918013069a0fa4111824f006a0cc4604817f0f6a0ae43f2914f08ae0af201ac35d006a445c00a400d80260ffc00082bb001a27e406e8061065627dc031891d061601b450093970482280a031c32b00020aec4fc80dd01b20d1c063809f140101860038001057600344fc80dd002618240308063123a0f5c2bb89fb0e9a54d4409886f13f9018e03082bb001a004c1a289f1065a27ba030c2bb001a004c500833b13dd0036009822707fe000415d848300c2018c9c1874d0f6601cc19595f904aa454c36a83ad00ea08fc213800d1f5629ba03ac001048229d41c08a0e80e74e5c97b8a75048229ca031c0610002120c00983ff00da24a4039832b01b20d1c0318a7280e70004030807314ea01b44948003080a004c11383ff2bf20954a348075144601fc53692d929fe29bc11f911080ff29d43848483228619540ad87f70ff61e343cf87b705460c441d6912d050a0b041b8829f06ed01d6056800d002a451c537407380c2000403689290906004c1ff8241016e29cc031833b141d003611a800c80c7000404f80c714bd0186009822700060184202806d22961f9c3ee87910f6e1d4440690f322d621bc12a95f90656224460483a70e12018c03a8c8700e501d6384956d068e24ca030c5e30002120c009822705764e0c07f91530e921d3412a907b0f6657e4667832b050a414c9cb889125ee0e9c1b8806300ea29acab6841f00c20c1454340758482347c534841f1509018e1b8801307fe03440538a8c8027004c51f404d867a08a4274804d2096101428b914a809b0cf43a68813242a29345f782411495004e19e82bb13e6000452083ff08f6144c009842d01fa0fcc491806d01fe11242238d6880270ffc000847b0c1643ac0098a4d07fe000423d833d057627cc5208003177a139c00a919d0fbe1d24522907b0fba333c8a58285080a0c141ca8d3a80270ffc000847b067a0aec4f98a410c1201d464384e7018e46743a487dd22960f549ea4001857611a4236804d0026018c03f8a4d13e60cf4523824101b6292c39b8001085901fe009846d010e2a3403f801508d20134120846d0003086405b815f000102de03a80d901a5021e05b807f0026444488a808700ea0d8a043c371002600541b18219010d02de41f807f002a086438a801308d2013423682bb014e280c06d911106563eac080898301625872053c0750482021c00080d92c39021e19582cd052501fe031846d057606f41df807f0e2a13cca70851906e6204c3a6835d017645ac4f7407f88da0d64009846d151a) (q (ReplayFast.packedGroup 6 0x55ccac3960703ea035c523409b891e027a031c14309e9002e0058115025603540048025015a005437b81230b1a02dc04d838500c50356095800b022a02b407986cf00e202541958341002a1bdc99989970246163488888eb00c502b61ff80f30aca48c4316812b0016045424e8ffb213e005405c8009015902e694a84cc815b06541958171231a428c0da82db015a0b0479240ad80e2045c05c87b10f36035405689a681ab01c408b83af0f621e6c4d3858d283a0352095c00b022a04ac69d800b1f2610146d88f810b9e3e547478f8705b60f72095c00b07fe00549188cec80170ffc00583ff00e9048e92b962080530b54014411d85d2349208dd391124504660f683fc822f01c44d889b51f5226b208ac27d0066025203cc0791fdd03fe00f903681fb088414883a481ef33dc2038e4680af382402b40eb880e56fa073c1d92b4d0376004839481334f248d6409585f20052039c38122290056504809500e600542338a0f002a0094039835d00be283448f83a3140a2864195811b1b5901ce0398095802a002409e839501ba0d3c5de8db680e702540398a18812b017c04a8a0b0b1a00541ae805f044e05d400480dc812b282c1ae801500120c2c48f8025027901ce88b801480db429401983b8802b282450a957d00da00546dc8a1504a2286c2788a0c80db017c1ae80151b72247c50a8711217a491407680050656057c6d689ef1476197412c826325c20b440368135029a054c04c934f141501b650a8015123e0d746dc80ed13de49146d6865d06564bac0ff90bd000a057c04a837103c100561ae8a15002a42f492280ed06e227bc0398005027a01b4a2b4073865603da00aca1501fe01cc50984e9002a267c07b407381fe2854894801509e62832036d18d25d1015e1ed81be80a31e04a6a893480732f9c02592888013321c84386c70c8e192c004846722e2085c0ff8039065652bc49f839b00ae109c02886c3003e0c84a60832504aa098c37a876b05521d248ce4051a10e1b1c3238039127e0cac8b881ff0c961b348c693b106cd00e60049171042e03ac23386c70c8e18b48438c870d5a00e400a8a3f124e03f43d887590f2e213c028807316b201b456980e70cea006c1168589051901ce0bb815500e60b4c1228b4e81cf01b45a4815d057d014649380e702f900e6004917103fa1b1c0758467210e321c003803900a2128408a8b9f00ee57da08ac6c7001203ac64390870e36119c8b881fd00a2128432384bd03fe192c4328115003a4a6434e8d1f0866007c20083e10af6133a08ac00908ce1c6c36388650ba6321c32384bd086e3f24ab88d1e8223059c228930e821f05cc7324051894e46249398dca80731b1c3238009000e1c6c25e827d22e207f4233864b08161274811805100ee1894164803880a312742058415094609f41ff80511c9e3f9c1128ddb1fc63ae47f58767023a154c8278c07187600743158f3080a3014422484511f9a301c18c802680a337646eb8ce51baa35ec6e4854d088a4f0c08e8dcd209e301c21a8091003a18ac18c85b11b3601446c9410b817a345c6178cfe817b02f43de8ef704863b2205ece5b1cda05cc73440098d8e192c3218647210e1c6c6438083071241240fe81ff0402027c08582ab017a0d24004809f05561b1c3218647210e1c6c8c6918b0476108a05ec09f0d8e190c325808307121c6c82481fd0402042c15581ff190e2ef43239087017a46348c592eb027224fc9398c7c817b1b1c3239087003e02f2085c6c70c96321c2f991f506ce08cca7d86cc81fb30249f6807281f312d41b740d1820e321c068807f01fa028ea3f80a30ee5034604f810701f2042c10481a9035607440d7808b155a0adc06881690755042e04f8379223a027c083848f019204da07cc1070c4a042c8c380f92846027c64381e51ede04d415b91f504aa12243ae873a8217082404f8107056e03440d5848103c9041e0fd90a88203458409b40ff86e2445450a40fd8c7e027a07cc32b081a057a079c19101ed03b6150809e80c300945b78a3f124e09240308223067e119c5a8815d29b60f542c2841a800300040dd40af800202ba074c00102f5023e000808e80bf000402f40e780021232072c0010231038e000842e81bb000410140db8002138a06cc00109590356000868281a7000425440d180020992064c0010925031e0008490818b00042ea40bf800211d205dc00108dd02e600089ca816f00044f540b58002251a056c001278d029e00085f6813f00040d2409d800225ca04dc0011365021e000895a81070004136407f800209aa03ac00103f101ce0008b6a80db00045ab406b800225da031c001165101860008b6c809b00046188491282e124a01ac2312381009e6af8ee11fca090c75a40138eda14a48d3400d880e3e4a004d039071500161b880be80070ab496a400180020aec2fc800902f211cc0028a4113e60cf45238a3f04520034491800310260a9c97d8a4d027e292a006c005067a17e4004817908e6291c114800114820aec4f985e3073e28fc4438883001a182c3048171002657e41958341068e282450e8a4b0ca61c3401a8257009a1e741e181570d22009c3a4874d0fba204c8c196010a321074ac084712b11009e114904b1e92009c05a8728809b08a440a874f0fca14649be8f48806b178c87982810f1e) (ReplayFast.packedGroup 6 0x2f9c7004037805235bc0068127002a013c06b876d203200dc7f683011afa39549678e06806f00a46b7812701ae1db4806803700b33b945f38d64806f1db48069019002a00a418080371c0a4b3c66b8be71ae1014600483ea809f0d4c44640378602393a017c00d024e1a2c014828301b2008ea2b8006801b008c006803304fa0272006c0651d1a00dc0328015005e1914138809f004600a400681db2396254c0a487930696150c31482e121c20ea41af82b7009e4da43de807a806f019400a802f04e2008c1a49423006e1e04028871f00a60ffc3de805905fa3eca029c32b015900de011802f013e01941a4942303ce00543228271054200a401b800d05c21884340867d0eda4b7426180cd201a014c1ff87bd00dd014e00a802900a6017469c407b827a0162034c2ad015101960178341068609c418a80150c8a027c1508023005201a41ff87bd00b20bec03281db0f260b843b6900d00df3b741258fae80d30054322832b004600a4018800900a64ee49a482fb14764d7c03480411ede0b0a029c7bd285e0162017c09f004600a41418263002a00bc3c08052801b00343de86f880d300a46a8803705c21dd43e18e3307fe00a498c808f01ed01960148dff1c6e090c679405980520c9a006c02924ae10240068d3a80a701643de89d713ce3dfa017c0570029008e011802f0f020d52017c09f005e0c540118053013e00bc13880230562575c1ca8009003e12e2029c3b100c9013e3b6901900dd00be017803306aa00bc019807b04ea013c034805280f74a0c25240698b4a16740118125005218fc0348101029a0e34add813a80d30e54004807e80a713ac017404f805e014c0118029018a45f41a984eb01be439497486f523e900be029802300520a0c027802f08364374034801f0f0209dc131831b063a2b1c25084c30126590c143406980d20d52017c02300f600a4017828280f70164029806926fe001a034c02901b20a0a02cc01500521e6417b800680a7014c02c81e70066129202cc275059601ac087800680a7008c01482830d1600be06c87808047008c03b805307fe1ef42578e8d005200dc257802304fa191407f82e10eda406402983ff04e2020420d8047003e00bc13b8845063e18848d9830927ae0d2c167844100f601a405382a1051202f402c407b850e147c01d811880a700a42578023003e00bc310805325ba0d24835839480df4d249cf8dcf1a35014e01184af003e00bc19580291ff6014a034c31718820d5c37f838f09321aaa017c02304e212bc07f827d0c420dc4014866b06861a049e4888b182e00645df86fd086235443de802f0162031c034402f8052354414b4023895e00cc03e80150052065401183ff0f7a01bc03d8926804712bc07f8029006e00cc32282e10eea1d140d18047032a18848d9837101163a349eb8269059e008c04c92ff1e9a1ef470e93591dd600bc6d040999aa21ea48ac9468811700a40d1804700660654310808b013224940148ac51dde01ba04cc029006e00cc32282e10eea1f0c3b690190346011c0ca86210116026464c925502d60d2c3de8eeb1ea2373c6d040998052065404c924100dd02664aa90cf12bd022e6a88c650f5254d460b80af045502060148dc319be090c6c8407d8052068c00f839501a60364073407ba6b20bd4162406fa8023522034c17905ca29443b28a3c80b3337c6a792cf1a2d014e1f580318912017a014c27b0052023400393370062027c13f8273193e047a018c029000e005401882ef00f60ffc262403d8166027a018c029082a00a40468007266e00a42d68031193e53f403682730007020401e809f072a0e34434808b293a000c5be40318052023401485ad193e53f400a8067000e0bbc1398085006200fe0588015013e0e540079117052a12241f680b501f61d343d99119023500c601485ad0cd6005400382f507fe00c433c9234806335dc71b80311bfd00a600a827b0052050401f800724620b5201fc029028209ec00a80570052042413d814100d200a40a0827b002a015c014827b021209fca7e845c805300a401e827300aa09ec01f8053031201f404f815900dd014e13d80de807f00a401e827300aa09ec0368dd3007e052413f94fd0d1604343c0839300fa116407c403f807a09cc13d827f24c2016464f8053056e027a014c27b002a00a401f80072a820b5202bc417000d00a602b802900d309fc1398007002a0bd4a2b95691c3238f202bc0df00530054014841700d100a602b845d0c8e00a202bc27f00ad023e22d808280b312ac02c803d0d16327c14e86490c82534c85d808e80af001c5d0801500ea1c7c64c868d0132015c0b5405f849a017a08fc00f20b9045e71282e91d950456361801f0d8a191c2b2849d0206516c1108291051e0ab4157861b08960ea460983cf0265040e280909e813b32fc00a408787b21252039c71f222e0e0a014c029002901ae2d6827d006654841dc827504fe16140ef8dd325c204c466a820f0e020054039806b23ea40dc65f407380e6001c3ab833902a60cf2039c0070672086c68582f71ac901ae081809d010e01cc0354103869a04544ba895912720e040814115869a22ac49e8073126d043e2d6811e81d328fc49380e9222a1c4c1028b5481e73a8c0878ec281af008417040d5956645a458740b7914a017a056c05f07d2)))) (q (q (ReplayFast.packedGroup 6 0x2400d82091b6a00bc321864b01b500be0088395001200ac00d8db504124aa4064401b80360ea2015c011008a00bc251802a805f00442518271072a00440048017a552102c022814300fe02ec1e98017075100760068e9c8033003475e8e9f09fe398a008c0150032007401780092846004411c83492b32027c5cf80690d9e1894070916f0191007600680191bea361c2968e8e802300bc00c801d00223fec84f801301823a34859402f8032009e09e8012803b006400a80130d9e4d7a00cc0770022106c13883ff002a00741ca80190d861b1427c8ffb0c8e0024253864b0802164404b85ed00fd00760088047083609c41ca801d0716027c0048239027e4aa48618383069221a444d8037059e012200ec39500220054898909f0716007468088e8803b159ca2d869701b5006e6cb807e8023003400d8011004e3a3c09e80090c4a0072013c3950d86007c108838a8023004413883ff0032005200dc00d0066102c0088395001208e41c5809f04e20f1495490c3069221a400d82ad079e11aa00dd5d700fd00660068eb9004e37d46c384510035004600682711ff641bc898909f005e159424e809f00be3a3c21580b90182002409690b3055e4f24008801908ee013405f402f81c609c41ff800d0a9e0054017803386d23a3a017c00d054244c40b88383072a0e2c37386ad069603244348d01096634440f480391bd239747db8e6680530024018400f801a0a846858eb71cc22f9c3be87850efe1f0c75c8029001a0ffc1508eb71cc22f9c3bf87c309b201fc00780a309163ab43e68e9c805300341ff8d0b1d722ef403b805b1d5a16cc3e68e9d09165744048828b1cd500765cf804325a202ea009ce8f001b004c00a800d003a00a416e8033005d00a600a8013001a00a404f80510066018c0d1401d8026005400e801300521614141800d013e018e06c895d00460176a7e90a525a901460068428805f3e4c17782e31e0d0076006800705de0b7c787401384e209f400a802f0026017402881db0039014600a800d00a2076c0784051802a01440ed80150486018a02ec0770025014600680292772101c1718f18802700bc009827104fa00a402e8065014248d46a680290142014402e87930c8a0054006823d05c248d43b680811a42353c6898d4b0ada06046a2806f1a86116c03884a11a8d01c63f483b70c3230ac94084c9087a345a032c27d04e200bc02e806480df403480a83b318aa45cc130856f28360b1c39940658c22019491a8fae80cb48d41218edc80bb00a49a4939f00ba00a42af8d4880bb1914014939f230a1db4806934900ba00a49cf855f1f5d0176014840701da01ba028c05d00a2005202ec015001a4c2c075805c805f004c0328077002600bc032c4a3002a0034acc4063801a018c17d889e80c7003408b402f8026128c00a8051005e09c413e805c80bf0e5404f81150715017600a800d2616090c7664051801a00a408e8cf8805f004c1ff8565065600bc04f80510062191c340838d01fa0166063807e80a3128c028402f87fe0cac1a3819100430374038805e803b00340148d3b05f60b8c67840138026076c00a800d00ee0e1a009c27d002600a43c9827101ae1dd43e18021002a00340148f411e0a4ef400e844f1f3e4d241218ee2803b00340148f41277a214420388a30f31004e00a8013001a076c4744013802a0034173827d04e2004c24f8045001a027c00e802b03ae00bc1c6805700e6412401b834880af027c03a807f0816031c28186d0806f1b943738869092900be022802b013e09f400483c521864aa41a48423041e47d408380be805709f40a7839502420f148618422803b027c022800d0052062c0a483950716434434f945b041256dc08140178156018a009c015001a4dd401481e906f6344472882eb1bfa35cc12187a30b9e383c0c08e12801b003400b84a3002a00ac02b800d0026005c2b2801d062a0d0c1a09295001203d411c84d2803b003400b801327920074245402b801a005c009812700ee01f200bc00d024e00a400b802b0506036404a800d0026005401491ef2cba150c314880b23ee0db484c89a28057005c00981db00b1005e00681270052027c00b82830d16098c011401780ee004e009800d002e00ac0068127002a004c251802f000e0bd4726402f801a004c07f802b024e00a414180d9005200342518d6f002a30f43b6901924aa0d2c00382f51c0a35ec6e78e4e8057004c0068113024e0d0c4458bbf2a0a027a009c037001a049c0178021005209c402e830900f201947c98d6d1fe637947738ff50d7200ac22891850026326a03cc00d024e00bc01b827100ba0c2400a802905fa34ec7c980cf0eda40345e38ed680bb0034093805900520a644a991cb069601740328f931ada3fcc6f28ff5038a00ac22881810f0e3f6c6188efe80cb049c0148ee51aca01e412185cf28310176014801505fa34ec0938f930a6e016476b824307fe216202ccced002900de017800d024e09c404f8037008a049415880ef23f21b9ca6a92a907060e340a481d7188e0d2201bc09f054200bc138800d024e008400a8029006e0c2402c85c500ba0c047f6405d9afa380c0ee918480b300bc138809f0542003402e80291ade049c06b876d201a016202ec02f04e2027c1508015060200a46b7800d024e035c3b6900d19f2) (ReplayFast.packedGroup 5 0x14a00bc01700320044005800f065609c4018800d06924d447b98e8f21d61b9437182310012020c4dc819308c614dc103825e802f005c0078019002a004c120942c802f004400a800f0016006400b801300122974289838115660354020803480330064195800f002209040568019222e002a00cc011001e0cac01880190016003c006827126a2027c1188009071a06b40f692bf10d2120403b83ea80330044007832b0062003c00a801100160034118800902f20d24195809f124a28f452d9467071a05dc6b381ad14a61ec40f58797058201dc1814011868e002c0c8800f06820094137400b801a004400580051d1d002e005800f065600a400680150022007200bc32b0061004600883c507290046005800f06560374018400b801a00440058f73002d002e0088017068e002a00bc00d1d1e003c082801480230d1c007832b0041003e13d8011002e0104138800f013d005e00680170036106c00c802b026a0cac03f877307c637ac05b89268057006c00c841b002e004403f87731b2e11840f2800d1bd612bc06481ef2a350066006801b002e00441ff80150656002488b834904e20c24019811104a628fc030822316020e043d88797003e04d418386330d66006200fc4b7046212bc19b803b2531006e0068011079e09c400d8e8f03ca127c8d481451ede007c04f8a3b243e013426c80ba803f08c420589e08037005c13883cf0022006c0eb849f013e026c02b8009222e43ac1c683490dce0b5c01b401b802e09c41e68011003e18f404f801b0056191c3208681071a03f406d402b8c7a4b041e6844d01a20dd405f401f802e09c41e783cd0022005404f801b00b20ab4157801f0686013c474401f869201fc20580bf014a1704621808680370f3c88b8231242243ac1a4840b0c7a06ac372846a802f04a4008c01103b6003400f8017002204d4138801b00561b3c3168781061200cc0888eb71cc2342c0618e9c8037003400f8017002204d413880150656006c0158009284646342118349040e05b418490b3006604449f980e8803700ac00b86cf001200440c58185003e106c00d86430c96082406d8c5106d60f9c03f402b802e009a00fc017002246a4013401da6be3a3a00bc01104e20ffc1ca801d002e106c006801f024a18ac9538d010012082c35692a900560d241848033022200e2015c1250c560d04b1281e70a7e428c0724017803e002400b89a2803b0e54138802b005e0ffc09f8349061200340168645003a0f243dd900d013e0a84021825d04b615b40258d0c808700347304039805a191400e83c90f7e41840198bf9021500ce00680f31a1d00be0158011072a)) (q (ReplayFast.packedGroup 3 0x64003401781b24b846e981a30c4200f40428364801f001c64f868b002a006406c92e11ba6005c0d180ff00aa003a00cc11b1b5a0fba005c27d0015003e003801305e2003a00bcb93013d0046148809e801b003473f400f801a37d2001c00b06e2003c0338007013e02341398085002a005ca7e806d193e0e541c68003007e21a414a8011003e253c08d4017801e023400580de80231054007c00b0506027c131800f29fa008a007c0150016027c141895d04c600341c680d3072a0dc48b0800f06b61a2c02e89450f02079c11890432b4a24b4491893329d224aa007c94b000d002e13d800f0016004400b91170482) (q (ReplayFast.packedGroup 2 0x413f8275032a439403a85a50b5a001c5148161239a022400882f2800301d4005800f2c9e135c001808d002a0a0c00080d9000a28a4006935f215a0302002c00f0016593c00180050025005e1ca8026801f002c00780170b5a037a00bc0df001e001c00a80cb00d60062007c0df002a1a2c64f800f002e) (ReplayFast.packedGroup 0 0x1e00040128009002d000600a800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31142 : (runProg 6 (evenMask 217) (s31142,get4 s31142 0) p31142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h82 h84 h86 h88 h90 h96 h102 h104 h106 h108 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R (R Z5325 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1821,(R Z6174 u82 82),Z1821,Z1821⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7063 u44 44) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4266 u22 22) u86 86),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1016 84),(R (R Z5408 u22 22) u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 Z2081 104),Z6558,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3110,(R Z7228 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4874 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1308,(R Z5653 u96 96),Z1308,Z1308⟩,⟨Z2401,(R Z6751 u82 82),Z2401,Z2401⟩,⟨Z3264,Z7567,Z3264,Z3264⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5077 u22 22) u86 86) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1513,Z5864,Z1513,Z1513⟩,⟨(R u113 Z2636 113),(R Z6906 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R (R Z7700 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1874,(R Z6222 u82 82),Z1874,Z1874⟩,⟨(R u113 Z2947 113),Z7117,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4378 u90 90) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z5486,Z1129,Z1129⟩,⟨(R u106 Z2172 106),(R (R Z6611 u44 44) u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3162 127),(R Z7254 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4939 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z5739 u96 96),Z1388,Z1388⟩,⟨(R (R Z2503 u108 108) u110 110),Z6808,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨(R u127 Z3298 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5114 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5978,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2687,Z6972,Z2687,Z2687⟩,⟨Z3589,(R Z7737 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1930,Z6406,Z1930,Z1930⟩,⟨(R u106 Z2994 106),Z7144,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4742 u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1235,(R (R Z5538 u90 90) u96 96),Z1235,Z1235⟩,⟨(R Z2237 u108 108),(R (R (R Z6683 u44 44) u108 108) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3201,(R (R Z7289 u82 82) u110 110),Z3201,Z3201⟩⟩,⟨⟨Z486,(R (R Z4968 u90 90) u96 96),Z486,Z486⟩,⟨(R u84 Z1428 84),Z5775,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2533 113),(R Z6837 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,(R Z7639 u110 110),Z3372,Z3372⟩⟩,⟨⟨Z689,Z5153,Z689,Z689⟩,⟨Z1712,(R Z6034 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2745 113),(R Z6997 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,(R (R (R Z7787 u44 44) u108 108) u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2009 104),(R (R Z6476 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3057 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4795 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1292,(R Z5581 u90 90),Z1292,Z1292⟩,⟨(R Z2345 u110 110),Z6722,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3247 63),(R (R (R Z7388 u44 44) u108 108) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z5021 u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1491,(R Z5809 u102 102),Z1491,Z1491⟩,⟨(R u113 Z2569 113),(R (R Z6875 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3456,(R Z7665 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R Z720 u110 110),Z5184,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1791,Z6111,Z1791,Z1791⟩,⟨(R u63 Z2815 63),(R (R Z7032 u110 110) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3683,(R (R Z7834 u44 44) u108 108),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3749,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R (R (R (R Z5329 u22 22) u86 86) u90 90) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6194 u82 82),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7096,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z185,(R (R (R Z4278 u22 22) u86 86) u102 102),Z185,Z185⟩,⟨(R Z1044 u22 22),(R (R Z5412 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2104 u42 42),Z6570,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3120 u108 108),(R Z7237 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z390,Z4890,Z390,Z390⟩,⟨Z1341,(R Z5676 u102 102),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6755 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z7577,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z602,(R (R Z5082 u22 22) u86 86),Z602,Z602⟩,⟨Z1536,Z5869,Z1536,Z1536⟩,⟨Z2658,(R (R Z6913 u82 82) u110 110),Z2658,Z2658⟩,⟨Z3536,(R Z7708 u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R (R Z5350 u22 22) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1894,(R (R Z6275 u44 44) u108 108),Z1894,Z1894⟩,⟨(R u113 Z2956 113),Z7125,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4518 u96 96) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1155,(R Z5517 u90 90),Z1155,Z1155⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6623 u118 118),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3166 127),(R Z7262 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4944 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z5751 u96 96),Z1393,Z1393⟩,⟨(R u49 Z2514 49),Z6817,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3319,Z7611,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z645 79),Z5126,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),Z5995,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u84 Z2691 84),(R Z6978 u110 110),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3602,(R Z7746 u118 118),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1934,Z6418,Z1934,Z1934⟩,⟨(R u106 Z3005 106),(R Z7150 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4757 u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1241,(R (R Z5542 u90 90) u102 102),Z1241,Z1241⟩,⟨Z2295,(R Z6690 u110 110),Z2295,Z2295⟩,⟨(R Z3225 u118 118),Z7297,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4977 u90 90),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5790 u102 102),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2540 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3392,Z7644,Z3392,Z3392⟩⟩,⟨⟨Z694,(R Z5160 u102 102),Z694,Z694⟩,⟨(R Z1736 u42 42),Z6063,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2765,(R (R Z7004 u44 44) u108 108),Z2765,Z2765⟩,⟨Z3644,(R Z7791 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z146,Z3885,Z146,Z146⟩,⟨(R u84 Z951 84),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2062 104),(R (R Z6514 u44 44) u108 108),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3068,(R Z7192 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),(R Z4813 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1296,(R Z5605 u96 96),Z1296,Z1296⟩,⟨Z2352,Z6728,Z2352,Z2352⟩,⟨(R u127 Z3251 127),Z7412,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z5026 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,(R Z5813 u102 102),Z1495,Z1495⟩,⟨Z2594,(R (R Z6879 u110 110) u118 118),Z2594,Z2594⟩,⟨Z3464,(R (R (R Z7680 u44 44) u108 108) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z727 15),Z5189,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1799,Z6134,Z1799,Z1799⟩,⟨(R u127 Z2840 127),(R Z7037 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3697,(R (R (R Z7845 u44 44) u108 108) u110 110),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1851 104),(R Z6203 u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u49 Z2921 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z194,(R (R Z4294 u22 22) u86 86),Z194,Z194⟩,⟨Z1064,(R (R Z5416 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u106 Z2110 106),(R Z6586 u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3124,(R (R Z7244 u82 82) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4907 u90 90),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1367,(R Z5716 u96 96),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6763 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7584 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z5086 u22 22) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5887 u82 82),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2671 u20 20),Z6922,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3543,(R (R (R Z7723 u44 44) u108 108) u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,Z6318,Z1913,Z1913⟩,⟨Z2969,Z7129,Z2969,Z2969⟩⟩,⟨⟨Z247,Z4574,Z247,Z247⟩,⟨(R u88 Z1161 88),(R (R Z5521 u90 90) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,(R Z6659 u110 110),Z2189,Z2189⟩,⟨Z3192,(R Z7269 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4950 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1398,(R Z5756 u102 102),Z1398,Z1398⟩,⟨(R u49 Z2524 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R (R (R Z7625 u44 44) u108 108) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z656 79),(R Z5144 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6011 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R (R Z6987 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3616,(R (R (R Z7761 u44 44) u108 108) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z888 u20 20),(R (R Z5374 u22 22) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1944,(R Z6434 u110 110),Z1944,Z1944⟩,⟨(R u63 Z3024 63),(R (R Z7166 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z4785 u22 22) u86 86) u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1274,(R (R Z5551 u90 90) u102 102),Z1274,Z1274⟩,⟨Z2318,(R Z6703 u118 118),Z2318,Z2318⟩,⟨(R (R Z3229 u110 110) u118 118),Z7332,(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z512,Z4988,Z512,Z512⟩,⟨Z1471,(R Z5795 u102 102),Z1471,Z1471⟩,⟨(R u49 Z2544 49),(R (R Z6851 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R Z7650 u118 118),Z3399,Z3399⟩⟩,⟨⟨Z703,(R Z5164 u102 102),Z703,Z703⟩,⟨(R u106 Z1758 106),(R (R Z6083 u44 44) u108 108),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2776 u22 22),(R Z7014 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3658,(R (R (R Z7810 u44 44) u108 108) u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4058 u22 22) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5394 u22 22) u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2066 104),Z6534,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3093,(R Z7216 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4850 u96 96) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1300,(R Z5620 u102 102),Z1300,Z1300⟩,⟨Z2362,Z6735,Z2362,Z2362⟩,⟨(R u127 Z3255 127),(R Z7440 u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z565,Z5047,Z565,Z565⟩,⟨Z1500,Z5823,Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z6885,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3491,(R Z7685 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5314 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1809,(R (R Z6151 u44 44) u108 108),Z1809,Z1809⟩,⟨(R u127 Z2849 127),(R Z7043 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3706,(R (R Z7849 u110 110) u118 118),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R (R Z5338 u22 22) u86 86) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1863 104),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2932 49),Z7106,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4302 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1071 u86 86),(R (R Z5455 u96 96) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2116 106),(R Z6594 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3151 127),(R Z7248 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z406,Z4918,Z406,Z406⟩,⟨Z1376,(R (R Z5721 u96 96) u102 102),Z1376,Z1376⟩,⟨(R Z2477 u44 44),Z6784,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3292 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z5104 u90 90) u96 96),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5958,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2681,Z6963,Z2681,Z2681⟩,⟨Z3572,(R Z7727 u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z810 u96 96),(R (R Z5361 u22 22) u86 86),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1920 u102 102),(R Z6335 u110 110),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2987,(R Z7135 u118 118),Z2987,Z2987⟩⟩,⟨⟨Z260,(R (R Z4735 u22 22) u86 86),Z260,Z260⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5533 u90 90) u96 96) u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2230,(R (R (R Z6676 u44 44) u108 108) u110 110),Z2230,Z2230⟩,⟨Z3197,(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z470,Z4962,Z470,Z470⟩,⟨Z1406,(R Z5760 u102 102),Z1406,Z1406⟩,⟨(R u113 Z2528 113),Z6830,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,Z7631,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),(R Z5148 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6019,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),Z6991,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R Z7766 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,(R (R Z5379 u22 22) u86 86),Z936,Z936⟩,⟨(R Z2002 u40 40),Z6446,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3049 127),(R Z7172 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1286 u90 90),(R (R Z5556 u90 90) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2341,(R Z6714 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3237 63),(R Z7349 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z5008 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1481,(R Z5805 u102 102),Z1481,Z1481⟩,⟨(R u49 Z2548 49),(R Z6859 u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,(R Z7658 u118 118),Z3434,Z3434⟩⟩,⟨⟨Z711,Z5180,Z711,Z711⟩,⟨Z1786,(R Z6095 u118 118),Z1786,Z1786⟩,⟨Z2806,(R (R Z7028 u44 44) u108 108),Z2806,Z2806⟩,⟨Z3666,(R Z7815 u118 118),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4127 u22 22) u86 86),Z172,Z172⟩,⟨(R u84 Z1006 84),(R (R Z5404 u22 22) u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z6550 u44 44) u108 108),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z3097 u44 44),(R Z7224 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4868 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1304,Z5647,Z1304,Z1304⟩,⟨(R Z2369 u42 42),(R (R Z6743 u44 44) u108 108),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3259 127),Z7458,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5073 u22 22) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1506,Z5833,Z1506,Z1506⟩,⟨(R u113 Z2632 113),Z6893,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R Z7693 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5319 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1814,Z6158,Z1814,Z1814⟩,⟨Z2859,(R (R Z7051 u82 82) u118 118),Z2859,Z2859⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R (R Z5326 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1822,(R Z6175 u82 82),Z1822,Z1822⟩,⟨(R (R Z2884 u24 24) u40 40),Z7065,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R Z4269 u22 22) u86 86) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5409 u22 22) u86 86),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z6559,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z3112,(R Z7229 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u88 Z382 88),(R Z4875 u102 102),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1310,(R (R Z5654 u96 96) u102 102),Z1310,Z1310⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6752 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R (R Z7573 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z593,(R (R Z5078 u22 22) u86 86),Z593,Z593⟩,⟨Z1516,Z5865,Z1516,Z1516⟩,⟨Z2645,(R Z6907 u82 82),Z2645,Z2645⟩,⟨Z3517,(R Z7701 u110 110),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R (R Z5344 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1885,(R Z6223 u82 82),Z1885,Z1885⟩,⟨(R u113 Z2952 113),Z7118,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4398 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),Z5504,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2182 106),(R (R Z6612 u44 44) u108 108),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3163 127),(R (R Z7255 u82 82) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,(R Z5746 u96 96),Z1389,Z1389⟩,⟨(R u49 Z2509 49),Z6809,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3316 u96 96),Z7602,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5116 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5990,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2688 84),Z6973,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3591,(R Z7739 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1931,Z6410,Z1931,Z1931⟩,⟨(R u106 Z2997 106),(R (R Z7147 u44 44) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z272 u22 22),Z4747,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1236,(R (R Z5539 u90 90) u96 96),Z1236,Z1236⟩,⟨(R Z2238 u108 108),(R (R (R Z6684 u44 44) u108 108) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3210,(R (R Z7290 u82 82) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u106 Z489 106),(R Z4969 u90 90),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u84 Z1429 84),Z5779,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2534 113),Z6839,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,Z7640,Z3375,Z3375⟩⟩,⟨⟨Z690,Z5156,Z690,Z690⟩,⟨(R Z1733 u42 42),(R Z6035 u82 82),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2750 u118 118),Z6998,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3639,(R (R Z7788 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2010 104),Z6483,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3061 127),(R (R Z7184 u82 82) u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4796 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1293,(R Z5589 u102 102),Z1293,Z1293⟩,⟨Z2347,Z6723,Z2347,Z2347⟩,⟨(R u127 Z3248 127),(R (R (R Z7390 u44 44) u108 108) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z5023 u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1492,(R Z5810 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2570 113),(R (R (R Z6876 u44 44) u108 108) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3458,(R (R Z7673 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z721 u110 110),Z5185,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1796,Z6118,Z1796,Z1796⟩,⟨(R u63 Z2826 63),(R Z7034 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R (R (R Z7835 u44 44) u108 108) u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R (R (R Z5330 u22 22) u86 86) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z1845 104),(R Z6195 u82 82),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7097,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1046 u22 22),(R (R Z5413 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2105 u42 42),Z6578,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3121 u108 108),(R Z7238 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u88 Z391 88),Z4891,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1343,(R Z5678 u102 102),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),Z7578,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z603,(R (R Z5083 u22 22) u86 86),Z603,Z603⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5870,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨Z2659,(R Z6914 u82 82),Z2659,Z2659⟩,⟨Z3539,(R Z7710 u118 118),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),(R (R Z5351 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1896,Z6298,Z1896,Z1896⟩,⟨(R u113 Z2958 113),(R Z7126 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4520 u96 96) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),(R Z5518 u90 90),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6654 u44 44) u108 108),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3175,(R Z7264 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4947 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z5752 u96 96),Z1394,Z1394⟩,⟨(R u49 Z2515 49),Z6818,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,(R (R Z7618 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5139 u96 96) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z5998,Z1629,Z1629⟩,⟨(R u84 Z2692 84),Z6979,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3613,Z7747,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R Z5371 u22 22) u86 86) u96 96),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1941,Z6426,Z1941,Z1941⟩,⟨(R u106 Z3008 106),(R (R (R Z7163 u44 44) u108 108) u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4759 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1242,(R Z5545 u90 90),Z1242,Z1242⟩,⟨Z2300,(R Z6691 u110 110),Z2300,Z2300⟩,⟨(R Z3226 u110 110),Z7321,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4980 u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1447,(R Z5791 u102 102),Z1447,Z1447⟩,⟨Z2541,(R Z6844 u110 110),Z2541,Z2541⟩,⟨Z3394,(R (R Z7647 u44 44) u108 108),Z3394,Z3394⟩⟩,⟨⟨Z695,(R Z5161 u102 102),Z695,Z695⟩,⟨(R Z1737 u42 42),Z6066,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2767,Z7006,Z2767,Z2767⟩,⟨Z3647,(R Z7794 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z152,Z3886,Z152,Z152⟩,⟨(R u84 Z952 84),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2063 104),(R Z6518 u110 110),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3071,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4815 u90 90) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1297,(R Z5606 u96 96),Z1297,Z1297⟩,⟨Z2356,(R Z6729 u118 118),Z2356,Z2356⟩,⟨(R u127 Z3252 127),Z7424,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5027 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,(R Z5814 u102 102),Z1496,Z1496⟩,⟨(R u49 Z2597 49),(R Z6881 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R (R Z7681 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),Z5191,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1800,Z6138,Z1800,Z1800⟩,⟨(R u127 Z2841 127),(R Z7040 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3699,(R (R (R Z7846 u44 44) u108 108) u118 118),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z753 79),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1856 104),(R Z6210 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2927 49),(R Z7103 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4297 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1065,(R (R Z5417 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u106 Z2112 106),(R Z6587 u110 110),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3127 63),(R Z7245 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4910 u96 96),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1369,(R (R Z5717 u96 96) u102 102),Z1369,Z1369⟩,⟨Z2454,Z6769,Z2454,Z2454⟩,⟨(R u63 Z3273 63),Z7585,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z5087 u22 22) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5951,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2672 u20 20),(R (R Z6927 u44 44) u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3553,(R (R Z7724 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3814,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z789 79),(R (R Z5355 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1917,(R (R Z6330 u44 44) u108 108),Z1917,Z1917⟩,⟨Z2978,(R (R Z7132 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z249,(R Z4617 u102 102),Z249,Z249⟩,⟨(R u88 Z1162 88),(R Z5522 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2212 u44 44),Z6663,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3194,(R (R Z7270 u82 82) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z455,(R (R Z4951 u22 22) u86 86),Z455,Z455⟩,⟨Z1400,(R Z5757 u102 102),Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z6826,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R (R Z7626 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z657 79),(R Z5145 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6014 u110 110),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6988 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3617,(R (R Z7762 u44 44) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z889 u22 22),(R (R Z5376 u22 22) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1977,(R Z6435 u110 110),Z1977,Z1977⟩,⟨(R u63 Z3025 63),(R (R Z7168 u110 110) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4786 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1282 u90 90),(R (R Z5553 u90 90) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2319,Z6706,Z2319,Z2319⟩,⟨(R u63 Z3233 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4989,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,(R Z5802 u102 102),Z1478,Z1478⟩,⟨(R u49 Z2545 49),(R Z6852 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3413,Z7651,Z3413,Z3413⟩⟩,⟨⟨Z705,Z5166,Z705,Z705⟩,⟨(R Z1761 u102 102),(R (R Z6084 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2777 u22 22),Z7015,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3661,(R (R Z7811 u44 44) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4078 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5395 u22 22) u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2073 104),Z6535,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z3094 u44 44),(R Z7218 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4855 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1301,(R Z5621 u102 102),Z1301,Z1301⟩,⟨Z2363,Z6738,Z2363,Z2363⟩,⟨(R u127 Z3256 127),Z7444,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z567,Z5051,Z567,Z567⟩,⟨Z1501,Z5824,Z1501,Z1501⟩,⟨(R u113 Z2622 113),Z6888,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3493,Z7688,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1810,(R (R Z6152 u44 44) u108 108),Z1810,Z1810⟩,⟨(R u127 Z2850 127),(R Z7044 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3716,(R Z7850 u110 110),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5339 u22 22) u86 86) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1868 u108 108),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2940 113),Z7107,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4306 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),(R Z5462 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2135,Z6598,Z2135,Z2135⟩,⟨(R u127 Z3152 127),(R Z7249 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4919,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R (R Z5722 u96 96) u102 102),Z1381,Z1381⟩,⟨(R Z2478 u40 40),(R (R Z6788 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),Z7594,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z618,(R (R Z5106 u90 90) u102 102),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5959,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2682 84),(R (R Z6966 u44 44) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3575,(R (R Z7728 u110 110) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z811,(R (R Z5362 u22 22) u86 86),Z811,Z811⟩,⟨(R Z1922 u102 102),(R Z6342 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2989 u42 42),Z7136,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z262,(R Z4737 u90 90),Z262,Z262⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5534 u90 90) u96 96),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2231,(R (R Z6678 u44 44) u108 108),Z2231,Z2231⟩,⟨Z3198,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z471,Z4964,Z471,Z471⟩,⟨Z1407,Z5762,Z1407,Z1407⟩,⟨(R u113 Z2529 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3355,(R Z7632 u118 118),Z3355,Z3355⟩⟩,⟨⟨Z669,Z5149,Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6022 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),Z6992,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,Z7767,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z938 u20 20),(R (R Z5380 u22 22) u86 86),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2004 104),Z6454,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3050 127),(R Z7173 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4791 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z5558 u90 90) u102 102),Z1287,Z1287⟩,⟨(R Z2342 u110 110),Z6719,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3238 63),(R Z7351 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5009 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R Z5806 u102 102),Z1482,Z1482⟩,⟨(R u49 Z2549 49),(R Z6861 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3436,(R (R Z7662 u44 44) u108 108),Z3436,Z3436⟩⟩,⟨⟨Z714,Z5181,Z714,Z714⟩,⟨Z1787,Z6098,Z1787,Z1787⟩,⟨(R u63 Z2808 63),(R (R (R Z7029 u44 44) u108 108) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3670,Z7816,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4254 u22 22) u86 86),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5405 u22 22) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z6551 u44 44) u108 108),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3099,(R (R Z7225 u82 82) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4870 u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1305,Z5648,Z1305,Z1305⟩,⟨(R Z2370 u42 42),Z6745,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3260 127),(R (R (R Z7479 u44 44) u108 108) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5074 u22 22) u86 86) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1507,Z5857,Z1507,Z1507⟩,⟨(R u113 Z2633 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,Z7694,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5321 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1815,(R Z6162 u118 118),Z1815,Z1815⟩,⟨Z2860,(R Z7052 u82 82),Z2860,Z2860⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1828,(R Z6182 u82 82),Z1828,Z1828⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7077 u44 44) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1023,(R (R Z5410 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2083,(R Z6563 u118 118),Z2083,Z2083⟩,⟨(R Z3118 u108 108),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u88 Z385 88),Z4877,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1312,(R Z5663 u102 102),Z1312,Z1312⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6753 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z7574 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z594,(R (R (R Z5079 u22 22) u86 86) u102 102),Z594,Z594⟩,⟨Z1519,Z5867,Z1519,Z1519⟩,⟨Z2647,(R Z6909 u82 82),Z2647,Z2647⟩,⟨Z3521,Z7702,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z35,Z3795,Z35,Z35⟩,⟨(R u15 Z765 15),(R (R Z5348 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1892,(R (R Z6226 u82 82) u118 118),Z1892,Z1892⟩,⟨(R u113 Z2953 113),(R (R Z7123 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4406 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R (R Z5510 u90 90) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6615 u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3164 127),(R Z7256 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4942 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z5747 u96 96),Z1390,Z1390⟩,⟨(R u49 Z2510 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,Z7604,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z630 15),(R Z5118 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5991,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2689 84),Z6974,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3593,(R (R Z7743 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3842,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1932,Z6411,Z1932,Z1932⟩,⟨Z3002,(R Z7148 u110 110),Z3002,Z3002⟩⟩,⟨⟨Z275,Z4749,Z275,Z275⟩,⟨Z1238,(R (R Z5540 u90 90) u96 96),Z1238,Z1238⟩,⟨(R Z2240 u108 108),(R (R Z6686 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3216,(R Z7291 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u106 Z492 106),(R Z4975 u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1430,Z5782,Z1430,Z1430⟩,⟨(R u113 Z2536 113),Z6840,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,Z7642,Z3378,Z3378⟩⟩,⟨⟨Z691,(R Z5157 u102 102),Z691,Z691⟩,⟨(R Z1734 u42 42),Z6042,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2756,(R Z6999 u118 118),Z2756,Z2756⟩,⟨Z3641,(R (R (R Z7789 u44 44) u108 108) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨(R u84 Z949 84),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2029,(R Z6486 u118 118),Z2029,Z2029⟩,⟨(R u127 Z3062 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4797 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1294,(R (R Z5599 u96 96) u102 102),Z1294,Z1294⟩,⟨Z2350,(R (R Z6726 u44 44) u108 108),Z2350,Z2350⟩,⟨(R u127 Z3249 127),(R (R Z7391 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5024 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R Z5811 u102 102),Z1493,Z1493⟩,⟨(R u113 Z2575 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R (R (R Z7678 u44 44) u108 108) u110 110),Z3460,Z3460⟩⟩,⟨⟨(R Z722 u110 110),Z5187,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1797,Z6119,Z1797,Z1797⟩,⟨(R u127 Z2834 127),Z7035,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,(R (R (R Z7843 u44 44) u108 108) u110 110),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1848,(R Z6198 u82 82),Z1848,Z1848⟩,⟨Z2912,Z7098,Z2912,Z2912⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4282 u22 22) u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1048 u22 22),(R (R Z5414 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2107 u42 42),(R (R Z6582 u44 44) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3122 u108 108),(R Z7240 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u104 Z392 104),Z4893,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1364,(R (R Z5708 u96 96) u102 102),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6761 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z7580,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z605,(R (R Z5084 u22 22) u86 86),Z605,Z605⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5871,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2664,(R (R Z6915 u82 82) u118 118),Z2664,Z2664⟩,⟨Z3540,Z7711,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,Z6311,Z1911,Z1911⟩,⟨Z2965,Z7127,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z239 65),(R Z4534 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),(R Z5519 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6655 u44 44) u108 108),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3177,(R (R (R Z7267 u44 44) u82 82) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4948 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,(R Z5753 u102 102),Z1395,Z1395⟩,⟨(R u49 Z2518 49),Z6819,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3322,(R (R (R Z7623 u44 44) u108 108) u110 110),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z647 79),(R Z5142 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z6007,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2693 84),(R Z6980 u118 118),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3614,(R (R (R Z7759 u44 44) u108 108) u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R (R Z5372 u22 22) u86 86) u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1942,(R (R Z6430 u44 44) u108 108),Z1942,Z1942⟩,⟨(R Z3013 u90 90),(R (R Z7164 u44 44) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4764,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1260,(R Z5547 u90 90),Z1260,Z1260⟩,⟨Z2301,(R (R Z6695 u110 110) u118 118),Z2301,Z2301⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z7327 u44 44) u108 108),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4982 u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1452,(R Z5792 u102 102),Z1452,Z1452⟩,⟨(R u49 Z2542 49),Z6845,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z7648 u110 110),Z3395,Z3395⟩⟩,⟨⟨Z697,(R Z5162 u102 102),Z697,Z697⟩,⟨(R u106 Z1752 106),Z6070,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2774,(R (R Z7011 u44 44) u108 108),Z2774,Z2774⟩,⟨Z3649,(R (R (R Z7808 u44 44) u108 108) u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3911 u22 22) u86 86),Z159,Z159⟩,⟨Z960,(R (R Z5391 u22 22) u86 86),Z960,Z960⟩,⟨(R u104 Z2064 104),(R Z6519 u110 110),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3086,(R Z7199 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4817 u90 90) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,(R Z5607 u96 96),Z1298,Z1298⟩,⟨Z2357,Z6730,Z2357,Z2357⟩,⟨(R u127 Z3253 127),(R (R Z7429 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5028 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,(R Z5815 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2598 49),Z6882,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R (R Z7683 u110 110) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z729 15),Z5192,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1801,Z6139,Z1801,Z1801⟩,⟨(R u127 Z2846 127),(R Z7041 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3701,(R (R Z7847 u44 44) u108 108),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1857 104),(R Z6211 u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2929 49),Z7104,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4298 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1069,(R (R Z5420 u90 90) u96 96),Z1069,Z1069⟩,⟨(R u106 Z2113 106),Z6590,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3128 63),(R (R Z7246 u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4912 u102 102),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1370,(R (R Z5719 u96 96) u102 102),Z1370,Z1370⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6777 u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3274 63),Z7587,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z615 u108 108),(R Z5093 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),Z5954,(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R Z2673 u20 20),(R Z6928 u110 110),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3557,(R (R (R Z7725 u44 44) u108 108) u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z791 79),(R (R Z5359 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1918 u102 102),(R (R Z6332 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2980,(R Z7133 u110 110),Z2980,Z2980⟩⟩,⟨⟨Z251,(R Z4619 u102 102),Z251,Z251⟩,⟨(R u88 Z1165 88),(R Z5531 u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2214 u44 44),(R (R (R Z6674 u44 44) u108 108) u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3195,(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),Z3195,Z3195⟩⟩,⟨⟨Z459,(R Z4952 u90 90),Z459,Z459⟩,⟨Z1401,(R Z5758 u102 102),Z1401,Z1401⟩,⟨(R u113 Z2526 113),(R Z6827 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R (R Z7628 u110 110) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z658 79),(R Z5146 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6015 u110 110),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z6989,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,(R Z7763 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z917,(R (R Z5377 u22 22) u86 86),Z917,Z917⟩,⟨(R Z1999 u40 40),Z6438,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3037 63),(R Z7170 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z300,(R (R (R Z4788 u22 22) u86 86) u96 96),Z300,Z300⟩,⟨(R Z1283 u90 90),(R (R Z5554 u90 90) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2338,(R Z6710 u118 118),Z2338,Z2338⟩,⟨(R u63 Z3234 63),Z7343,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5002 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1479,(R Z5803 u102 102),Z1479,Z1479⟩,⟨(R u49 Z2546 49),(R Z6854 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R (R Z7655 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z708,Z5178,Z708,Z708⟩,⟨Z1765,(R Z6087 u110 110),Z1765,Z1765⟩,⟨(R Z2778 u22 22),(R (R Z7022 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3663,(R Z7812 u110 110),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4106,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5396 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2074 104),Z6539,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z3095 u44 44),(R (R (R Z7222 u44 44) u82 82) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z349,(R Z4857 u96 96),Z349,Z349⟩,⟨Z1302,(R Z5623 u102 102),Z1302,Z1302⟩,⟨Z2364,Z6739,Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R (R Z7448 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z579,Z5053,Z579,Z579⟩,⟨Z1503,Z5825,Z1503,Z1503⟩,⟨(R u113 Z2623 113),Z6889,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3495,Z7689,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5317 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1812,(R Z6154 u110 110),Z1812,Z1812⟩,⟨(R u127 Z2852 127),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3719,(R Z7852 u118 118),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R (R (R Z5341 u22 22) u86 86) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,(R (R Z6218 u82 82) u110 110),Z1871,Z1871⟩,⟨(R u113 Z2943 113),(R (R Z7113 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4308 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),Z5465,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u106 Z2170 106),Z6607,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3153 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4937 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z5723 u96 96) u102 102),Z1382,Z1382⟩,⟨(R (R Z2479 u40 40) u44 44),Z6790,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3295 127),(R Z7595 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5110 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2683 84),Z6970,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3578,(R Z7729 u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5363 u22 22) u86 86) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z6346,Z1923,Z1923⟩,⟨(R Z2990 u42 42),(R (R Z7140 u44 44) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z265,Z4738,Z265,Z265⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5536 u90 90) u96 96),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2235,(R (R Z6679 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3199,(R (R Z7287 u82 82) u110 110),Z3199,Z3199⟩⟩,⟨⟨(R Z483 u42 42),Z4965,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1410,Z5764,Z1410,Z1410⟩,⟨(R u113 Z2530 113),(R Z6835 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,Z7633,Z3357,Z3357⟩⟩,⟨⟨Z671,Z5151,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6026,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),Z6993,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R Z7768 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z939 u20 20),(R (R Z5381 u22 22) u86 86),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z2006 104),(R (R Z6473 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3051 127),(R Z7175 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4793 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1289,(R Z5562 u90 90),Z1289,Z1289⟩,⟨(R Z2343 u110 110),Z6720,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3241 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z5010 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1483,(R Z5807 u102 102),Z1483,Z1483⟩,⟨(R u49 Z2550 49),(R (R Z6869 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,(R Z7663 u110 110),Z3437,Z3437⟩⟩,⟨⟨Z718,Z5182,Z718,Z718⟩,⟨Z1788,(R Z6102 u82 82),Z1788,Z1788⟩,⟨(R u63 Z2811 63),(R (R Z7030 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3680,(R Z7817 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R Z4258 u22 22) u86 86) u90 90),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z5406 u22 22) u86 86),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z6552 u44 44) u108 108),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3101,(R Z7226 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4871 u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1306,Z5650,Z1306,Z1306⟩,⟨(R Z2371 u42 42),Z6747,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3261 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5075 u22 22) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,Z5858,Z1510,Z1510⟩,⟨(R u113 Z2634 113),Z6898,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3501,(R Z7695 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5323 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R Z6163 u118 118),Z1817,Z1817⟩,⟨Z2870,Z7055,Z2870,Z2870⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3747,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z747 79),(R (R (R Z5328 u22 22) u86 86) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1834,(R Z6190 u82 82),Z1834,Z1834⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7079,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z4271 u22 22) u86 86) u96 96),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1038,(R (R Z5411 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2099,Z6566,Z2099,Z2099⟩,⟨Z3119,(R (R Z7234 u82 82) u110 110),Z3119,Z3119⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4889,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1314,Z5671,Z1314,Z1314⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6754 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),Z7575,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z599,(R (R Z5080 u22 22) u86 86),Z599,Z599⟩,⟨(R Z1525 u22 22),Z5868,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2652,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2652,Z2652⟩,⟨Z3524,(R (R Z7707 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3797,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R (R Z5349 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1893,(R (R Z6274 u44 44) u108 108),Z1893,Z1893⟩,⟨(R u113 Z2955 113),(R Z7124 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4470 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1154 u24 24),(R (R Z5512 u90 90) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6622 u118 118),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3165 127),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R Z5750 u96 96),Z1392,Z1392⟩,⟨(R u49 Z2511 49),Z6815,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R (R Z7607 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),Z5125,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),Z5994,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2690,(R (R Z6977 u44 44) u108 108),Z2690,Z2690⟩,⟨Z3595,(R Z7744 u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3847,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1933,Z6414,Z1933,Z1933⟩,⟨(R u106 Z3003 106),Z7149,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z284,(R (R Z4752 u22 22) u86 86),Z284,Z284⟩,⟨Z1239,(R (R Z5541 u90 90) u96 96),Z1239,Z1239⟩,⟨Z2241,(R (R Z6687 u44 44) u108 108),Z2241,Z2241⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R Z7292 u82 82) u118 118),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z496,(R Z4976 u90 90),Z496,Z496⟩,⟨(R u84 Z1440 84),Z5784,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2538 113),Z6842,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3380,Z7643,Z3380,Z3380⟩⟩,⟨⟨Z692,(R Z5159 u102 102),Z692,Z692⟩,⟨Z1735,Z6050,Z1735,Z1735⟩,⟨Z2761,Z7000,Z2761,Z2761⟩,⟨Z3642,(R (R Z7790 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u84 Z950 84),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2061 104),Z6495,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3063 127),(R Z7187 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4798 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1295,(R Z5604 u96 96),Z1295,Z1295⟩,⟨Z2351,(R Z6727 u110 110),Z2351,Z2351⟩,⟨(R u127 Z3250 127),Z7396,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5025 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,(R Z5812 u102 102),Z1494,Z1494⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6878 u110 110),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3462,(R (R Z7679 u44 44) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R Z723 u110 110),Z5188,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1798,Z6126,Z1798,Z1798⟩,⟨(R u127 Z2837 127),(R Z7036 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3688,(R (R (R (R Z7844 u44 44) u108 108) u110 110) u118 118),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R (R (R Z5332 u22 22) u86 86) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1850 104),(R Z6202 u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u49 Z2920 49),Z7099,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z189,(R (R Z4290 u22 22) u86 86),Z189,Z189⟩,⟨Z1063,(R (R Z5415 u22 22) u86 86),Z1063,Z1063⟩,⟨(R Z2108 u42 42),(R (R Z6583 u44 44) u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3123 u108 108),(R (R (R Z7243 u44 44) u82 82) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4905 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1366,(R Z5713 u96 96),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6762 u82 82) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),(R (R Z7583 u44 44) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z612,(R (R Z5085 u22 22) u86 86),Z612,Z612⟩,⟨(R (R Z1549 u90 90) u96 96),Z5872,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2670 u20 20),Z6919,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3542,(R (R Z7718 u44 44) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R (R Z5353 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,Z6314,Z1912,Z1912⟩,⟨Z2966,Z7128,Z2966,Z2966⟩⟩,⟨⟨Z244,(R Z4538 u96 96),Z244,Z244⟩,⟨(R u88 Z1159 88),(R Z5520 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R Z6656 u44 44) u108 108),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨Z3182,(R (R Z7268 u82 82) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4949 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1397,(R Z5755 u102 102),Z1397,Z1397⟩,⟨(R u49 Z2522 49),Z6820,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3324,(R (R Z7624 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z648 79),(R Z5143 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),(R (R Z6010 u44 44) u108 108),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2694,Z6982,Z2694,Z2694⟩,⟨Z3615,(R (R Z7760 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5373 u22 22) u86 86) u102 102),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1943,(R (R Z6431 u44 44) u108 108),Z1943,Z1943⟩,⟨Z3018,(R (R (R Z7165 u44 44) u108 108) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4784 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1273,(R Z5550 u90 90),Z1273,Z1273⟩,⟨Z2316,(R Z6702 u118 118),Z2316,Z2316⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z7330 u118 118),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R Z506 u90 90),Z4987,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1470,(R Z5794 u102 102),Z1470,Z1470⟩,⟨(R u49 Z2543 49),(R Z6846 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,Z7649,Z3397,Z3397⟩⟩,⟨⟨Z702,(R Z5163 u102 102),Z702,Z702⟩,⟨(R u106 Z1753 106),(R (R Z6082 u44 44) u108 108),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2775 u22 22),(R Z7012 u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3651,(R (R Z7809 u44 44) u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z3986 u22 22) u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,(R (R Z5393 u22 22) u86 86),Z969,Z969⟩,⟨(R u104 Z2065 104),Z6523,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z3092 u44 44),(R Z7215 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4822 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1299,(R Z5608 u102 102),Z1299,Z1299⟩,⟨Z2358,(R Z6731 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3254 127),Z7436,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z562,Z5030,Z562,Z562⟩,⟨Z1499,(R Z5816 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2610 49),(R Z6884 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R Z7684 u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5313 u22 22) u86 86) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1808,(R (R Z6150 u44 44) u108 108),Z1808,Z1808⟩,⟨(R u127 Z2847 127),(R Z7042 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3703,(R (R (R Z7848 u44 44) u108 108) u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R (R (R Z5337 u22 22) u86 86) u90 90),Z758,Z758⟩,⟨Z1860,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1860,Z1860⟩,⟨(R u49 Z2930 49),(R Z7105 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4299 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1070 u86 86),(R Z5445 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2115 106),Z6591,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3140 63),(R Z7247 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4917,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1371,(R (R Z5720 u96 96) u102 102),Z1371,Z1371⟩,⟨(R (R Z2476 u40 40) u44 44),Z6783,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3291 127),Z7588,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z5102 u90 90),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1553,Z5955,Z1553,Z1553⟩,⟨Z2678,Z6960,Z2678,Z2678⟩,⟨Z3566,(R (R Z7726 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z793 79),(R (R Z5360 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1919 u102 102),(R Z6334 u110 110),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2986 u42 42),Z7134,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z256,Z4733,Z256,Z256⟩,⟨Z1181,(R (R Z5532 u90 90) u96 96),Z1181,Z1181⟩,⟨Z2229,(R (R (R Z6675 u44 44) u108 108) u110 110),Z2229,Z2229⟩,⟨Z3196,(R (R (R Z7284 u44 44) u82 82) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z460,(R Z4955 u96 96),Z460,Z460⟩,⟨Z1404,(R Z5759 u102 102),Z1404,Z1404⟩,⟨(R u113 Z2527 113),Z6829,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z7629 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),(R Z5147 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6018,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6990 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,(R (R Z7764 u110 110) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,(R (R Z5378 u22 22) u86 86),Z934,Z934⟩,⟨(R Z2001 u40 40),(R Z6442 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3045 127),Z7171,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4789 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1285 u90 90),(R (R Z5555 u90 90) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2339,Z6713,Z2339,Z2339⟩,⟨(R u63 Z3235 63),(R (R Z7348 u44 44) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5003 u96 96) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1480,(R Z5804 u102 102),Z1480,Z1480⟩,⟨(R u49 Z2547 49),(R (R Z6858 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,Z7657,Z3418,Z3418⟩⟩,⟨⟨Z709,Z5179,Z709,Z709⟩,⟨Z1770,Z6090,Z1770,Z1770⟩,⟨(R Z2779 u22 22),(R (R (R Z7027 u44 44) u108 108) u110 110),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3665,(R (R Z7813 u110 110) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4126 u22 22) u86 86),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1004 84),(R (R Z5403 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2076 104),Z6547,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z3096 u44 44),(R (R Z7223 u82 82) u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z353,(R Z4859 u102 102),Z353,Z353⟩,⟨Z1303,Z5643,Z1303,Z1303⟩,⟨Z2368,Z6740,Z2368,Z2368⟩,⟨(R u127 Z3258 127),Z7450,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z586,Z5055,Z586,Z586⟩,⟨Z1504,Z5827,Z1504,Z1504⟩,⟨(R u113 Z2624 113),Z6891,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3496,(R (R Z7692 u44 44) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1813,(R Z6155 u110 110),Z1813,Z1813⟩,⟨Z2855,(R Z7050 u82 82),Z2855,Z2855⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R (R Z5342 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1873,(R (R Z6219 u82 82) u110 110),Z1873,Z1873⟩,⟨(R u113 Z2946 113),(R Z7114 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4310 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1075,(R Z5477 u102 102),Z1075,Z1075⟩,⟨(R u106 Z2171 106),(R (R Z6610 u44 44) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3154 127),(R (R Z7253 u82 82) u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1383,(R (R Z5724 u96 96) u102 102),Z1383,Z1383⟩,⟨(R u104 Z2500 104),Z6807,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3296 127),Z7596,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z5111 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5970,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2684,Z6971,Z2684,Z2684⟩,⟨Z3579,(R (R Z7736 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,Z6402,Z1929,Z1929⟩,⟨Z2992,Z7142,Z2992,Z2992⟩⟩,⟨⟨(R Z268 u22 22),(R Z4740 u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5537 u90 90) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2236 u108 108),(R (R (R Z6682 u44 44) u108 108) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3200,(R (R (R Z7288 u82 82) u110 110) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R Z484 u42 42),(R Z4966 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1413,Z5774,Z1413,Z1413⟩,⟨(R u113 Z2531 113),Z6836,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R (R Z7638 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨Z688,Z5152,Z688,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z6996 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3635,(R (R Z7782 u44 44) u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5382 u22 22) u86 86) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2007 104),(R (R Z6474 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3056 127),(R Z7177 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4794 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1290,(R Z5577 u90 90),Z1290,Z1290⟩,⟨(R Z2344 u110 110),Z6721,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3244 63),(R Z7368 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z543 79),Z5017,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1490,(R Z5808 u102 102),Z1490,Z1490⟩,⟨(R u49 Z2551 49),(R (R (R Z6874 u44 44) u108 108) u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,Z7664,Z3452,Z3452⟩⟩,⟨⟨(R Z719 u110 110),Z5183,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1789,(R Z6103 u82 82),Z1789,Z1789⟩,⟨(R u63 Z2814 63),(R Z7031 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3682,(R (R (R Z7833 u44 44) u108 108) u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4262 u22 22) u86 86),Z176,Z176⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5407 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6555 u110 110),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z3108,(R Z7227 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4873 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1307,Z5652,Z1307,Z1307⟩,⟨(R Z2373 u42 42),(R Z6749 u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3263 127),Z7487,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5076 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1512,Z5863,Z1512,Z1512⟩,⟨(R u113 Z2635 113),(R Z6899 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,Z7696,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5324 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,Z6166,Z1818,Z1818⟩,⟨(R (R Z2882 u24 24) u40 40),Z7058,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31142 ok31142)
