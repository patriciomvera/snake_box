import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s24371 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156241842200) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 102258474074152) (lf 22542605918217) (lf 22542605918217)) (node (lf 138003542139083) (lf 666607514057605128) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 9002812839971183280166) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13422895236) (lf 1116999922454822970) (lf 13422895236) (lf 13422895236)) (node (lf 93091568025198314593337364) (lf 9297978767246163886132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8929278100447367282850) (lf 945830694041976840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 945857082320977976) (lf 3490065) (lf 3490065))) (node (node (lf 10182836929063844724740) (lf 109963377033232) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860061) (lf 138552290541646) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930667) (lf 81367887282196) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309885) (lf 1062977062656868440) (lf 3309885) (lf 3309885))) (node (node (lf 85837127663781805736280076) (lf 1116992771199516696) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13893198023) (lf 801731999512805414) (lf 13893198023) (lf 13893198023)) (node (lf 9298276040563618513076) (lf 909820588183601188) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3408241))) (node (node (node (lf 1335435) (lf 981891931620196380) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 12482723880) (lf 12550758539) (lf 12550758539)) (node (lf 12839492374438441861148) (lf 945830694041714696) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1139548161054703836) (lf 91265371242534) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 13624500363) (lf 117658683834454) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 963869283820683316) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892455) (lf 9003074032256896827400) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 909828285704781880) (lf 3408159) (lf 3408159))) (node (node (lf 5838921751) (lf 113257214492688) (lf 5838921751) (lf 5838921751)) (node (lf 680003) (lf 9298276023513268551766) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 6567806583544469602324) (lf 16040911055) (lf 16040911055)) (lf 3195211)) (node (node (lf 221199) (lf 917528) (lf 221199) (lf 221199)) (node (lf 12470404365078690807826) (lf 6375899196) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9150697582724241866934) (lf 101160975794212) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3506553))) (node (node (node (lf 9463472261) (lf 117658683621416) (lf 9463472261) (lf 9463472261)) (node (lf 102816619602099) (lf 1008926169741606952) (lf 102816619602099) (lf 102816619602099)) (node (lf 1843423) (lf 6789167505832317108232) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 909820588183748650) (lf 2105473) (lf 2105473))) (node (node (lf 5301985295) (lf 98959536357392) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 8265123229802647207990) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076870068535266164902) (lf 76971719819276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522857) (lf 127550328700988) (lf 3522857) (lf 3522857))) (node (node (lf 84628054252200188107210772) (lf 85769423388696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 98531217821735768159698950) (lf 1062924286098661384) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577896691) (lf 81368424349716) (lf 16577896691) (lf 16577896691)) (lf 3211609)) (node (node (lf 6509830173) (lf 810733698323644444) (lf 6509830173) (lf 6509830173)) (node (lf 16376365204) (lf 909835982755938374) (lf 16376365204) (lf 16376365204)) (node (lf 141303956283577) (lf 115454224400420) (lf 141303956283577) (lf 141303956283577)) (lf 89620666875920))) (node (node (node (lf 13355835527) (lf 98966986162228) (lf 13355835527) (lf 13355835527)) (node (lf 33538661834773) (lf 136352864600110) (lf 33538661834773) (lf 33538661834773)) (node (lf 942183) (lf 7305739390291907379208) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 891810587452407858) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 123151745089552) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 14631370842) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449976939) (lf 8707691942095406694412) (lf 7449976939) (lf 7449976939)) (node (lf 3326259) (lf 108857557303364) (lf 3326259) (lf 3326259))) (node (node (lf 12550627475) (lf 117653515911192) (lf 12550627475) (lf 12550627475)) (node (lf 58829979639883) (lf 909808494965243924) (lf 58829979639883) (lf 58829979639883)) (node (lf 13724918087124272316468) (lf 765703198936973348) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3490145)) (node (node (lf 55528894308389) (lf 9150404801462079504412) (lf 55528894308389) (lf 55528894308389)) (node (lf 66526963769369) (lf 1062964968028889170) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599003) (lf 127550328864804) (lf 16980599003) (lf 16980599003)) (lf 10939072536)))) (node (node (node (node (lf 155659) (lf 7516741656) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 138546786975784) (lf 57727112241161) (lf 57727112241161)) (node (lf 138003407790235) (lf 666607515668217864) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 8117396146029278461990) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2885787659) (lf 14631329882) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025301) (lf 837768494254080052) (lf 134702591025301) (lf 134702591025301)) (node (lf 7047258181) (lf 1098953083654275080) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 1062950674377441336) (lf 3293461) (lf 3293461))) (node (node (lf 12147925139) (lf 1135007169977434128) (lf 12147925139) (lf 12147925139)) (node (lf 1423205656064114716) (lf 123159932829786) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1639378441600868458) (lf 945837291111481364) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3178821)) (node (node (lf 88521223348365) (lf 102262098051096) (lf 88521223348365) (lf 88521223348365)) (node (lf 13893165199) (lf 93464864194602) (lf 13893165199) (lf 13893165199)) (node (lf 7986896951) (lf 97860561813540) (lf 7986896951) (lf 7986896951)) (lf 3506545))) (node (node (node (lf 7158066364012550996100) (lf 89620667564060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1941675) (lf 117661166649384) (lf 1941675) (lf 1941675)) (node (lf 16980353243) (lf 1062924286098178056) (lf 16980353243) (lf 16980353243)) (node (lf 1056831) (lf 1098969576328691750) (lf 1056831) (lf 1056831))) (node (node (lf 15944059559941) (lf 119857707090010) (lf 15944059559941) (lf 15944059559941)) (node (lf 135802102669479) (lf 9298167918430513791028) (lf 135802102669479) (lf 135802102669479)) (node (lf 7449927751) (lf 666609714691473420) (lf 7449927751) (lf 7449927751)) (node (lf 3522847) (lf 1044936275599753272) (lf 3522847) (lf 3522847))) (node (node (lf 14429642887) (lf 119854284357648) (lf 14429642887) (lf 14429642887)) (node (lf 178127595151426) (lf 1135043453861691504) (lf 178127595151426) (lf 178127595151426)) (node (lf 13577380161132323242088) (lf 801722102096216084) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3359055)) (node (node (lf 86441664369572614215221262) (lf 117655261069336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 16309215443) (lf 129749620613180) (lf 16309215443) (lf 16309215443)) (node (lf 66528306077753) (lf 1098979471933243428) (lf 66528306077753) (lf 66528306077753)) (lf 3391869))) (node (node (node (lf 1105927) (lf 10939662376) (lf 1105927) (lf 1105927)) (node (lf 102816619585683) (lf 1135030259721961512) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843297) (lf 9002776794681489833992) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 1044928579018194986) (lf 8658034801) (lf 8658034801))) (node (node (lf 9346855575561) (lf 117653515730960) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279119897) (lf 9298276005921082507318) (lf 66524279119897) (lf 66524279119897)) (node (lf 13282196226605860044900) (lf 747674507984289804) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 1044946171204288572) (lf 3309867) (lf 3309867))) (node (node (lf 1269787) (lf 100059182333976) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 76972189777932) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577880275) (lf 1062930883168141332) (lf 16577880275) (lf 16577880275)) (lf 3359067)) (node (node (lf 1319069) (lf 85769423487004) (lf 1319069) (lf 1319069)) (node (lf 65426915254343) (lf 1044943972181205062) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445854497302812360888) (lf 129749620391972) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 102265520603152))) (node (node (node (lf 7305658333200028598407) (lf 13087719478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412501) (lf 15033172014) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925349) (lf 8560117987306438590472) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 1044932977064706098) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 13422149648) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 16913072252) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7181262891) (lf 1098955282677465100) (lf 7181262891) (lf 7181262891)) (node (lf 3473719) (lf 1044946171204288580) (lf 3473719) (lf 3473719))) (node (node (lf 14698373275) (lf 109963242799128) (lf 14698373275) (lf 14698373275)) (node (lf 12175328513094792527882) (lf 1062930883168428052) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712114419) (lf 91264028819492) (lf 16712114419) (lf 16712114419)) (lf 3195235)) (node (node (lf 88255274414891845003001860) (lf 963880281889751068) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1549304248486510616) (lf 1062970465587028060) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846250203) (lf 1098999263142838308) (lf 16846250203) (lf 16846250203)) (lf 100066497314840)))) (node (node (node (node (lf 1204357) (lf 138549404860440) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 12080021544) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224371956933029609626) (lf 9002677715489687502856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 91264028999718) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9597722763) (lf 16644595832) (lf 9597722763) (lf 9597722763)) (node (lf 134152566751380) (lf 113261777895476) (lf 134152566751380) (lf 134152566751380)) (node (lf 7315693605) (lf 9002920909869565952008) (lf 7315693605) (lf 7315693605)) (node (lf 3473689) (lf 945857082321043512) (lf 3473689) (lf 3473689))) (node (node (lf 810733704834072708) (lf 13422690320) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 136354475212896) (lf 516151) (lf 516151)) (node (lf 16980484325) (lf 1062930883167944724) (lf 16980484325) (lf 16980484325)) (lf 3293509)) (node (node (lf 720662262378037388) (lf 123158724870168) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15034073288) (lf 97862910771250) (lf 15034073288) (lf 15034073288)) (node (lf 16712130791) (lf 990889780730806308) (lf 16712130791) (lf 16712130791)) (lf 3277173))) (node (node (node (lf 2483101701) (lf 98966985670696) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852390) (lf 14362001448) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101304989) (lf 6789149491433807593480) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 9003001991155533185062) (lf 2105595) (lf 2105595))) (node (node (lf 1206980094371930116) (lf 123156241973344) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1107986675685277846) (lf 1117002670965456950) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16577798375) (lf 765688905285795852) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 8707854095871248138296) (lf 3260709) (lf 3260709))) (node (node (lf 48930482233365) (lf 138546787516432) (lf 48930482233365) (lf 48930482233365)) (node (lf 1459221259480481796) (lf 828737102455177224) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1657395039200706664) (lf 8707664924895688933396) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3195219)) (node (node (lf 1269911) (lf 1135026961187029016) (lf 1269911) (lf 1269911)) (node (lf 16443482323) (lf 111057050353732) (lf 16443482323) (lf 16443482323)) (node (lf 113643749955258445950943320) (lf 115454224334884) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 3359103))) (node (node (node (lf 4764852231) (lf 1597486) (lf 4764852231) (lf 4764852231)) (node (lf 8929061900174174208146) (lf 837768490630152238) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12987084341976450695200) (lf 7453286321284087955464) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 8560118010396182773810) (lf 17249050849) (lf 17249050849))) (node (node (lf 1224996691971784712) (lf 85764591550480) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 16711622839) (lf 12483166266) (lf 16711622839) (lf 16711622839)) (node (lf 136904835899593) (lf 765688907030675468) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440943) (lf 127550328864828) (lf 3440943) (lf 3440943))) (node (node (lf 3959644179) (lf 123151745089560) (lf 3959644179) (lf 3959644179)) (node (lf 8486430125394151096454) (lf 76972190007308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16309182643) (lf 990873288056537108) (lf 16309182643) (lf 16309182643)) (lf 3244381)) (node (node (lf 303139) (lf 900818891990007836) (lf 303139) (lf 303139)) (node (lf 1108007568553951430) (lf 111057050468426) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410180968632) (lf 1062958370958917668) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 119857706909712))) (node (node (node (lf 13745036271621) (lf 107214598438966) (lf 13745036271621) (lf 13745036271621)) (node (lf 31339638464533) (lf 1008923970718318638) (lf 31339638464533) (lf 31339638464533)) (node (lf 1925351) (lf 891787497708158984) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 945853784188928050) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 837768490630152208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260044443) (lf 1135024767264325718) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906726059) (lf 1044912086343778316) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 127550328864836) (lf 3391803) (lf 3391803))) (node (node (lf 51131384569883) (lf 1008905279020367896) (lf 51131384569883) (lf 51131384569883)) (node (lf 1053962173398212802) (lf 6375899172) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980582645) (lf 990883183660941348) (lf 16980582645) (lf 16980582645)) (lf 3211625)) (node (node (lf 88859811120682653817520134) (lf 119857237147676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51133398212635) (lf 5460866824533992112136) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 6567806593440074252326) (lf 2072701) (lf 2072701)) (lf 286744)))) (node (node (node (node (lf 1204359) (lf 819744752848519196) (lf 1204359) (lf 1204359)) (node (lf 32438747488267) (lf 12214255656) (lf 32438747488267) (lf 32438747488267)) (node (lf 53332555816989) (lf 828737101985251336) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 1044926379994873894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11476787339) (lf 1117005970372755534) (lf 11476787339) (lf 11476787339)) (node (lf 93694038668630720082395158) (lf 12080513076) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15906709733) (lf 1098953083654438920) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 1062950674377506872) (lf 3473693) (lf 3473693))) (node (node (lf 3691192343) (lf 15033171984) (lf 3691192343) (lf 3691192343)) (node (lf 17181376672) (lf 138555109113976) (lf 17181376672) (lf 17181376672)) (node (lf 7584210991) (lf 747678906030800916) (lf 7584210991) (lf 7584210991)) (lf 3260743)) (node (node (lf 990879889489035404) (lf 13825064984) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1728595) (lf 101161445589048) (lf 1728595) (lf 1728595)) (node (lf 16577880247) (lf 101159096746020) (lf 16577880247) (lf 16577880247)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 327715) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 16643981352) (lf 32439284441139) (lf 32439284441139)) (node (lf 794719) (lf 8117315064743311228936) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 828755793951522858) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 1135030264486920288) (lf 1171471) (lf 1171471)) (node (lf 31339772813353) (lf 12214730806) (lf 31339772813353) (lf 31339772813353)) (node (lf 16040911015) (lf 76970377641996) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 9003074058645175894072) (lf 3227943) (lf 3227943))) (node (node (lf 48930482233353) (lf 10469212184) (lf 48930482233353) (lf 48930482233353)) (node (lf 12027736550504854511682) (lf 945830694914506760) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852679219) (lf 8117396136133673811988) (lf 7852679219) (lf 7852679219)) (lf 3359063)) (node (node (lf 999887088542466190) (lf 136347495825432) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 16376365266) (lf 120952655151172) (lf 16376365266) (lf 16376365266)) (node (lf 136905775554793) (lf 129749620326436) (lf 136905775554793) (lf 136905775554793)) (lf 3506559))) (node (node (node (lf 10134560903) (lf 819754099167117364) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579237) (lf 1135006070465789998) (lf 31339638579237) (lf 31339638579237)) (node (lf 1153045214564941984) (lf 8707664918298619166728) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105569) (lf 990889780730888242) (lf 2105569) (lf 2105569))) (node (node (lf 5570207763) (lf 98959536488464) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 9150566947541339553850) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117020816129425608) (lf 828739301277106188) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162419) (lf 1062977062656868412) (lf 3162419) (lf 3162419))) (node (node (lf 10537361555) (lf 100059182383128) (lf 10537361555) (lf 10537361555)) (node (lf 128106595147913) (lf 1098955282677751820) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727597867109) (lf 990873288056700948) (lf 68727597867109) (lf 68727597867109)) (lf 3375457)) (node (node (lf 1368227) (lf 8264952078723155656732) (lf 1368227) (lf 1368227)) (node (lf 9076798001593970114710) (lf 1098989367538212938) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 115454627168292) (lf 8389615675) (lf 8389615675)) (lf 13087146000))) (node (node (node (lf 9740061028098481635332) (lf 12483584058) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 64325524299813) (lf 100067638165556) (lf 64325524299813) (lf 64325524299813)) (node (lf 1990891) (lf 990866690986704904) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 9003074055346641010738) (lf 3326221) (lf 3326221))) (node (node (lf 15944596496389) (lf 963869282075574288) (lf 15944596496389) (lf 15944596496389)) (node (lf 137451504222362) (lf 119860592590926) (lf 137451504222362) (lf 137451504222362)) (node (lf 16846250155) (lf 747678904554389524) (lf 16846250155) (lf 16846250155)) (node (lf 3522875) (lf 1062977062656868420) (lf 3522875) (lf 3522875))) (node (node (lf 51129237020685) (lf 12214255640) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478159274122) (lf 120952655151140) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549861) (lf 801734195516096548) (lf 16980549861) (lf 16980549861)) (lf 3260781)) (node (node (lf 126455045701766) (lf 138548935098396) (lf 126455045701766) (lf 126455045701766)) (node (lf 104576584825608357357895706) (lf 630578718649188360) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492573) (lf 801731997163995174) (lf 70926889492573) (lf 70926889492573)) (lf 113262784528408))))) (node (node (node (node (node (lf 90117) (lf 123158389325848) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 13422149672) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510733373595) (lf 6124985639985762959368) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 828753594928267302) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1138699) (lf 1638595) (lf 1138699) (lf 1138699)) (node (lf 101716973740181) (lf 900822192135553076) (lf 101716973740181) (lf 101716973740181)) (node (lf 1876069) (lf 990866690986770440) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 101160975827000) (lf 3522833) (lf 3522833))) (node (node (lf 10182836931262867980292) (lf 12214255632) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570810909) (lf 123159664394326) (lf 68723570810909) (lf 68723570810909)) (node (lf 68727060930661) (lf 81368424153108) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326269) (lf 9003056064037875679324) (lf 3326269) (lf 3326269))) (node (node (lf 86322065875085) (lf 1135007169977434136) (lf 86322065875085) (lf 86322065875085)) (node (lf 16040714443) (lf 91265841004582) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 93464394285092) (lf 2023543) (lf 2023543)) (lf 3441009))) (node (node (node (lf 1597579) (lf 1008895937198424092) (lf 1597579) (lf 1597579)) (node (lf 15772115115) (lf 981886979388424232) (lf 15772115115) (lf 15772115115)) (node (lf 1567320846489067548) (lf 74772696563720) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1153060609204256988) (lf 990883183661187110) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 7453250302387237781643) (lf 1117010366271782998) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957911) (lf 9298122882434240004148) (lf 101717107957911) (lf 101717107957911)) (node (lf 7449944167) (lf 666609713080860684) (lf 7449944167) (lf 7449944167)) (node (lf 3440927) (lf 945857082723811384) (lf 3440927) (lf 3440927))) (node (node (lf 12282159251) (lf 1008923970718318608) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 1117015860944175200) (lf 1630403) (lf 1630403)) (node (lf 131407344877774) (lf 6789167512429386874900) (lf 131407344877774) (lf 131407344877774)) (lf 3260747)) (node (node (lf 778267) (lf 16643981336) (lf 778267) (lf 778267)) (node (lf 12470512451469747699730) (lf 111057050353724) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2039929) (lf 990893079265738788) (lf 2039929) (lf 2039929)) (lf 3187075))) (node (node (node (lf 10000343173) (lf 119857706909736) (lf 10000343173) (lf 10000343173)) (node (lf 133602945179827) (lf 1135026961187029032) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827035) (lf 765686707470549000) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 1044928579018129450) (lf 8658067577) (lf 8658067577))) (node (node (lf 13892706443) (lf 100059182202896) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136281) (lf 9150593966940080570422) (lf 66524279136281) (lf 66524279136281)) (node (lf 1908841) (lf 990868890009763852) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 129749620391996) (lf 3162411) (lf 3162411))) (node (node (lf 84628054252196339615170568) (lf 1116978477548142616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 118211393167559) (lf 1098953083654496264) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846332147) (lf 909808493555843092) (lf 16846332147) (lf 16846332147)) (lf 3277145)) (node (node (lf 2214797329) (lf 10469310492) (lf 2214797329) (lf 2214797329)) (node (lf 1761367) (lf 945864779774967878) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 5906137124) (lf 136905641238713) (lf 136905641238713)) (lf 10939072528))) (node (node (node (lf 11208417415) (lf 837769597188259894) (lf 11208417415) (lf 11208417415)) (node (lf 64325524299827) (lf 13825065006) (lf 64325524299827) (lf 64325524299827)) (node (lf 942187) (lf 7748461248061741924360) (lf 942187) (lf 942187)) (node (lf 3260675) (lf 909824986230325298) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 136347495235600) (lf 12013707411) (lf 12013707411)) (node (lf 67623924949035) (lf 15034024032) (lf 67623924949035) (lf 67623924949035)) (node (lf 8255283307) (lf 76970377838604) (lf 8255283307) (lf 8255283307)) (node (lf 3375413) (lf 990900775847247940) (lf 3375413) (lf 3375413))) (node (node (lf 14698111123) (lf 123151745138712) (lf 14698111123) (lf 14698111123)) (node (lf 50033081278475) (lf 945837291984273428) (lf 50033081278475) (lf 50033081278475)) (node (lf 13724936101522781798452) (lf 801731996492808228) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3514795)) (node (node (lf 10773132748219717271556) (lf 102265050841116) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1549304248956297302) (lf 120952655151192) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980598971) (lf 129749620555812) (lf 16980598971) (lf 16980598971)) (lf 13086605336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087146008) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 819754091852234792) (lf 31338833158153) (lf 31338833158153)) (node (lf 9224371956933029675210) (lf 666607516205088776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245805) (lf 8560118003799113007142) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5033271307) (lf 15033720928) (lf 5033271307) (lf 5033271307)) (node (lf 101167217918100) (lf 13423247412) (lf 101167217918100) (lf 101167217918100)) (node (lf 7047258149) (lf 9002902895471056437256) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 1098979471933276216) (lf 3326229) (lf 3326229))) (node (node (lf 10537312389) (lf 12482723856) (lf 10537312389) (lf 10537312389)) (node (lf 11658900734477227950108) (lf 136354072559706) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1639378441399517284) (lf 81369766330388) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195205)) (node (node (lf 121506840682645) (lf 1135009369000722456) (lf 121506840682645) (lf 121506840682645)) (node (lf 16040714383) (lf 93464864260138) (lf 16040714383) (lf 16040714383)) (node (lf 7986798647) (lf 97861098684452) (lf 7986798647) (lf 7986798647)) (lf 3539313))) (node (node (node (lf 1089541) (lf 1116982328255512604) (lf 1089541) (lf 1089541)) (node (lf 1941645) (lf 123158724870184) (lf 1941645) (lf 1941645)) (node (lf 14832853149) (lf 1098953083654012936) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 1044926379995103270) (lf 974959) (lf 974959))) (node (node (lf 1206973497100812292) (lf 1117012565295038554) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 135802102669463) (lf 1135006070466281524) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986798663) (lf 666609715228344332) (lf 7986798663) (lf 7986798663)) (node (lf 3178789) (lf 1062950674377670712) (lf 3178789) (lf 3178789))) (node (node (lf 14429905047) (lf 1117015860944044048) (lf 14429905047) (lf 14429905047)) (node (lf 178125514752004) (lf 630578720997998600) (lf 178125514752004) (lf 178125514752004)) (node (lf 1657386792662171752) (lf 7305712375291212873748) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3408207)) (node (node (lf 1319067) (lf 1117010363385823256) (lf 1319067) (lf 1319067)) (node (lf 14430134419) (lf 134148203733052) (lf 14430134419) (lf 14430134419)) (node (lf 66528305946681) (lf 4563894308) (lf 66528305946681) (lf 66528305946681)) (lf 3416479))) (node (node (node (lf 1543577607) (lf 13087146024) (lf 1543577607) (lf 1543577607)) (node (lf 6863008549520194945170) (lf 138546787516456) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12987084341976450695256) (lf 6789203534629336137736) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034785) (lf 828760191998033970) (lf 8658034785) (lf 8658034785))) (node (node (lf 18143082815497) (lf 123151744958480) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279021593) (lf 113262180548666) (lf 66524279021593) (lf 66524279021593)) (node (lf 13282160193960349040680) (lf 747674508521160716) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326251) (lf 1098989367538040892) (lf 3326251) (lf 3326251))) (node (node (lf 1946378259) (lf 13422100504) (lf 1946378259) (lf 1946378259)) (node (lf 118210990497927) (lf 76972189843468) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577880243) (lf 1098959680723976212) (lf 16577880243) (lf 16577880243)) (lf 3391835)) (node (node (lf 15100813469) (lf 1134992876326158364) (lf 15100813469) (lf 15100813469)) (node (lf 47834326425623) (lf 1062958370959122502) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284664) (lf 134148203773988) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1335312))) (node (node (node (lf 1122313) (lf 1008906383028650038) (lf 1122313) (lf 1122313)) (node (lf 33538930286629) (lf 917550) (lf 33538930286629) (lf 33538930286629)) (node (lf 1990885) (lf 8707691939896383438856) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1062947375842623538) (lf 3326211) (lf 3326211))) (node (node (lf 12013756563) (lf 376848) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 981897981886939214) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040960235) (lf 945832893065232396) (lf 16040960235) (lf 16040960235)) (node (lf 3506487) (lf 115454627168324) (lf 3506487) (lf 3506487))) (node (node (lf 8043618171440365453450) (lf 12080021528) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328519691862294538) (lf 101159298072612) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980549875) (lf 909818389160312868) (lf 16980549875) (lf 16980549875)) (lf 3228003)) (node (node (lf 10773348927598900822020) (lf 1008916278163537948) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1549304248956297240) (lf 1062977062656868447) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846250171) (lf 1062977062656868388) (lf 16846250171) (lf 16846250171)) (lf 107214597963800)))) (node (node (node (node (lf 1335429) (lf 85764591607836) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378440712) (lf 1008905279020367912) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 9224371956382669815962) (lf 747672307484622856) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 909818389160493094) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10403029131) (lf 16913031292) (lf 10403029131) (lf 10403029131)) (node (lf 134152768102548) (lf 117659824472116) (lf 134152768102548) (lf 134152768102548)) (node (lf 7852564549) (lf 945830694444744712) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 101160975892536) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 13825064976) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 138553498501216) (lf 516143) (lf 516143)) (node (lf 138554371817700) (lf 1098959680723779604) (lf 138554371817700) (lf 138554371817700)) (lf 3342661)) (node (node (lf 990879889489084564) (lf 13422690328) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1687752) (lf 1098976173398417458) (lf 1687752) (lf 1687752)) (node (lf 16712130775) (lf 1044932977064558628) (lf 16712130775) (lf 16712130775)) (lf 3309941))) (node (node (node (lf 4630585349) (lf 98960543219752) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594852366) (lf 14630469672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 139103322218653) (lf 747672308961034248) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 8707908129171172032550) (lf 2105591) (lf 2105591))) (node (node (lf 10537246859) (lf 1117015863829921888) (lf 10537246859) (lf 10537246859)) (node (lf 1107986675685179542) (lf 113261912113206) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15638257863) (lf 801717702841630732) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 9003002001051137835064) (lf 3309861) (lf 3309861))) (node (node (lf 31337759285257) (lf 1135043453861691408) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630279) (lf 828737104602660872) (lf 1630279) (lf 1630279)) (node (lf 1990771) (lf 9002812830075578630164) (lf 1990771) (lf 1990771)) (lf 3277139)) (node (node (lf 1269903) (lf 123152819290136) (lf 1269903) (lf 1269903)) (node (lf 14832787605) (lf 115455096930372) (lf 14832787605) (lf 14832787605)) (node (lf 113643749955258445950943288) (lf 5906071588) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 3383707))) (node (node (node (lf 4765048839) (lf 123158389325870) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 12080021550) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12987084341976450662432) (lf 7748434226463977652232) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105597) (lf 9002839868166017318962) (lf 2105597) (lf 2105597))) (node (node (lf 1224996691971768328) (lf 810733698323546128) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 16711622837) (lf 136351925076026) (lf 16711622837) (lf 16711622837)) (node (lf 1117020816129425608) (lf 801717703512834060) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457327) (lf 134148203937852) (lf 3457327) (lf 3457327))) (node (node (lf 6107127827) (lf 136347495235608) (lf 6107127827) (lf 6107127827)) (node (lf 8486466157489704943750) (lf 990868890211549196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224480056519836713138) (lf 1044916484390289428) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3277149)) (node (node (lf 319523) (lf 98966515908636) (lf 319523) (lf 319523)) (node (lf 999917328870719638) (lf 990902975072010314) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 1098987168514752548) (lf 2056315) (lf 2056315)) (lf 123156241842192))) (node (node (node (lf 22541129293829) (lf 1116992774085738550) (lf 22541129293829) (lf 22541129293829)) (node (lf 64325255864357) (lf 1117010363385823278) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990887) (lf 909801896486076424) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 1098976173398622258) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 109963242799120) (lf 1220629) (lf 1220629)) (node (lf 102816283967642) (lf 1117015866312949856) (lf 102816283967642) (lf 102816283967642)) (node (lf 16040943819) (lf 990868890010189836) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 129749620555844) (lf 3440955) (lf 3440955))) (node (node (lf 18143888187405) (lf 98963563118616) (lf 18143888187405) (lf 18143888187405)) (node (lf 981897982089117834) (lf 108858027065380) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104933028021) (lf 1044926379994693668) (lf 139104933028021) (lf 139104933028021)) (lf 3342697)) (node (node (lf 127005875298439) (lf 123155772080156) (lf 127005875298439) (lf 127005875298439)) (node (lf 67626072694859) (lf 630578717038575624) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084845) (lf 765703200144965670) (lf 68727732084845) (lf 68727732084845)) (lf 1335320)))) (node (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 1008906378532012072) (lf 58827831894059) (lf 58827831894059)) (node (lf 68725718605853) (lf 74770817515528) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975724) (lf 1098969576328626214) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 13624270987) (lf 981902377450422358) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 136351522422836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443580645) (lf 8560280116893024223240) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 1098979471933341752) (lf 3490077) (lf 3490077))) (node (node (lf 5838675991) (lf 917520) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 1008923971792142422) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 747678906567671828) (lf 7449927727) (lf 7449927727)) (lf 3293511)) (node (node (lf 270359) (lf 14362001432) (lf 270359) (lf 270359)) (node (lf 63228026216531) (lf 101161445654584) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781975) (lf 101159633616932) (lf 16577781975) (lf 16577781975)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 1335336) (lf 2483200005) (lf 2483200005)) (node (lf 92484965266054652776169490) (lf 16912449576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 778331) (lf 8560036922513145774088) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 828755794488393770) (lf 2023663) (lf 2023663))) (node (node (lf 1140973575) (lf 136350381572208) (lf 1140973575) (lf 1140973575)) (node (lf 31339772813337) (lf 136351656640566) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577781959) (lf 891789696731217932) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 108856349327420) (lf 3309863) (lf 3309863))) (node (node (lf 48932092846089) (lf 963856087935844376) (lf 48932092846089) (lf 48932092846089)) (node (lf 12027664488512300269574) (lf 74773166751752) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986896947) (lf 8560117993903508357140) (lf 7986896947) (lf 7986896947)) (lf 3424599)) (node (node (lf 1318945) (lf 138546787516440) (lf 1318945) (lf 1318945)) (node (lf 14765670548) (lf 127550328922180) (lf 14765670548) (lf 14765670548)) (node (lf 136905775554745) (lf 134148203708452) (lf 136905775554745) (lf 136905775554745)) (lf 3539327))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (node (lf 31339638579221) (lf 12214255662) (lf 31339638579221) (lf 31339638579221)) (node (lf 876645) (lf 9002812823478508863496) (lf 876645) (lf 876645)) (node (lf 3162371) (lf 1044932977064640562) (lf 3162371) (lf 3162371))) (node (node (lf 5570256915) (lf 102258474024976) (lf 5570256915) (lf 5570256915)) (node (lf 67624059232307) (lf 9298167921729048674362) (lf 67624059232307) (lf 67624059232307)) (node (lf 136355080093896) (lf 828739301813977100) (lf 136355080093896) (lf 136355080093896)) (node (lf 3227955) (lf 1099005860212703292) (lf 3227955) (lf 3227955))) (node (node (lf 10537361547) (lf 13422149656) (lf 10537361547) (lf 10537361547)) (node (lf 15638012041) (lf 81370236092436) (lf 15638012041) (lf 15638012041)) (node (lf 68727597867061) (lf 1098959680724205588) (lf 68727597867061) (lf 68727597867061)) (lf 3408225)) (node (node (lf 1400995) (lf 810733702350274588) (lf 1400995) (lf 1400995)) (node (lf 66526963769431) (lf 115455096979538) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 1044950569250865188) (lf 8255135803) (lf 8255135803)) (lf 136350381572112))) (node (node (node (lf 9195012228) (lf 1008908582051905594) (lf 9195012228) (lf 9195012228)) (node (lf 64325524299797) (lf 8043600170231632674868) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925283) (lf 1044909887320457224) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 101159633649720) (lf 3375377) (lf 3375377))) (node (node (lf 29139004497941) (lf 1008905279020367888) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126002723126591642) (lf 123159127523406) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15772246187) (lf 765693303332306964) (lf 15772246187) (lf 15772246187)) (node (lf 3178813) (lf 1099005860212703300) (lf 3178813) (lf 3178813))) (node (node (lf 51131384569877) (lf 963870381587218456) (lf 51131384569877) (lf 51131384569877)) (node (lf 1695823) (lf 127550328922148) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 93462515236900) (lf 139104664461493) (lf 139104664461493)) (lf 3342701)) (node (node (lf 1035927981061849222) (lf 9298167905236374257692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510733439179) (lf 630578719186059272) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 801731997700866086) (lf 68727329366109) (lf 68727329366109)) (lf 117658683621400))))) (node (node (node (node (node (lf 155653) (lf 7516479512) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 376872) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410684874907) (lf 6567707497755597504520) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 828753595465138214) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1006739467) (lf 13826023502) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025331) (lf 102266661453876) (lf 134702591025331) (lf 134702591025331)) (node (lf 7315726437) (lf 1044909887320522760) (lf 7315726437) (lf 7315726437)) (node (lf 3227925) (lf 990893079265771576) (lf 3227925) (lf 3227925))) (node (node (lf 10182836931263069331460) (lf 100063074762768) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1423171021246464028) (lf 14362214486) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 13429788193594314408036) (lf 891794094777729044) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 9003074085033454960744) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 12482723864) (lf 121506572230805) (lf 121506572230805)) (node (lf 13893197967) (lf 990883183862710310) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 1044928579017981988) (lf 8121147479) (lf 8121147479)) (lf 3457393))) (node (node (node (lf 1335443) (lf 1008892084880957468) (lf 1335443) (lf 1335443)) (node (lf 1053944578863022218) (lf 102262098051112) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101305051) (lf 990866690986508296) (lf 15101305051) (lf 15101305051)) (node (lf 1056879) (lf 1044926379994939430) (lf 1056879) (lf 1056879))) (node (node (lf 1155085) (lf 1135024764781297750) (lf 1155085) (lf 1155085)) (node (lf 135802102669491) (lf 8265123228703135580212) (lf 135802102669491) (lf 135802102669491)) (node (lf 7047274567) (lf 6567707499954620760076) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 8707809059874974351416) (lf 3473695) (lf 3473695))) (node (node (lf 14429642899) (lf 117655261069328) (lf 14429642899) (lf 14429642899)) (node (lf 1663171) (lf 1135030259722092640) (lf 1663171) (lf 1663171)) (node (lf 62129856946281) (lf 6789203541226405904404) (lf 62129856946281) (lf 62129856946281)) (lf 3293515)) (node (node (lf 188431) (lf 16912449560) (lf 188431) (lf 188431)) (node (lf 12470512453668770955282) (lf 120952655151164) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528440295513) (lf 1044936275599491108) (lf 66528440295513) (lf 66528440295513)) (lf 3219847))) (node (node (node (lf 10000375941) (lf 123156241842216) (lf 10000375941) (lf 10000375941)) (node (lf 102816485367955) (lf 123152819290152) (lf 102816485367955) (lf 102816485367955)) (node (lf 1827031) (lf 765686708007419912) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 1098971775351881770) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892706439) (lf 13421969424) (lf 13892706439) (lf 13892706439)) (node (lf 31339638497305) (lf 9298167919530025418806) (lf 31339638497305) (lf 31339638497305)) (node (lf 62129454243881) (lf 1044912086343516172) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244331) (lf 134148203774012) (lf 3244331) (lf 3244331))) (node (node (lf 84628054252200188107210760) (lf 1134992876326060056) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 127007486189767) (lf 666609717040283660) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443662547) (lf 81369766526996) (lf 16443662547) (lf 16443662547)) (lf 3293529)) (node (node (lf 6509830169) (lf 981870486713860124) (lf 6509830169) (lf 6509830169)) (node (lf 48934106587207) (lf 108858027212870) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 120952453627940) (lf 141303956185273) (lf 141303956185273)) (lf 98966985670672))) (node (node (node (lf 13355901063) (lf 12215148598) (lf 13355901063) (lf 13355901063)) (node (lf 29140480991253) (lf 14362001454) (lf 29140480991253) (lf 29140480991253)) (node (lf 106994141370981130044981282) (lf 828737104132898824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 945853783786160178) (lf 3285391) (lf 3285391))) (node (node (lf 14161191059) (lf 138546786926608) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665770) (lf 1638512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7315742795) (lf 76971720015884) (lf 7315742795) (lf 7315742795)) (node (lf 3359031) (lf 945866977925742660) (lf 3359031) (lf 3359031))) (node (node (lf 12550627467) (lf 136347495284760) (lf 12550627467) (lf 12550627467)) (node (lf 12175328519692063694914) (lf 81370236518420) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13724936103172250566708) (lf 828753594659684388) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3539297)) (node (node (lf 10773348927599102173218) (lf 8264979100320919928860) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1549291054346977304) (lf 129749620613208) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16846315739) (lf 134148203937828) (lf 16846315739) (lf 16846315739)) (lf 98966985670680)))) (node (node (node (node (lf 1106053) (lf 136350381572120) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 837768490630152232) (lf 57728185999397) (lf 57728185999397)) (node (lf 8191345281055680184474) (lf 8117233999950018412552) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 8707691956389057855526) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 2885902347) (lf 15033983072) (lf 2885902347) (lf 2885902347)) (node (lf 134152768102578) (lf 109963243290676) (lf 134152768102578) (lf 134152768102578)) (node (lf 7852630117) (lf 909801897425715208) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 891813885987291192) (lf 3375385) (lf 3375385))) (node (node (lf 12147990677) (lf 102262098051088) (lf 12147990677) (lf 12147990677)) (node (lf 1423205656064065564) (lf 138553095848026) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1639378441600868452) (lf 990873288056274964) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3227973)) (node (node (lf 121506840682637) (lf 1638424) (lf 121506840682637) (lf 121506840682637)) (node (lf 8781650092016033906830) (lf 1098971775352168490) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 891810587452260388) (lf 7986667575) (lf 7986667575)) (lf 3539315))) (node (node (node (lf 872488965) (lf 1135014318951071772) (lf 872488965) (lf 872488965)) (node (lf 15839084684) (lf 138551887888424) (lf 15839084684) (lf 15839084684)) (node (lf 139103053766813) (lf 6272640657369000624136) (lf 139103053766813) (lf 139103053766813)) (node (lf 909375) (lf 1098969576328855590) (lf 909375) (lf 909375))) (node (node (lf 1206980094371930122) (lf 1117012567442522202) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 828762948696850582) (lf 102266795671606) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6912794663) (lf 666609716570521612) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 1098979471933505592) (lf 3195173) (lf 3195173))) (node (node (lf 963870385950048390) (lf 1135030259721961488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1459221259480481796) (lf 666607518017028104) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1657395039200723052) (lf 801722103438393364) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3490127)) (node (node (lf 1319063) (lf 1135024762163740696) (lf 1319063) (lf 1319063)) (node (lf 16309248211) (lf 134148203995196) (lf 16309248211) (lf 16309248211)) (node (lf 70926621024345) (lf 108856349261860) (lf 70926621024345) (lf 70926621024345)) (lf 3506557))) (node (node (node (lf 2617319431) (lf 136350381572136) (lf 2617319431) (lf 2617319431)) (node (lf 8929061901273753084066) (lf 1135043453861691432) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12986944728738600517664) (lf 801715504489578504) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8657969249) (lf 828760192534904882) (lf 8657969249) (lf 8657969249))) (node (node (lf 1224988445433233416) (lf 136347495104528) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12416639157) (lf 119859250413626) (lf 12416639157) (lf 12416639157)) (node (lf 13282196222757368004648) (lf 8560036924712169029644) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359023) (lf 1044950569250865212) (lf 3359023) (lf 3359023))) (node (node (lf 3959660571) (lf 327704) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 891789698409218060) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846315731) (lf 945837291111743508) (lf 16846315731) (lf 16846315731)) (lf 3490139)) (node (node (lf 1843361) (lf 10469359644) (lf 1843361) (lf 1843361)) (node (lf 103367511432038939215151126) (lf 1098987168514957382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121531563521933496) (lf 108857557303332) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1597456))) (node (node (node (lf 13745036271623) (lf 1008913531129298998) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538930286613) (lf 16643981358) (lf 33538930286613) (lf 33538930286613)) (node (lf 1876163) (lf 9002839845076273135624) (lf 1876163) (lf 1876163)) (node (lf 3457287) (lf 1098976173398458418) (lf 3457287) (lf 3457287))) (node (node (lf 14161240211) (lf 136347495284752) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 1008923977697722454) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846266603) (lf 76971720081420) (lf 16846266603) (lf 16846266603)) (node (lf 3522871) (lf 1062964968028782660) (lf 3522871) (lf 3522871))) (node (node (lf 1286173) (lf 963869282075574296) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 101161445556260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443662517) (lf 945847186716147748) (lf 16443662517) (lf 16443662517)) (lf 3309923)) (node (node (lf 30239724216359) (lf 113260167282716) (lf 30239724216359) (lf 30239724216359)) (node (lf 1794139) (lf 1099005860212703327) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 1099005860212703268) (lf 16846119099) (lf 16846119099)) (lf 102265520603160)))) (node (node (node (node (lf 1597573) (lf 89620666974236) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378424328) (lf 98963563118632) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1810525) (lf 765686706262540296) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 91265371176998) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11476770955) (lf 963883583041880142) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 119858847760436) (lf 1499191) (lf 1499191)) (node (lf 7852564517) (lf 9002956938666584981512) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 990893079265837112) (lf 3375389) (lf 3375389))) (node (node (lf 1677910035) (lf 14362001424) (lf 1677910035) (lf 1677910035)) (node (lf 1515681) (lf 16643981424) (lf 1515681) (lf 1515681)) (node (lf 1957999) (lf 6567788569145960087572) (lf 1957999) (lf 1957999)) (lf 3162439)) (node (node (lf 990879889489084556) (lf 136352864600088) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1835214) (lf 1098976173398679602) (lf 1835214) (lf 1835214)) (node (lf 16712130743) (lf 1062947375842476068) (lf 16712130743) (lf 16712130743)) (lf 3342709))) (node (node (node (lf 1409392645) (lf 100066497314856) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594819598) (lf 15033172008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16980353181) (lf 747672309497905160) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 9003056034351061729318) (lf 2105583) (lf 2105583))) (node (node (lf 10537246853) (lf 1117015865977405536) (lf 10537246853) (lf 10537246853)) (node (lf 1107986125593821334) (lf 117659958689846) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15638257831) (lf 828739301008506892) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 8707908139066776682552) (lf 3326245) (lf 3326245))) (node (node (lf 48929945329673) (lf 810733698323546136) (lf 48929945329673) (lf 48929945329673)) (node (lf 56630687948871) (lf 74773166587912) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986913395) (lf 828743699323617300) (lf 7986913395) (lf 7986913395)) (lf 3293523)) (node (node (lf 1826971) (lf 1117015860944044056) (lf 1826971) (lf 1826971)) (node (lf 16443400341) (lf 5906137151) (lf 16443400341) (lf 16443400341)) (node (lf 113643749955258445950812216) (lf 120952453562404) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 3441023))) (node (node (node (lf 79187223900077411688054791) (lf 13087146030) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1482805) (lf 927840484519739438) (lf 1482805) (lf 1482805)) (node (lf 17248821469) (lf 801715506368626696) (lf 17248821469) (lf 17248821469)) (node (lf 17249018081) (lf 97861098766386) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 10469212176) (lf 1204243) (lf 1204243)) (node (lf 136351858475188) (lf 138550948364346) (lf 136351858475188) (lf 136351858475188)) (node (lf 136355080093924) (lf 801717704049704972) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506479) (lf 1044956066809086012) (lf 3506479) (lf 3506479))) (node (node (lf 3959644171) (lf 138546786926616) (lf 3959644171) (lf 3959644171)) (node (lf 15638012103) (lf 1044912086343999500) (lf 15638012103) (lf 15638012103)) (node (lf 2007157) (lf 1062930883168206868) (lf 2007157) (lf 2007157)) (lf 3342685)) (node (node (lf 352291) (lf 7896017197248293535772) (lf 352291) (lf 352291)) (node (lf 1108007568553951382) (lf 1044946171204460618) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615731) (lf 111056580591652) (lf 8389615731) (lf 8389615731)) (lf 123158389325840))) (node (node (node (lf 22541666230281) (lf 1116999922186387510) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325255864341) (lf 1117015860944044078) (lf 64325255864341) (lf 64325255864341)) (node (lf 1892547) (lf 945830694041911304) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 9003001997752602951730) (lf 3244301) (lf 3244301))) (node (node (lf 15944596496403) (lf 12080021520) (lf 15944596496403) (lf 15944596496403)) (node (lf 137451504287914) (lf 1135030264822464608) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040943787) (lf 1044912086343942156) (lf 16040943787) (lf 16040943787)) (node (lf 3473723) (lf 134148203937860) (lf 3473723) (lf 3473723))) (node (node (lf 33537319477269) (lf 1135006070465789976) (lf 33537319477269) (lf 33537319477269)) (node (lf 1053955576127045770) (lf 115455096930340) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712114405) (lf 1062940778772611108) (lf 16712114405) (lf 16712114405)) (lf 3178861)) (node (node (lf 100066766635142) (lf 10469900316) (lf 100066766635142) (lf 100066766635142)) (node (lf 50033349713947) (lf 6124949611188743929864) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 765703200681836582) (lf 68727732019261) (lf 68727732019261)) (lf 548888)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 1116992771199516712) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 68725987057693) (lf 74771354386440) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975708) (lf 909818389160558630) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11476885643) (lf 1008923975214694486) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 138550545711156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443613413) (lf 8707908112678497615880) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 891813887195267128) (lf 3522845) (lf 3522845))) (node (node (lf 3691175955) (lf 16643981328) (lf 3691175955) (lf 3691175955)) (node (lf 581699) (lf 9298167937122211463254) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 8560036929110215540756) (lf 7449731119) (lf 7449731119)) (lf 3342663)) (node (node (lf 270351) (lf 14630469656) (lf 270351) (lf 270351)) (node (lf 50033618214931) (lf 101160975851576) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577781943) (lf 891813885987192868) (lf 16577781943) (lf 16577781943)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 548904) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 1008923970718318632) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778327) (lf 8707610875103090622472) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 828755795830571050) (lf 1958111) (lf 1958111))) (node (node (lf 3154255887) (lf 138549404860528) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136309) (lf 138550679928886) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577781927) (lf 909804095509135372) (lf 16577781927) (lf 16577781927)) (node (lf 3375401) (lf 115454224400444) (lf 3375401) (lf 3375401))) (node (node (lf 84626873552489231146975240) (lf 981870486713761816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12027736546106338197510) (lf 990866691188293640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7718199347) (lf 8707691946493453205524) (lf 7718199347) (lf 7718199347)) (lf 3490135)) (node (node (lf 2214830105) (lf 1135043453861691416) (lf 2214830105) (lf 2214830105)) (node (lf 134155184259220) (lf 129749620613188) (lf 134155184259220) (lf 134155184259220)) (node (lf 136905775456441) (lf 108856349327396) (lf 136905775456441) (lf 136905775456441)) (lf 10938941456))) (node (node (node (lf 13355786375) (lf 981883685752750132) (lf 13355786375) (lf 13355786375)) (node (lf 64325255864371) (lf 12482723886) (lf 64325255864371) (lf 64325255864371)) (node (lf 942181) (lf 828737102253850632) (lf 942181) (lf 942181)) (node (lf 3187075) (lf 1062947375842558002) (lf 3187075) (lf 3187075))) (node (node (lf 5570453523) (lf 13422100496) (lf 5570453523) (lf 5570453523)) (node (lf 33539064422427) (lf 1116994970223247418) (lf 33539064422427) (lf 33539064422427)) (node (lf 136355080077512) (lf 828739303156154380) (lf 136355080077512) (lf 136355080077512)) (node (lf 3277107) (lf 1099008059235991612) (lf 3277107) (lf 3277107))) (node (node (lf 12550643867) (lf 376856) (lf 12550643867) (lf 12550643867)) (node (lf 127556839325832) (lf 81370236354580) (lf 127556839325832) (lf 127556839325832)) (node (lf 13724936103172250681444) (lf 9003056024455457079316) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3440993)) (node (node (lf 1466531) (lf 100066027552796) (lf 1466531) (lf 1466531)) (node (lf 53332287348761) (lf 990907373118521426) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599027) (lf 1062964968028782628) (lf 16980599027) (lf 16980599027)) (lf 138549404860432))) (node (node (node (lf 109960357789828) (lf 1008913531397734458) (lf 109960357789828) (lf 109960357789828)) (node (lf 64324987297813) (lf 8264961099116549947444) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990851) (lf 1062924286098374664) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 891813885987225656) (lf 3440913) (lf 3440913))) (node (node (lf 10182728842672787832836) (lf 98963563118608) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064504349) (lf 13825343566) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224444023324234301610) (lf 801722100888141844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244349) (lf 1099008059235991620) (lf 3244349) (lf 3244349))) (node (node (lf 51131384569869) (lf 1008906378532012056) (lf 51131384569869) (lf 51131384569869)) (node (lf 12322920488879339945998) (lf 129749620613156) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980549813) (lf 93463052107812) (lf 16980549813) (lf 16980549813)) (lf 3285391)) (node (node (lf 1035927981061849222) (lf 1116978477548830748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 138003542139091) (lf 8117197971152999383048) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 7453286337776762372134) (lf 68727329366077) (lf 68727329366077)) (lf 119857706909720))))) (node (node (node (node (node (lf 90119) (lf 10939662360) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 113254932529192) (lf 57728185999399) (lf 57728185999399)) (node (lf 138003407855771) (lf 6789068426640514777096) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 828753596807315494) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1812045835) (lf 14362894422) (lf 1812045835) (lf 1812045835)) (node (lf 134702322573461) (lf 8264979113515059462196) (lf 134702322573461) (lf 134702322573461)) (node (lf 7852597349) (lf 1062924286098440200) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 1044936275599523896) (lf 3277077) (lf 3277077))) (node (node (lf 10537312403) (lf 1116992771199516688) (lf 10537312403) (lf 10537312403)) (node (lf 1423205656064114740) (lf 136353804124246) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1639371844329750628) (lf 909808493555646484) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3547567)) (node (node (lf 121506572230797) (lf 1008908577555300376) (lf 121506572230797) (lf 121506572230797)) (node (lf 16040714439) (lf 1098969576328912934) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 828760191729549348) (lf 8121147447) (lf 8121147447)) (lf 3482023))) (node (node (node (lf 1597587) (lf 1008913529384468508) (lf 1597587) (lf 1597587)) (node (lf 1400973) (lf 1638440) (lf 1400973) (lf 1400973)) (node (lf 123709890977949) (lf 1044909887320260616) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056863) (lf 1062940778772856870) (lf 1056863) (lf 1056863))) (node (node (lf 15944059559947) (lf 1008926176385433690) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107859607) (lf 1008905280094470196) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047274535) (lf 6789068428839538032652) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 990893079266000952) (lf 3490079) (lf 3490079))) (node (node (lf 12282159239) (lf 1117010363385823248) (lf 12282159239) (lf 12282159239)) (node (lf 1728707) (lf 9298276029010826690656) (lf 1728707) (lf 1728707)) (node (lf 70926084186217) (lf 801722101559345172) (lf 70926084186217) (lf 70926084186217)) (lf 3342667)) (node (node (lf 778263) (lf 1008923970718318616) (lf 778263) (lf 778263)) (node (lf 14698602707) (lf 127550328660028) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077785) (lf 1062950674377408548) (lf 66528306077785) (lf 66528306077785)) (lf 3375485))) (node (node (node (lf 81373256810629) (lf 123158389325864) (lf 81373256810629) (lf 81373256810629)) (node (lf 133603213615283) (lf 1117015860944044072) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827023) (lf 8560054936911655288840) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 93464394498090) (lf 8658067553) (lf 8658067553))) (node (node (lf 113259295359110) (lf 196624) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279119913) (lf 1116992771199991862) (lf 66524279119913) (lf 66524279119913)) (node (lf 66528037642281) (lf 1062926485121433612) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260715) (lf 1044943972181000252) (lf 3260715) (lf 3260715))) (node (node (lf 84628054252200188107194376) (lf 98959536488472) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 113812943986823) (lf 76972189581324) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443662515) (lf 1044916484390223892) (lf 16443662515) (lf 16443662515)) (lf 3342681)) (node (node (lf 6509830161) (lf 1008892084880736284) (lf 6509830161) (lf 6509830161)) (node (lf 65426915254355) (lf 990900776048754758) (lf 65426915254355) (lf 65426915254355)) (node (lf 1153058410315284712) (lf 127550328700964) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 100066497314832))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (node (lf 64324987412517) (lf 14630469678) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892581) (lf 8117396129536604045320) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 97862441009202) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 98959536537616) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 16644636792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315742763) (lf 1044912086343712780) (lf 7315742763) (lf 7315742763)) (node (lf 3424567) (lf 111056580591684) (lf 3424567) (lf 3424567))) (node (node (lf 14698111115) (lf 819754091852234776) (lf 14698111115) (lf 14698111115)) (node (lf 12175256455500754599946) (lf 990873288258060308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104933028083) (lf 91263491948580) (lf 139104933028083) (lf 139104933028083)) (lf 3162467)) (node (node (lf 10773348921001831055364) (lf 13423050780) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12691900407449987498008) (lf 1044956066809110620) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16846315707) (lf 1044956066809085988) (lf 16846315707) (lf 16846315707)) (lf 107214463729688)))) (node (node (node (node (lf 1138821) (lf 136352529055768) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 109963242799144) (lf 57727112224777) (lf 57727112224777)) (node (lf 9224371956933029675162) (lf 8559955857719852957704) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 9002839861568947552294) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5033517067) (lf 1597552) (lf 5033517067) (lf 5033517067)) (node (lf 1098979476296319124) (lf 1135017069340753972) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7315693637) (lf 8560199052099731406856) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 909828284765208632) (lf 3424537) (lf 3424537))) (node (node (lf 12147925125) (lf 1638416) (lf 12147925125) (lf 12147925125)) (node (lf 516155) (lf 15033303136) (lf 516155) (lf 516155)) (node (lf 16980484331) (lf 1044916484390027284) (lf 16980484331) (lf 16980484331)) (lf 3260741)) (node (node (lf 121506572181645) (lf 117661166649368) (lf 121506572181645) (lf 121506572181645)) (node (lf 15101190345) (lf 97860763222066) (lf 15101190345) (lf 15101190345)) (node (lf 16712130803) (lf 97862440861732) (lf 16712130803) (lf 16712130803)) (lf 3178869))) (node (node (node (lf 1409359877) (lf 98959536488483) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 13825065000) (lf 25841409253391) (lf 25841409253391)) (node (lf 16980386013) (lf 6567788562548890320904) (lf 16980386013) (lf 16980386013)) (node (lf 115457138689183988937637950) (lf 8560280133385698639910) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1206980094170578948) (lf 1135026965952036954) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1107986675685277862) (lf 13423263798) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16040927463) (lf 747674506507878412) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 8560280143281303289912) (lf 3227941) (lf 3227941))) (node (node (lf 48929945346069) (lf 136347495825424) (lf 48929945346069) (lf 48929945346069)) (node (lf 1459221259480481796) (lf 74773166325768) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1657395039200723048) (lf 8560090972305744085012) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3162451)) (node (node (lf 1319055) (lf 1008926169741606936) (lf 1319055) (lf 1319055)) (node (lf 8929206034056095482002) (lf 108858027065412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66527500640313) (lf 111055640952868) (lf 66527500640313) (lf 66527500640313)) (lf 3539325))) (node (node (node (lf 4764803079) (lf 1335342) (lf 4764803079) (lf 4764803079)) (node (lf 8929043885775664726162) (lf 819754091852234798) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 106390194929471084095537184) (lf 801715505026449416) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050873) (lf 8117396152626348228658) (lf 17249050873) (lf 17249050873))) (node (node (lf 1224996691971784716) (lf 138546786795536) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 136901614297269) (lf 123157785346106) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904835915977) (lf 9002758782482003574796) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408175) (lf 120952453791804) (lf 3408175) (lf 3408175))) (node (node (lf 6107144219) (lf 117653515862040) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489772093634) (lf 945832893937762316) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846315699) (lf 81369766592532) (lf 16846315699) (lf 16846315699)) (lf 3178845)) (node (node (lf 1335331) (lf 6715425576528734748700) (lf 1335331) (lf 1335331)) (node (lf 103367511432038939215052822) (lf 945866978798223434) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315186360) (lf 990900775847247908) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 117658683621392))) (node (node (node (lf 22541129293831) (lf 100066497790006) (lf 22541129293831) (lf 22541129293831)) (node (lf 64325524332597) (lf 16912449582) (lf 64325524332597) (lf 64325524332597)) (node (lf 1876131) (lf 74771354583048) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 9002902918560800620594) (lf 3211529) (lf 3211529))) (node (node (lf 14161436819) (lf 819754091852234768) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 1117010368754810966) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906726091) (lf 990868890010025996) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 120952453791812) (lf 3359035) (lf 3359035))) (node (node (lf 15944730714125) (lf 981883680853491736) (lf 15944730714125) (lf 15944730714125)) (node (lf 129207314800843) (lf 6375833636) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104933028069) (lf 91265370996772) (lf 139104933028069) (lf 139104933028069)) (lf 3342691)) (node (node (lf 25841275035655) (lf 117658213859356) (lf 25841275035655) (lf 25841275035655)) (node (lf 67626206978123) (lf 1099008059235991647) (lf 67626206978123) (lf 67626206978123)) (node (lf 9298289549712696230074) (lf 1099008059235991588) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 107214866432024)))) (node (node (node (node (lf 1138823) (lf 85766403588124) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1135006070465789992) (lf 1400875) (lf 1400875)) (node (lf 68725987057755) (lf 801715503818375176) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 990883183661121574) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13624254603) (lf 1008919579315667022) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258007) (lf 123157382692916) (lf 65424633258007) (lf 65424633258007)) (node (lf 6778560549) (lf 1044909887320686600) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 1044936275599589432) (lf 3391773) (lf 3391773))) (node (node (lf 1677910023) (lf 14630469648) (lf 1677910023) (lf 1677910023)) (node (lf 2105529) (lf 16912449648) (lf 2105529) (lf 2105529)) (node (lf 7584211023) (lf 6789149498030877360148) (lf 7584211023) (lf 7584211023)) (lf 3211591)) (node (node (lf 990878240020267148) (lf 138551887888408) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1835208) (lf 101159298105400) (lf 1835208) (lf 1835208)) (node (lf 16577880279) (lf 1098976173398310948) (lf 16577880279) (lf 16577880279)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 102265520603176) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 917544) (lf 1466419) (lf 1466419)) (node (lf 1135030266232520860) (lf 747672310840082440) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056439) (lf 9002812842170206535722) (lf 2056439) (lf 2056439))) (node (node (lf 85771370446980) (lf 1135030262339436640) (lf 85771370446980) (lf 85771370446980)) (node (lf 1515577) (lf 123157516910646) (lf 1515577) (lf 1515577)) (node (lf 16040911047) (lf 76969840771084) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 9003056044246666379320) (lf 3162407) (lf 3162407))) (node (node (lf 48932092846101) (lf 109961631989784) (lf 48932092846101) (lf 48932092846101)) (node (lf 47834057990151) (lf 909801897895477256) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852679251) (lf 828743699860488212) (lf 7852679251) (lf 7852679251)) (lf 3342675)) (node (node (lf 1237135) (lf 1135030259721961496) (lf 1237135) (lf 1237135)) (node (lf 16443482261) (lf 6376063044) (lf 16443482261) (lf 16443482261)) (node (lf 113643749955258445145505848) (lf 127550328635428) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 3473791))) (node (node (node (lf 9597689991) (lf 136352529055790) (lf 9597689991) (lf 9597689991)) (node (lf 33538930286643) (lf 98963563118638) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101304993) (lf 8560090965708674318344) (lf 15101304993) (lf 15101304993)) (node (lf 2105593) (lf 97862440943666) (lf 2105593) (lf 2105593))) (node (node (lf 3422724115) (lf 85769423388688) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 9298122885732774887482) (lf 1531963) (lf 1531963)) (node (lf 128108541542600) (lf 9002812825677532119052) (lf 128108541542600) (lf 128108541542600)) (node (lf 3522863) (lf 1098999263142838332) (lf 3522863) (lf 3522863))) (node (node (lf 6107389979) (lf 98959536537624) (lf 6107389979) (lf 6107389979)) (node (lf 13490512009) (lf 1062926485121916940) (lf 13490512009) (lf 13490512009)) (node (lf 68727329415221) (lf 1098959680724041748) (lf 68727329415221) (lf 68727329415221)) (lf 3318163)) (node (node (lf 417827) (lf 8043591149838238384156) (lf 417827) (lf 417827)) (node (lf 1108007568553853078) (lf 1062960569982378058) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 1044946171204288548) (lf 8389615707) (lf 8389615707)) (lf 10939662352))) (node (node (node (lf 9740061023700435124228) (lf 1135007172595253302) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538661720085) (lf 6863008549512073887796) (lf 33538661720085) (lf 33538661720085)) (node (lf 1892515) (lf 74772696760328) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 9003056040948131495986) (lf 3293453) (lf 3293453))) (node (node (lf 29139004465171) (lf 927840484519739408) (lf 29139004465171) (lf 29139004465171)) (node (lf 137451504287898) (lf 117661569302606) (lf 137451504287898) (lf 137451504287898)) (node (lf 16846250187) (lf 8560280119092047478796) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 1044956066809086020) (lf 3506491) (lf 3506491))) (node (node (lf 33537050976269) (lf 109963377033240) (lf 33537050976269) (lf 33537050976269)) (node (lf 1053962173196812426) (lf 6376063012) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712114357) (lf 1098969576328445988) (lf 16712114357) (lf 16712114357)) (lf 3244397)) (node (node (lf 126456052375714) (lf 136349911810076) (lf 126456052375714) (lf 126456052375714)) (node (lf 104576584825608357357961242) (lf 6789032397843495747592) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558077) (lf 8560054953404329705510) (lf 70926889558077) (lf 70926889558077)) (lf 1597464)))) (node (node (node (node (lf 1204363) (lf 963859940924637212) (lf 1204363) (lf 1204363)) (node (lf 10994736881380117200906) (lf 1135007169977434152) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1567320846489067610) (lf 909801896485879816) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153060609606910172) (lf 945847186716393510) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13624369291) (lf 1008923977362178134) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 8265105214304626065460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134156258181349) (lf 9003056017858387312648) (lf 134156258181349) (lf 134156258181349)) (node (lf 3359007) (lf 8707755016679445807160) (lf 3359007) (lf 3359007))) (node (node (lf 3691175943) (lf 16912449552) (lf 3691175943) (lf 3691175943)) (node (lf 614467) (lf 1117010363386036310) (lf 614467) (lf 614467)) (node (lf 16040943823) (lf 9002758786880050085908) (lf 16040943823) (lf 16040943823)) (lf 3162443)) (node (node (lf 221207) (lf 15033171992) (lf 221207) (lf 221207)) (node (lf 12470512453668972421186) (lf 1098979471933562936) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577650871) (lf 945857082320945188) (lf 16577650871) (lf 16577650871)) (lf 3473785))) (node (node (node (lf 4630814725) (lf 1597480) (lf 4630814725) (lf 4630814725)) (node (lf 92487031319405306755432466) (lf 1117010363385823272) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778319) (lf 9002758780282980319240) (lf 778319) (lf 778319)) (node (lf 1153058960071049438) (lf 8117396148228301717546) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 5301739535) (lf 85763786211344) (lf 5301739535) (lf 5301739535)) (node (lf 31339772715033) (lf 8265105215404137693238) (lf 31339772715033) (lf 31339772715033)) (node (lf 15503777959) (lf 945832893064970252) (lf 15503777959) (lf 15503777959)) (node (lf 3424553) (lf 5906137148) (lf 3424553) (lf 3424553))) (node (node (lf 84628054144109948558278664) (lf 1008892084880637976) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12027736550504384708614) (lf 1044909887320743944) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 111830139851395719213236274) (lf 9002839851673342902292) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3178841)) (node (node (lf 2214830097) (lf 85764994301980) (lf 2214830097) (lf 2214830097)) (node (lf 16376283284) (lf 134148203995204) (lf 16376283284) (lf 16376283284)) (node (lf 141303956283625) (lf 111055641018404) (lf 141303956283625) (lf 141303956283625)) (lf 13086425104))) (node (node (node (lf 11208351879) (lf 1008905283517022260) (lf 11208351879) (lf 11208351879)) (node (lf 33538661834789) (lf 1638446) (lf 33538661834789) (lf 33538661834789)) (node (lf 876647) (lf 828737102790721544) (lf 876647) (lf 876647)) (node (lf 3195139) (lf 1098976173398392882) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 327696) (lf 10134659219) (lf 10134659219)) (node (lf 67624059232299) (lf 14362935382) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925227) (lf 8117396131735627300876) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 945864778902454340) (lf 3309875) (lf 3309875))) (node (node (lf 14698127515) (lf 113254932529176) (lf 14698127515) (lf 14698127515)) (node (lf 1663051) (lf 891794096455729172) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681396) (lf 9003074038853966594068) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3473761)) (node (node (lf 29139809902597) (lf 8264961085922410414108) (lf 29139809902597) (lf 29139809902597)) (node (lf 66526426882073) (lf 1044950569250971730) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 120952453791780) (lf 16980599019) (lf 16980599019)) (lf 89620666875928))) (node (node (node (lf 13422895238) (lf 102265521045562) (lf 13422895238) (lf 13422895238)) (node (lf 93091568025198314593337380) (lf 819754095744565300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1990819) (lf 1098953083654209544) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 909828284765143096) (lf 3457297) (lf 3457297))) (node (node (lf 10182836931263069331474) (lf 1135006070465789968) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 68723570860085) (lf 136353267253326) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941613) (lf 828743699055018004) (lf 1941613) (lf 1941613)) (node (lf 3277117) (lf 1044946171204403274) (lf 3277117) (lf 3277117))) (node (node (lf 85837127663781805736280084) (lf 100063074762776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12322920488879339913230) (lf 134148203995172) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443547829) (lf 891806189405683748) (lf 16443547829) (lf 16443547829)) (lf 3375473)) (node (node (lf 31338833174565) (lf 98959536537640) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510733439131) (lf 8559919828922833928200) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 8560090982201348735014) (lf 68727329235005) (lf 68727329235005)) (lf 119859854393368))))))
set_option maxRecDepth 524288 in
private def p24371 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x774129424d83ba0932128c1dd04a108960ed822486a70c8c1a9435186460d421a7c323069d0dd6192837486ef0c941bb43d1888a0f421e9c44507a5116622084588827110c209440f8886103a206c4430819104622184109e2b0c9478a5009864640227a8c4451ea106660ee81988a1b0764286502980863fc4088502789361602812c14120471d74347c79d0d1d07ee79081fb096a0d720fcc4bf03f11a8635081a8a04300f47b4501f82063f247b4501d81b20cba80dc49b09aa406623985808d7f1e7435f473d8ec61cf2373c79d0dcd405e0ae8190a02b1584809cf6920231c443c9500f81ae0cba35ecfa90d7940363448792a017016c033835ca013019c25f8352a00f07742f185dd04a5401623a801d1f3d400e2178458a00305340bf44d98932136263cc1c10eca05fc34ec7070d3930362f182f488a710e42294bfd8eba1e6e3ce879a97e331e45fe817b02fa2fc25fecc0d02ee2ff27ffc4b509a931e66048bf902f231e27fec05b1ff7010c03d4ff98c6618dc30c432f863600f40808fc9065d3fde0ad80b303213fd6222859b06920f5a365c7050d953fce00a801d00f53fc600c807a9fdf059417c4fed80b607ea7f5c4bd097218fa11ec1d704793fa62f182f69ee7139c0ea8f729fcf194c18c46718eae19c27f2c1d9096a07da7a0c0bd062214643268f910a5e1b367a086cc9fc702f411a4fe18bc60be27efc15d03293f76321855b0c0d3f6e24484cc87d30f141f44fd983aa022410f4fd786ba0e1c1a94af387be0f745794fd58c6e18c42e74fd38c8a181a392c31f09d21c947e74fd180720cc27e7c1d5011e087a7e6c54507750cc624783308e231d5c3884fcb8d0e0402344c7570d113f26389868b8e0a1a2a7e3c47108e617ba790c4bf1e411dae24c84b51f411b1632c81cd06311ae6329861e8cff071c32684390a320c4c05e82d70eb21d7c3d987870d3e1b343d8867f0f0a3f1411a80cf01a214b42978217094e0134044802d09ce121410f86c90d8a1d5c3cb86670ed61ae4005846503e204742c481a90c5e05242e982f89f8b146418980bd04653f0e304852d0f521eac3c04fc18872193422846238166188c02f80289f7f12340188f6c9e73123479c4fbd8922139c0ea80891ee208747ddcf3d0d553ee67d0864f0c7d3ede2de85c50c7d3ed6047821c8db31e8c36c4fb39f66082c1028d689f6738141008d9a9f633ec424a84911df93ec66e4848d1b953ebe07783ae853b0c4414e432d80660cb20fcc1d900ce07e27d6c2a11e413eae04b83729f531ecc3664fa78eb63e963d586969f17161c7c54fa38c9a10e428b837f0a5e3d043944fa18bbe17742404f9f83b207e27cec09706e93c860ec8f209f37126c2e184d49f3306840674f978bc210b430f4f95829e0fe27c9c5190a5d3e4628c81ed04693e3e04b83769f1b17941d6840e8ec31d8c3b04f8b862207b428c8235034a0a7a7c4c5db02ae0b9a7c3c441086211627c2c4430bda18fa7c1c4cf0b8d3e062b8861c83331544077824e832f065c0d581989ee711947b9850a9eff035c0814f75891607a27adc4ad00a60cfa03bc0770d5a19be3d2866e8cd3120c7ad8ea9093636847498ead007e19a47ba45d1808202da2e6c5d10c6617327bec7770d5d3dee1078f0e9ef317ec2854f778cba1c227bacf6d1d050ca618d83289ee71dd43d1876683cb07440f24f7183a200dc0f54f6f89ca141a7b6c1d11ed709e40f54f6986360cc27b3c4e70a0d3d96196850b1ec71c343bbc7970eed3d8613c8f5d8bfa158a7adc6691b423a4c01f848308de119c7878203041e381c632805b03f11b0e7ad86c28cd31acc33487111b423a4c01f8f5c8ccb19943c885629ebf1c241984f5d8636120c198471f8e3e3d6e3d187089eb31c7c3d186aa83cf00e40ea849703cd3d5e249803d06613d5606c81029ea7125413e81ea9ea3167c09583d49e9f0c8429b80d907493d3608186878d621df43434f4b8b7216fc31f47a182f202c2349c11b0b0a05142db80818d261d8c3d0407f8102003403f4f45864a3d12286c4b5054e018c0fd45098a1a116c2844f4981be04427a3c4e50a153d1627d80a106e93c262f582f481c3120429185430c7d037e07080df0371188e0c18189016606e406f8f088c43188431886229e13076405b8029030606247844f1b83ba0a1c78d471b8eae1c6a799cf330d853d0e317852f0f623d063d9877e8e2b1e8c38f465d8cba1c5279fc4e709ca360279ec7a30d853cee300850a8e6719943994771894a0cf2330c6610ee13ce62fe850a8dbb199436e47178cc21c5a392c3690e4a1b2279bc03300623cd60168cb89e671e8c3ba4f318c8a14ba392c6690e491ade3d186b68db71b6c797c7970d893cb63af8f2b8f0e19fa794c125025200a2793c127024600a2792c5e102be103a791c0bd01a13c8603381fa9e3f1bbc3d987a69e3b0a0c071824e9e37038c2a3824e9e3306b40d881949e2f268c58883dd160d3c560ad815f06ed3c4e0d781b303293c4675982791b453c3e0e881e69e1b3c3c7868f111b76096472f4f0f9e1e09bc12b826b1b2d3c4612e82731b113c367868f0f9e1e098c13c8d869e1f36a412f8e529e1b366472582671d153c2e02f8f0980c606e2195c31b06553c1e7838f09005a00c46514f099e0e300401b8bf09e0f00bc01a803b17e5) (q (ReplayFast.packedGroup 6 0x6fc340869b1f31438679680cea1bf04842c681a90dd60a7286ed091019d436e0e3843901a219ec795866b0ebe04bc22950d9874e0f527cac43907ba046c7ca8452a1af19b4347813ca1a343440b1824aa1ab12742c050d3809a07c2868c19921a20932830c1c120c142e685c817ea1a3153c20750cf84723e22866c0e30495432e09583d6a007113c8018606a1931bb43b750158c8e4052863c15d032543162c6829ca187006408850c1a16e051285fc1210b1a3de285ec69b02fd42ee81a80d095b317642eb8ad8a1731a6c37b50b78d1e19b234bc41d0d2d42d634486c8a1670e9c7a850b18cf21c4a857c21f009a42b633386c88eeb03dc3ba50ab8cc21c2a854c5eb04460be2853c0431f1600a2852c04321473e2c03d50a1a006113a84fc7850a5542760e1909b80ea034284cd0551ed11ce639c875908a5198e08b8115047a1b74331505b829a416a84bc5191f221b34296509582b2056c014505b8602416a849c15f0329424679586a28e571d2c395508f8efe14b2846c65908b1422e0ac81070325408e2299023028d422631986370c3d421e33c877aa10b08941165083a0be3f02840c6510bc6187a83fc5970c7d0df628e837ca0fb179c17b907b8a9618fa83cc51d046541de0e48fdea0eb1334839c6610d593c5678a838ca0e31d84229506f807202ba836c05d00f941ae27c8224a0d317ac17c5067885e187a832c1cd0f49418e32d86ab03d51e9632887a49eeb02f428c8f748a370c0428d5061883a191c228505f8ebe1e1479587591f5202f428c905d9f261e8c10480d0a0b71764174503fa07e14b282cc4532046051282bc68f0cf9415635a8712a0a73cb422950519f5219ea827cf2705651ede060837e8eeb052c0bf451b8bb20534187841d0c8e070421c87590eb61bbc7d2878d05d20b9c0bf81810c12181c3db808909ce14e406b85070eea3cf436c86a9043a08f42c5851b0ecd1ebe02280b68d3b1a743d7504d80b63e7a80ad01508a13e667cc8180a09712d47cf504982be1042823c51706f90fe60a7841b0bae0fe2822c4912056410e7be850a8e8f1a2c3a3462582d217b420845318c760f5a295c5310c4a14aa820c5e1082140fe81b8452a07b072c22c503b8a2e14ba81cc451206f1d843c450358e5219ea3c5c51d04691b06360878aa0670344341852ea0631ccc387502f8bae0fda816c103001202ba80ac60920071e343ad4fe39f823ed679680d09f2b19ac3ac4f8b80ae01640dc4f838cce1a927c0c49909a93de60d4876c9eeb033c29686838d061e2a7b6c01700f53d9624990149ec312647ff4f5f86860f5a7a9c0bf01a11eee37c87648f7303bc2a882508f6f181c24686088c47011431147b589263d7a3d9c31b1ec907ee0ec81fa8f630b047c5469387be1a4a3d0c0350f411eae24a8f608f5312347bc47a58882400a392c08f0e491e8e1898fe28ed707643b5433186360cc2196c31b06591e762748fb48f2f10ec7ca4771863a1dc23c8c03b1ea51e1e24a8f6c8ec707447ba47578b223e0a3a6c64f1f0108ee0eb823a83c707440f14233862608ca10fc1d5043d08760ea821c86db0c7c1b644518872114219cc31d06710cfe18e833e853f0c4414f41f183a607c211ac31304690da618f836885370c4414d429986220a62172c30f05c908c6189823083d307440f441eb83a207aa11fc1d7047d1c1e01e832a87470c841d1433b863a0cea19ec31d06790d0618e8340873f0c841cf43a186420e821fcc43b07f10df621f837c8d3f1c1c34f46f98e0e1be2376c7070dd91b5e38386d68d831c1c36046838e0e1a0a0d4c76303511a6e3b1869a8e5b1d8c39647058ec61d32340c7630d01002e382800a8e071c1438146b58e0a1ad233cc7050cf11b8638286e08ccf1d5c33347458eae1d1233bc7570ced1cd63ab873480ab1e1c02a47858f0e1e12369c7870da51cee3ce873a8f1b1eac3d4474b8f561d2a378c7ab0de11d9e3d987668cd71ecc33547498f661d2239cc7b30e711ca63d987288ddf1ecc37746e58f661b923bec77d0f211d4e3be87528e871df43a146ff8efa1bfa3a8c7970ea11bf63cb86fc8ceb1e5c33a47418f4a1d02354c7a30d51196e3d1865a8e5f1e8c397462f8f6e18ba3b7c7bb0c5d1db63dc862e8ed31ed431747678f6218ba29fc78d0a7d11963b484648d531d9c23246a78ede1192352c76d08c906a635381a88d471a940d4469f8d5206a2336c6a3035119ae34f81a880ab19b402a400b8cd6002a333c6670015198e331800a8cbf197c005465b8cb6002a34bc1c1087211443ad87ab0d2e05340bf87a90bb2181c3ac87b30dde09a41734f6b83a212347b542e7861e0b9a174c30f05d10fde21d83f6879b10f41e643cf887a0f3a1bfc43f06fd0d9e18f836686d70c7c1b54365863e0d921d2c3210749113e21c844e889710e4225444d887211327f6c1d91fd93eb625f8fac9f83071c7e04fcf89d23f3a7d5c3251f553ebe2a88fae9f1f0c947c74f5786363d5a815c4911ee13e1e0e58f869f130c3c7c44f9d864a3e727adc31d1eb53e362218f8c9e4b10b4792438d888e0e32205c44308150de6192837886e70c941b94371864a0dc278ec1dd1e3907de0ec81f683fb07640fe424b83ba092a127c1dd049d0ebe19383ae83eb07640fa43d9888a0f621ebc44507ad0f5622283d484a7) (ReplayFast.packedGroup 6 0x98436350df887a437a811c1c520453e560e28f948f67123c3d951fd811246fa343c03b0d0d1a5e17f8696a3f7123c19451e7895e479a870c1c721c11ce61ed8738a3f300dc78744cd894e13328fbc0391ed1453e2478f46a2030c4c8a74f9186263e42869c20921a52fee01f8bfa9fa30c048804f2586363f423cec1d50f391e460e887908887110c79251f589120cb28f9c08909ce08728f8c4931ed147be1fd8376a197167c86551ed895e12c431f51e9885647a28f5c587053947a61d3815f081d479e27584990901479603081b89a5b4794696825f1a15479613b82611b1d478e83d825098ab308c62a825f18ed24ae53a80bd12550a0611c8280a3c3147c24050e1817a43847e051df817e145c1bf508d839a4232201c09f08060dda8eec64f0b8d476e0e48318a3b315dc2e650f78a2e469a7aac03b04fa3d5239cc64b038a1ce487b51d7878a44628eac285049d15162a283ae9e9b151c2c041e980763d340f44ff180223fc238dc71b0d65111e0188446a22f036488b51d380b646da8e8c3af077d462e150824f0032462a855c563007e404a54fc96d153e25c24b6c3db07c225b278bc1d5090a3c5a7edd0ab1fb5473e00f8110a39b016c03d5157a2ae3c3a8e5c0e30221470e06e823ea37742ac7b450b7a3763da27bdd1c30e15111e2458f7a888311042238394827f42dc09f51c980b60a840fa51c781c6094281bd0370a5947162458f70a387198426451c18a8e038c1438250a37f05f405751bd85423c6a8ddc7130cf202ba8dcc79b0ed146de020807aa01b014c256833c9eab14dc8068f5497fb2ff42db51b5823607141ee8647204a113a8d9c2cb0d251996332870ea3632a5c4e98419152946be1db861a86f3028427d8378a35b151c128500da01a158a4d8c4171349249e49391ad135e10744d851ad8832106c4db5079818241e28d5d1a508a146a61f287418e821c2a8d3c64d1f82469681b852ea34703941d74a9f87be2a7a7d7c3271f5d4686277837088671944219903ca33f17b40b482f8a2e313944a2c48f22e124f65fe85b4924f24f44a2893e899b12242d782070999248e4918926a33b4674133826918014676602827d182d466e25983508e6b1cd436f51998b4e0f8a1bac4ef06e9465e27d8376a32b118c1b65193a29a463a8c8c08b0155036e19080db010e196a8c7c08b09ca0da28c6c4a5009e0cf28c5c2a103f946262f1861aa1a7129c8695187894a13328c2c2a1049d3f2e7e5902a95df167c577518383d60c2c37ec6fd0d5d2fee01b803117f545f6110816505e51b7606e825f047e45f40f546c780760b6406b821f0d8e3cf436e86ab047e11740f55181892e00fc0f5517f8aee29f28bec6d90d550e9606e853d074945ee8a7876ca2f3002411f5139892e44e28bbc77d0ef145d636c86faa2e70e0404b83fb06e5134e1aa84d2a28701048a151719ed23d8c2834f5d8a6e3d728b7c011003e02da03ec04100f93df67be8506a2db197419e512985b244a28b5c4a5099545a68438f46a28b18048a2516788f208928b2c6c31ed1458e79e821e8cdb1b9c336516188e2144a8afc0e304a501e60278078a2bb11e42c05099807e42640f4515b811202aa8acc4fb014208928abd07309953c5e27386a881db3c5c58180ed1335455627483689e2f0f0c78b83db07be267a8a9c47106e941c683886eaa2a30cfc23083a2a0eb1ccc38c4763891641d43b1492387be0f844914927924e23341ee892aa29f10fc06081a88cbf1c5c32f466f80f219bc3568f0e8d0f035c1328686a29b0dec1c945618a7215828a5c3c50671452639a86b2a28f13bc7c75145892207ac7be8f46a28701f48a0c017016d44fe09d8078a27b022c3598677015d44ee2459139807e42640f55137894a0ce289ac3fb1f1d44ce04784e906d544c604580ae8ac3169c2b0512f81de1544129512d89de144a895d11f015544a60018005043e1b6c11f51278dae1dba864c58715da192486451258a8e0932891c089015d448616c8fd989ce3f6288fc6750d5d44762d38a9a8d0f04043438762a2371294027833ea1e300fc87851198a7a03741d15117826e04024b7c96f082e25d288ac77d0d61444e29c8560a223125429c85610f2a1ad40f5510f80b607d287bc3df21ed2a3e18785d90ecd2a0e4e88a8f06022a0a886c03f06524154787507b8a9e41ea304c5d90c110df6060837ca21705a42f6840ea213193c2b885caa007191c80151078caa172a882c4312207195481e5101829a43fe2ec82e6a1fb167415a50fb8c8e105c22850f9838e114a090c58d02420a7a87bc11b0b0a0f3287ac6e70de543ce11b8555052143c624b8f688a531d743af879b0f0a16dc315852896430f841ee8b20a0b3145c29646998f0a1a62579c2c321e12bb616181190b0e0a7a4c8c99115e62bb2656c17b02fa32b281dc4c720752bbe09583d8932b071482c4945882e25124c7c99515de0f844c7499587b60f744ca50f182324392877c159032103b61f08f1681d303b407481b892770f6c49d50ed874e0f42875c9a5083a24e2874c10d0321439e1ad84da956b046408d8ab4a1cb192c0e283e120b1438e0ae81b8a19b057417c455da0221572862c1212189423e12a90cd1e1941760ae8fe889bb1d9c84744db89b6119c26e46958a3202f434a86991f523cac3c2905c9f33))) (q (ReplayFast.packedGroup 6 0x1474893823486e313dc1b852e98c6218dc2e552e7886a188290ec12b21963d440fc921ca5cb15f431041058ae2477207fc72d0da90016082800501fd0d66259835909ad399624c847109da3edc26a4a4981b2035c73249c79492106c4e34f55892a3d527f7c2211fdd4ae624b92b8a54313fc9505233858648ca1d4c59707511ede28e87b6a45700cc8f850498bc24122913c59f244d48162799204a12f0c4c84b46638232198a7ebd22b1fad4b8e2be8292a53f4a7c91852e19d5236841018e06a5bf4b7c10682071add4b7e6f081ff1c554b6e96d8b14a5bb3d8c19452db961e0f844d052d9840e08346b84e0f9c1e080c6d44e099c123abc1018da2a4bf497c7a84a3d9d7e385484c8db28a47291c51e83df12a112be2578522a5af0d0c8654e159da238541018db2a5ab016c95a52d38362103a3a8c7510e194b4666581771a35426624b9098a59f3b6c70d82031b754b0e7088dab04063b02781cefb040638a268dcd031a36080c6a94ccb999632e41018cf09c633c0c6f482031c6140de7118dc504063bda809c493007a404c2b24a23829e0534511444b8c9a40dc2254c3998724b0c10782011c5d12e625c81f6a073380c62e82011b3128fe32690390a59253e51f895307b6253a51fc3e1147d30f661e8da7259e30a261ed2d1259e07fc61e52d198d6080470652cf841608146ba52bf992e30dc1018c22993b4afc7198deb0402327295fd2bf1852080c61e52bf841e4afa966c4b7070e148a965c1ed253911360e2844ca2ab023c8aa4c39987230941018c9a999b33141008ccca593082c1008e0ea58f08146bb4bf597ea080c5ff52c5998a082465752c39bce08246b852c1892637b26ebca3107ba25326b5cdd7041235aa95fcd75041237aa82ad05521e14af695d92b3184e304c1038c18a5674acc10681ff18754ace9598c68a5774aec1088205041635ca95dce0b1aca08246d24e0b841e080470552b9891e12246f552b78916124424b8ef8a56b12e47cf52b3840630c2958c4a704061d8a957c0331ec9314e29b853918a54ab629c8562a5571c2438a836aa553371c6b4820918394a9e623820318594a9629b8562a5474a8c63d8c1b040630ca951d2a31b6e08246b352a38402083c70c529998ca36841008e06a35719348d54df7a5322b9a6b0cdf70412083c6b04df79b0a08046fb4c0b8076302a950c48f1f6115ee2bd849ea53f19348d2510d892e443294ec29f251a08c281fc64d207d4a6e09a8d34a5330f844c6522b86460d723ddd0610f76416a910c4b7245524f6325893c8c7b18f427a8225244202640dc46f9861e161c15e82390ede1bb437c9297a3d6067c1735295885218620f8c05303e14a4e0868196a52306b422c528f885e18723b9c68b0ee54a3636986e882ff0c0c0bf528b86062b6a85cc1bd01f642e2944c4eb0a254a1e69a8e4b04ca3662942c51109012ff6325858507b62ff2931c24124c60bda1a0c053068129ce1ee8a7294e30f841ef8a70a50703941dc52818026008405b527f868e01a28a0c00d228149f60d682b2a38714e48e150b9847242e2924c0372491428620e90a08deb1e1437a527ba35a1ee41df5221813a49ca58dc119053126a69108b1b135226ca58dc3e107be2c6a4d4c3db135149e62a3824ea4ef0eac1ea52758c7a3d22939c4f5044949c6865898ea4d7119c935526f84c2394a936ce8b1a6a09a472549918c7218d42b5861a931f263c4c85245a49e4912930c54724c13f5e7eb84b706b949ae2348522a4d3024c04881b8a4cf003400780c6a4cb130c1ae526383620ac2930d24d077d497e095924d056905fe2eb841b029e05fa54ac41715293f760d682b0824307b4090469d88e611e4291417f82fe1a747ee5175a2ea0c2a093c2b1055e049c7cf52258c8e03ec20e9224a4bb1d74227525b86860f4292cc0450221495e0ec81dd055d48960de844f0eba1d6c3478fa5244a050292ac7a70c0d494e25784d4a1733f44180814d2171478629091e0a4a3091c17b524f864e0c8c1e8524d83ba0c9c2a88480a49709ec6f2524989223c3a923c13519f1491679483d687530ea41e85243838a046422652418bae053c303869d02fd42868508608a47f03640f45049885a41220a1d057028548f63258452a04b007c00c80c6889b4094226523b82560ad291cc6350c76171a63ccc7908a1486e0e281c311c128fe1ee8a3ea33b467490d52378356103a91ac42f078148ce08c91ea95db192c57643cf8b0a0f3a576c1c515d948c63268452a0e304640a0444b8c9a112a576caed07c241c2917c0df025948b631e863b056a0bac0dc522b8686148a759c6010bfa3aca1a0c4ad068148a606c83a280ef00c4223804f00ed489e09582b2a33b4674608826518b5051e01d8f0e8287051c0cd8142a44b067c0bf522384fa44e234bc6470d2d488659189b907ba2c7a90fc06303f948763dc82b4a41f018c907521ba33a30aa49ec55b127a114a90cc6430ab616d290bc587242b04647bc521380b6016415a52118c9607141f08452a41f0a9c0fe402f805e3072906c0e3049d482e07483ae97fb2ff422940b18b0e16da056c0b1000602b2904c35b00fd46e68dc85b6a40f039c127520587063e72901c05d06a1480629c80d7047d47fe27287b28c47076431147b586361ed236ec53d0db93f2e01b8fca8d8f) (q (ReplayFast.packedGroup 6 0x46408d886d15de227a9bbc4ff0a594dd60d58318a6db327461c8601254511b623e846d064e0eec9b683b8a6e7071c81f537183923f9a457c8af11714dbe0138015064e0eec1dc8577022122be20c88aea32f0b4c36250478c9221f626391968a37418434b851a9043229c43e830124811e5e3cb841b083a229a3cbc827082e2082395d0470e561e5a9b6c10d0b014dae2c9924e8c130c043045369836206b40c9536784f2363a76ecd491b7209f476e5365a6ca09e46995365a6ca344c1318cfca6cb098413d8d9686eb0e041ba53638382106463c5015883a070480a536189d613b431f525f8692167c92f535f84e609ac769535d8c9e173a8aec46922b94ae60929250a4ef164c93b52b78c7618d42e7456fa56e4ae46e484851b8d159e2b3856f0901253e6f085a91bc91fde32b87f68a47253c291535b946a25341f08a38a6b3164c2cf82d4a313194c8c444bb8976164c1a9535787f610da9a5c5a71c514c2e21b83fb077d4b0668782611b254a5e6d285a71b5145e616c9179043d407e01e901ea4d7185c9a652518b260f5291ec1c10832114291dcf7721e148be0b392f4a27f071c91e50f58b3e48ea7edcfdb23e9431611185eb05f5402617f8239219e43d48624079827601e2026c04d227d11962329008a27f081489f440189ee10041bb4c8f8702323a04dc09b070a0dca1b8c40106e1489e1c08350a433099c13c827d1a4d34ce699826504ee397a699cd4b04be34ca336c1190cda48ca799c50b1e663f3a0c0c14d0602060203bc20f00ed3f367e68580a37f022c8df51ef84be44e28d2c4990a25461e04b80b6a2af448412f8f3d0d5640aa83fc2391c951116222907ea17741ec129460388d6144a0cec3c123de0efa069c04326150336066819d01a5156618881190d3d140e2ac85030c0542c605f90bb23bd41ce10282090b6d41462f392509f13178c35c42318a3207b47c4823080170bfc0054f978cae4d2a216c15f085a3e5c11581949f134a3414d4f0583da02f428c87a320a20342412c2cd244d1fde16887a78b2a173a3ccc5190c9a469487c477388e211e412881268e371fdc3f98028847b037411e41e58916079237cd26b25111ba631d92d505651b8e38d900c8d9713bc1bb46a7a45e06e2342c49709163a5a302c48f0912124c782453f89124b02292c4990a26132e238846909a911d623a846d09a9128e23b846f09a911967a88f208743432c0fc922685cb16541584281a12a064213fc03502ee02ba0d3c4e70a15068e858832a82ab0754044865a82a300fc01e8cfc80ab122c107844720e6461a005c2bd0472161c2ec86430ab64a5c37187990f4e0a0413f92190b66181c30280f3007607442428415034e1bcc7e88f8905ce0b940d0819f034605240a8815509ce47ac37c86e90dda149425184cb041e080c00580fd0d0a1ddc283400b87c20f7c1d0800b0e321c5c399805508c90e868468825043b07240c9400b80161cdc3538055874214fa005c6cb0016087402a851d0671132e01d9156834f156c2ec864304720af494b87a70c0a181c20a85870f3216cc24286e3050209fc01d86e7053648cc8f58203094e069c08e86f90a4a132c84689508997107407e877309954a5e37286ef252d400e20e81c12005109e0af81cb084e064a9aad355146a193451b5355a6aa419451d53558c8a28da9a9c0bd21b94d462c983d082cf15d42b4848082c7059c0b1531d80824c729a7c5e5266e10429a6c49d0a254d2e16891daa6931794240836f08214d1e16686c4a68b05a42f682f6a66f0c9424e933682c7058c0144021804212029a1c1b308254d062f08412979f0ecc5e745e58bca17a4240533f874e2c2299ec49323ed4c7e249931ea67712c42cb8480a67301841a9533789de120299ac3a715f14cce1158b46a66300e41b3871f1ed14cbe13c9138a65b00dc3c3436d887e10ec04784e906d94c3e989930f26354cae32a92f4a653197489b8bc4a64f2f841d98b689f7f3efc5d051998d661d145db843d08724662992d3251ed11ed689b865d0f694c963a083e286cf10fc21d8366a6470ecc5a7532187662f6a98fcf6920620e7e29b843b087a0e7a98dc43b08724c6a98ec09700514c6621d843d0a6e4c64198531b8bf6107a98cd031073d4c5e3a18718a62b10fc21e8a27145e0d0c5185313887e10ec2728364a62304d41f25137887e10f489b436781160d9a987c7150e9d4c361158b58a61703940145309809e0cea983c2552271023679e808d043e054432d423d8a7a08f2982c6b5088d14162fe848d0a090df6060837ca607159c2b791e0a367165431f5197838601d48d94fbb8142465a647c067191d3c2e78581fc92d325a403a88f2991f12fc1a84bff984e323c5ff8c47092a00dc3ce8fbb03d54c062cd83d6a5ff41ec12652fd8a9a152431f52fb8b2e18fc2a683d8a0b706f40df88c69e3f190c2ec905b1e3e181a2a1c98d121e01d451345418a86150431f478b81821e2a97cc5910b1e1202942c50f25094bde32b82d323b54bd62c985c6879f046c1ef83cea5e7133c97950f98c9a43e2979c4d11f414bc62638649017a3e4c3668f90a0db0d5c83645b18c9243e43ae875f0f361e142d8862b0a5d00860108376a5df159c8ee52ed897618fa975c65508b115161e0854507750df628e837d01fe08d2893c43f0626) (ReplayFast.packedGroup 6 0xc0420a8c9d105208ac45746b783ba21d4403886100ea0b1417f8c4d112208e44374025838e213c05e843903ba11bc0ec8477082e050426a8875100e218403a82c5004a30c435b81ed10dd0096430880708ee11bc26a884f0626077401280131f360b448ce886f01e6044408c90d71042055c43f41418c8e07740ec81db110e4af40a0886105fe0c0c43f883f1051050615b8875059a22ec403886f07c2050492e40cf912e1a4c429883b0f96213c28c864703b202f40e3905f1f82418487d8415116a02947ba80cf09fe1a049b68789110122d642780bd0a32076c11684ff0a5a1e24340909d0ffa1f7c457c1c9212522b627f80a50459229e16886b6913f07640ed8df3040235ea44ec72d0f6d225e32c8f87112d1af60f68f910d7a084a44bc46f08f6076c2898895a50208b23fcc1dd03b61fe2349c7d3108a200403a88b7112a225c42f8875116621143e9801b002622c4322807b1002070c2518692912f07740ed82ff060621ec41f88228d27076495e82b7109e07742638693187622740f690f510d522563e9801b03b2004c44a889300f630ca449c7d3112a006c009889300f6306a44ac84500ea2002449c845109e006c00981ed03fe0804435807b112311bc23b888718ba0b4426a488fa5be4b82446c2051add2226263852e910f0764951487583ba0b4c43a488586664992441c01b08de076423b801325ee135440e47ed83ba076c41f904925ee3e5c3fe87ed0fd2433c3f24881898614ba43ac577051921b67068eb50406369a42dce0704063aa242bd09f0f3d21566668bf517e5214e00d801300f521460e18649242d1a1e09a86869097080c67348279dae36d41338e58904307740ed883e903b01ec951480f8cb23e1a401c2af055a18cc3ffc1ad06311fe662382d918ad1fbe0e1807502791b6e70d8dbb040231fa0b4c1690db51a3e16691da8b6b18dc319937505ed02c632580b08283161c08c868f0dce1e6c0a092330b6a1fae07990f28fcf00542b8863725e647723f1c209041e35ba3e6c18f0f7f025c3d74797886e15123b4c2091ad91d066298c5b0a7a325238dc0330f651b6e0ee81db0bda0bea23ec6390c3911d632b91da889f191c227439d8c6e187200ec43f00390cd619a839d1f0511b6397878f25490c9e16282cb15350c960e38fb48647175c7e1429d86024002013c1ab05f1008e17982f5035618c418c401d8a3a45ea00ac475004e00541918325064e0074011924f07a618cc31b81ad08b2102c1dc83bb053a044412a857d05121e5c3df8e952272368a14ec327003a008c1dd936b021a11b40118323064e2bbc23e8027049e417414e82b726e10a7638d8323064e008c1e981ad003a493c31984590c760c940db838d0db618dc20581130b064dac5778741101e21d44568a9b110207140ab8239053a1bac88088568e831c6c191832700460f4c0d6801d249e18cc22c863b064a06dc1c686db087e18dc20581130b062bbc1f0864b0fd61ffc3f387ef0622176c11c91eb0dce1da428e87e28e370c8c193802307a606b400e924f0c66116431b8027002a0ee41dd871b117215f4088861f04563c6238dc01d064e008c19183d3035a493c319845910064dac45a83b915de0eec78d80f30aaa0c9431b840b036217c4321846d0f2e209c0de82f71041048615c81208047007442a8023211a227a011c01d00464dbc42d83df1121008e00e871b004610cc236471ba20a223236dc897112a1fe2350c53d0db50f1e1f587410655008e35088b4803b008c436801c804700744418415071e216c08d8431085e1094449881d111e1f3482d8889110a19142eb814f26f602fc1e3831310a10076443936b1096214c013801d00460054453871a909722bc013801d0046005438d884b037a0c8c927863b064a0c9c1e981b7071a06c431b841306224dac4488889110a224c21d814f0c86175c44787cd26f602fc90b48af885e009c00e8023002a1c6c9b588a7911a0f844484871a27231ba436c027003a008c00a888d07ba1c6a434c1c30e9701d478246a187be200a1e3c43b03521a843b6874b078d215642a885b804e007401180150e3521561ee888690a710c440e484b86460c9c5778868908f16542e544e9811600dc24b84e91ed2458c38441b5836a18fa35bc595055d07c635b81f08db7037416c823f0db63f3a41fc15d05e5202e0e880370116418a3ecc27904ee356a33fd05f0cfd11d67f9847511051f5613990988c4f125c7874475907e0c8c1ae862708ea40143ea87cd08fa009c00e8023002a4a6416982d110b61c6c127807518a91f5632c81cd0f7f0adc18c462786460d7431387d910aa11d4802884b0cae202c03a8c3703da21c416885950c5349f418c46278f7e0c9419387d526fa4dfc31386290c8a22e44298847017a200c84e807510da3cac6498c8d0d4605241fa88af114d4dfe3df87d506460d7426188530a3202f4423852f0f121a0484e8802a6fb070c40147bf8c9a4df487c8453038a1efa9bec64d06460d74261875f0f0a14bc9bdc51910a107c625681f0a557023c27492aaa68318dc30d48af864a0c9c9a0482d838e033a1e3c3c707ed1e5e3cb88af105934ce90c8d32a067192405f8517098e40ca9bcc2a903f922660e38a3e912b0f841ee889926d62252962c11b07ba2652666d2c5041e3332436c323064e)))) (q (q (ReplayFast.packedGroup 6 0x382a00dc0c524fd004e01082971042033c42781dd03b221244418861002604744374013804221240678297003607640098f9709462072010c84f033602f414b80250392194c2168821019e0c4c0ee801b03b2004c28c8021052a43d47cb86b7094601ec4438843023e21043f081570bb6192408d858503863de2010c865002a11fc23b846f052e00940e48653085a11ec42780210a32066c05e8821019e0c4c0a0843b02ae176c0e7888310ea213442887e0839f213c05e8025052e033c0e788311f221b5436792f10d021bc454d909d0fd9073e41080cf109e07740ec8239112637e20a0c297004a0724329842d1042033c42781dd03b2210c44181ed028221720cdc821052e00940e48653085a1f442ed87d7019e213c0ee81d90f86220c0cd87c50f8e04760f68140819f2084012829726e20adc32981c9085a006c00980cf0d1e21d403d84a3023a073c3e387e9106a0b8c43941cf909e146418981cf0f86213442187e1017a19242c382df02ae176c0e19214839f213c28c831303da073c3e887bd0fb610ec2ed90c8839f213c0f68519017a1e8c36a86d30d02073c84e880c839f213c28c83130c92161c16f823105b618ba08ec01b002601ec42783130fae2124454880710de22ec05e843b02ae070c33682d905c1033e012829726e20adc32981c9085a213c18981dd03b2033c08e87d7109222a405e843b02ae073c43790f51f2e228445d880707be046c0e180752181073e42781dd0036076423b8013039d0476012829726e2194c0e4842d019e213c0ee801b03b211dc009811d0f861f442ed819b0f8e073e11c81ed1ac609e47008f9b1bfe083c03d8c2e83370a5c0128653039210b43e8843b109e14649b882b7062607740ec90f51f2e1f3c3ed87bd07be161432484c72371047614b80250392194c21680cf023a066c2d184a310ca192442780bd0a320c4c0ee801b03b2004c87a86b700f6073c0e182e3108621040ab85db0fb9073e0ee81d921ea1adc324884f0a320c4c3f087fd0ff6131c2ed85851e85066e14b80250ca60724216811d0336070c40682971f2e1fa20cdc297004a194c0e4842d023a047c0cd884f017a0c4c0ee81d9115621cc21d815721ea228c406811b212242720cdc297004a194c0e4842d023a3e5c432411f852e21347cb8834823b005442780bd08fe11dc237847b0042009414b9371056e08e40cd883b0472213c18981dd039e07640ed81ed1f222e046f88d631bfa1b4436a821b04320b740f081df063e1b9c0d4829b023e04742c585891f05066e42780bd004a0a5c9b882b70336070c3f081ed1f224a3414c42318b0e08c429682df909e10ec97888428463213c2ed82df0462210a296c5870c92213c28c83130ede1bb436b87b11075033e42787c5017a2184012829726e20adc41880cf10b23e4436886e7109e20c40f6801b002601ec3f282e105b22c6a067c83110c2006c00980cf00f61f942518a9b05c701d41714297804a419414b42e3898e1fe2170c84f03b2076c0f6807518590a5e0ee81db004a3034427831303b214b414b82e105c621ec41188450fa60b7416c81bf05fa07b405e885f170221d4459866d10010b8e171889108720b8414b852d03ba076c0128c0d109e0c4c43f88290fae0b7416c82fd017a218443a88bb0cda201a171c8530c9a213c28c8891052e13fc51f87cb103605f47ba42e185c20a5c0ee81db004a303443d882310d60bf43e0885e85c30a5c0ee81db004a303417082e310fe21bc17e88610f830b3440842e38c9a0b8444882970a5a07740ed8025181a213c17188630f8e20d443b905f10ea43e443983e10fd10b8e0ee801b03b2004c87a80cf00f6128c17187c90f860bf495e82cd0f890b8e326884f062602f4171883710821f8416e8f9485c71934427905f01da43e2170c1dd03b2206441480cf21ea193440a87df10561f0443e881e852f21e44328821109e07740ec88951bf208e414b85190036004c43088751092128c03d8886852f07740ec88951bf208e429682e305c2213c445889108720c4c44b823511021b5436981a9052e18ba44bc84f017a1f2a44ac84f112707b441d4891838e07043e048818c96193445d887510c121e60ee81d921ea076c0128c0d109e0c4c00d8013019e01ec2518887106e2054422884910821f843e1814d0c9a02f47ca4811804a0774408452d804a213c43c8815108a212428c864d0f863f1436a8fa90ec21dfc7e0923d0a5a105442184ff0bc21ae243cc1dd03b60094606801b0026220443d88231162224417e885f10ea01ec43c88b30946131c623489183b2076c4498df2910307740ed8025181a213c440887f0f9214643268fc51f521dfc9bb88529103006c009807b109e11bc0ec847703b621e46168c15188607b410181ff0ff2310426a82d110ea21da43cc84f03ba11bc0ec847703b6227c6b084d510ea033c43b81ed1be208e43e280750fc921de40c82fd10b1214e0ed88949097099c888482183ba076c0128c0d10f120462be828c8fbb161408d8f788d6f10f421d889a8d27212c65b41698a7a44a436e4141847237e2067c1dd03b2229a012c84f03ba076444b8693107600943ee88bd038e193482f90f9102201d41ee8f05114a43d443b40259076214c44b869303b2033c3eb81c7004a22a40b4887f0d6e128c44381410c02) (q (ReplayFast.packedGroup 6 0x368a850c96303da25f26adc8931ab541ee513907b14bd22ce459930108dd427e01e8ca2a12b166c2604feb824a3faa793c59b1e4d424e7028d9b04063a5a848c207041a35a283fc1ff1c6935ae51c894d14322bcc51a40df81be03a41df4cc985ea05aa60fcd6b183d1a4e3498cc8a0fb0d2c014507b83da2aba83aca9b12d60f8454b4a299456252c1ee8a28a0c737841088c22a0bb0b841df504f80d21b3a824c541113e0a42816c54f051940164d28985001625e2801ca9b12d6439454b500192460ac27f9c411124d3fae1d583d29fc70eb421b4fc98bd6179c3e34fc391423e6a78bc96314e229d22dbc6490b6d2c963258643164937be2498497254237ba17dc2fb0bce3c5a7dcc49b0a8216027dbc09707193ed62a088a9077d3e8631d86350b953e5625993009f17042401447358e6a44627bcc6371ef13e0e0a785d703b93de627e89229eeb150486a4eb5802e3ad20bfc0fb02fd39961a18e649cb3396454d4f6d952a07d2453c891114d3d2e491863e9e9325344e180fb14213cce08f8a32927b071c49e41fd912207f22cbc1990b2d1116222859b08dd3ca620e89d29e4f0d242604f178bd611ba1a8c4b706a1248e2ce859908dd2146491885092f7161c4bd4f0b89ee18fa2e0c5bb0b8218fa75ac01f0259399684683949cb325cc5508739154d37fe44f8f1c826737fc09d81329c1712f49bc4dff981204dc63b4133826635126fecc5d25363a0a6f8c64f0c3535b60d981af0325172631b86310b9135860c681870371356e09681b8999b3a2c13e8d348a5b1a3c2964c95871a0e52649c2751b75186625186188147028c0144c8d8bca102a312c625225d0a5601a86890cee40b20f8c29503e131e6073812c98af124424a8d5e98ab11ec1e94c53806e4642623d31707c530be3a183e2985b059c43e4bf585d608b25c0c27d1da52c6e44f824e95eb139c79944118bca1042178c2f104492bc6045887290171ee4312c6251f5d014e18e8053101505960b2816100511f0e69987c31a011b4e15d907e8bd31b4c92245b586de17a49a1838c827f0c4408c813e848309042da4aa58c66116254ac06300be06e24f8c0ef0aa24612091d0fd02460eba4e2c09d037126c62ec83012005265e0e490168a7f14fc8d248c983721b3c44048bd8b26173a220c35707ad019622080649177110485148018882200225bc441096d22e622092fe916f11049b046a788821a9a45ac441217522ce22092fa916311048f148ab888249a2454c44125f915062208540914f110478548a588823992451c4412365228622091ec913f110483d489b8882438a074c44101d116262208588912f11048524895888241f2449c4411f1522462208fea8a9b11042a6488788823eda296c4410a59220e2208f4a81c31104070488188823d2206fc44101bd18fe220863e837311040dc487f88824bf4905487d8d1e172a43dc44103063d2243cc037006a33fa2a4c4730a92413415a487789123da243ac05b209521ce8158037225521be239846b09ad12b625686a88fdb14dc3f646ad8d5a19848b5486b8a7a08fa432c14f26c5218e23584d490c314dc78b485f801209fa42ec0d7106121667d783be90a708047874851919623241ed88cc909f0034861484d84e644e2197c137065d21261e2882b20ea4462422c0430221210e25a84d6903f2bd440f8996908345a48df416985b205a241dc5c309b520de20b89c4906b080c8864831807a040c7e4832a90570f147ad48299f5e0ee2411c49504ce4ab2410c56308c63ce240fc3dd15e1207648f8417122d206651d8417146520564d8899c90231ffc5898b09083627ca3ffc7ff13f2105c4f847ff8832107458647df8fbe2a723eec7dd15511fee02787fa8b6b0b342da9263056218c43ff480d8cae1ffc1724807801e3db2400c04121451ff60fc90ca8ff70f1409a80d907ca1cfc32e872f22a11fe629c848d0bfa139c2b1878f1e7a1b648bc47ed892e42aa3f4d2ab21e11f968cf82528b2f165c09283d28fc3126c2e18f4c8fbf2a5454b47dd93b2106c55246738ce6448a3edc5930b951f5e326852e8fa743b40db87d186ee0e323e7c0bd0f791f2e0df811e8f930e9c1e9406580ca47923e3c4d1099e11ba3e2d14706ee13dc30f47c39b7609a46c446f38de61b9c58d442d8392194c21647c1818a00a23dec1c71fc5165e1e890cb0b2e093a3d8c4910e261c3435a87772302069c12a85f122b911de23b84b5096601a40144567884a11640d690d8896f12dc9764015802a159a3b7c01525091dae00a922e81a700540694167802a059a378c015269d1bb600a931c8daf00549a445e5802a1792369c0152675058e00a81628503005414046cf802a425235bc01525e51a3e00a92f88cc700548274627802a4c0a311c01523c1162e00a91e68b130054853454d802a188a29fc0150ed514b600a8fb8894700547d040e1802a0382240c0151e4d11ee00a8f2880530054014446f802a12021fec2ff219d0b8e54f8a9a85c315341fe83ae85bf080464242dd883a469a14dcd3b040633fa14ccd61254e30520cdc1c1033505062358140852f178494a402180424aca118c03f0c4d086e24b853e8433163c97741dd8622485a0e7c1c118f1066e32390a0828311cc930411f8836490208ec1d70cc5033e1819224804b0c4486f40218416) (ReplayFast.packedGroup 6 0xaf4505538f9cf644346cc538d884a3f1a9c5c2c112f140961df9215204a21fa2f7c4f90bdd4e26073824ea70f10bc310534f9fae4e1a9a4d34f26914e1e278835ca70b07fc61a4da59b4a44e474b5299914211ba446c88d253142ee49182b28477035c11d5063858628624a4d0bb20c608344a45383a0d211ba9c0c2bf157537de6fb8ae2a6ff01d448c537d9fce06ac7f044f18c7e12dc2d042af92460aba013c4f10cae0c648b0802711694dee24d84d4a6f31f1c9bbc4f509f2220a82bc0e704a540be03a81c3206530be38785a7185d3e2e160897c943b2c9c1ef8b1c8acb0804701455f8aca11742af4953819a415c3f74749821e3e2a0d0c41721f61ef43ac81a10e9240ba4a4c20b192d0af650e8953057a252250ec2c9143930de54d8a1307c2251a446cc3711194dd69648da8a6df2a54825536ba09600643b94f239e563c8a90fcf511e420f441e984bd243d4d8e1d081f503f207dc0949300a07f146481f53618966135a446c88d18454d7e07582f8a69f4d7c6d9826f1bc933366668d98a693368474182791d594d0e0738250a677467c7c7531d849e066495c5295a21606649a242c7864e0b1c94a531785524b54826863f08e240642f1860b21094c0e54b8a990f7a23d2663d2d1258532be9618ccb1a364b44380c2950e020c1256dccc702ee344256bccaf02ee33e24c5c98b15b60f7456b511f886e0f02738c0d701b239c26b4cdc11ad2362c4248dbc9def099472a4e219c42370c1018ef09dd33bdc89c8de69c3b091c0b5418ba2724afc88f8ccb1a3609fc0458ee9040638720c2c0430316061445d52ff9bb214f46c752fd8b8e22a43e352cb8a324b2a97dcaff15ee0f7c4cc52f984063b52979c8c712320f7448a52ef8406389a970d2e125db09e412f8e6ca5c3372c1318d8aa5bb35f43508dbe8f874d943e14ee79cce3bac77386a11c8d35466978db699df3544677817b195535460be81771aa14a9665b8d891a0236ac9528db4a57f480c0f552b38c22182c7a551e78362479a1ffc3c107fe0efa932c27723013de631d8f78a033119c80c4a0b9536499454d8a0b0586251a956c2510d3a22c2564c2bf15913c9e79384a283b3076415388c88f4f19543d3526585964992955cd3b1b4a099472852a78c764912952c17910b923e647d88c107ba23e2553caa712e60f745505277916e49da950d27901cf03ac07381b8951b2a6c50784c715190ffe1ff83aea5373c2c1bb52958572260250ec32705762872946cf530d064162942c9a1160a0f7c58a5281a4d6185c8ae527f878210bc30192148a9315241d744f789e613dc44384caa4fb291487850d78ca6435a93bc57126993c2e2798f0aa4d345749a641fd914607f26ebcdd7146949961608966a23b09f488e51618b2a22da459c46722c114c629888b2a49b10c49495203807e49328a9c38122a6480a64ac3571929356694b91391d2e169c74d421984321dba679ccf302ee3562931c2eb22cf459c1295261900e491292fc9b5057e2b0a92ec47108d2135a927d139213f00e484f524d806e00ec6554eef82ba44026efc6370c62171a1bcc37922b132361c68a4b9f764d148ac429582ee0a52522cf7720190de69a2837890c711cc43143ad875a3232512ceef2272377a4e4c9c9149629140cd8a24a4830b644f14ae7944e2b9c2638ae4a46727d426389f6a45f06dc7ca5225947225341ef8a30a43b248c331460388f2180a90bc8c7123a0f7c48a521587820efc21283aea427131c48e496d92da2a6a697d21304ee097c69752139cb609946a350039b16340c1308daa9527400c549811b12d5482e6f091eda2723bc27bdc4891ef63da28f5c3bf052203bc3f283aea3cf06b40c847f984c61fe2140c013050114fe276853e8a9315442a451e58922069a8f1c5470fc9050623c8140848f179c1234b258c922c922dac51f0b6947562a391d4901b0b4440647e1850a1f82853c54f214d04960929276a3c3004c23750bf897a18fa336c43d217d0076189801c8a531924294419d89de06720eac3110cd902360ea808ca077192481d51dda4be432a281c6490a05167e2cf921c9e3f0c0478f48a589d622928dcca6f139a0c0452e51b384ee09e469f519da33e3eba8c2c223249945ee89783bea2d705fc5455169857628620bfcae915ce279c4c68ae1037a05fa852d2132149458e13c82631b214006158925709010ab680081d90559454620983b30821198e92b8662a00b40144d151479b424434749512b9b4244e47494247848e0bd2894c99f130a26943dd8938a24f34b46a28db304ca395a888c5e50aa52ac623d83d494c329840f68ab0a203027411240e9877603a42a2505da0ba0f02222c4450c7d066e180819aa1e736cc89c8ebea1c707e43f150df83f24af286bc5e10c7d38ae31c861e8fc74afc3f18e2b04023782619c87118350816619820b040a359a619cc1b03fe30ca867d0cf21ae36dc1058c7aa1af08341088c1aa19f3a1c6cc820f18b942ae8558d991ace081c6db50aba15608340ff8e18a193302468c82011a01430e24792dd0a0d43067d98c5ea1773684754820f18c930de10581ff186d1ff63fe90f4a157380c1018e86a14f0bbc075825282c30be40b08b1b05e942962408029037203ac15a4eb59d6a06e2851c0c1224d3abe148901704a5368e6338eaf041e))) (q (q (ReplayFast.packedGroup 6 0x18e4793497784be09e462d820f1ced24064bb80751201274e3198a8891b7131c7c9485f898e14a242ecdcb19120804714483186ba209e1a283948dbf330c41346a183ee3db485388908bef285450988d913fe137628c9372864730ac6f682091aed04fe6158263182d012609f8049045208ac27f807f062a0c5c8468f8709ba1e947f88807082a10941db83b1250249ac45986030a4a0d5c12a82cd050a3c2445b8fed02d6168445d83c300560c8a2ccc31326a51586472830111b50c8e19189dd139a23544fb89c325e227d2191c561146e28145198a3b14424d5428c830106451586663913906561c24389865d0e5e1c0c2b08d89223236c22b0d1b915ae217c0f68301157913762dd908d116e49aa241c8f5153a284454c8a5314f2191405e909688b72a744e9830115091106687827b1bd904fe0248229045601fc18a83171fe23e1c3d2860306ae04fc9a390cb108a485209fc7a511664134403908d084a1b2c1c783572412180c7c38ff100d6004c27f844104aa0b4c22d80f300860a0c44b83b318aa05240b582d71e12144c24184dd1462489450c894d11be270c517843d037a02fc09f44dd89ba35a419487090e261b6438185611b124b3c8e18db08ac30c14183905b0a924a1490b92fb0c8a4a322a4cdd91b0637543508d8e89bb44e47208e2119963c0c942921725f64cb435886ff060a0c1c82d85f72519116e12a84ff24fe0efc14883c3225e0b5c22d421b843647da22dc45b143228dc5198a3b147228bc18885870c92145c21d85d709b9116e6c08caf249e0cac38487131e7a1974381885f1b5e3f3c6bd44419f0e0b5442292f5242901262208049059a004c1158ff1100e0c5418b82d1262e116c02188451ff60edc2408fdf00ae46b487e90a50c7616643b78f7488b71274009839525023f34287856b0c464aca220c049059a004c03f8ff1100e0c541ab90cb0882010c4228897090206140af854907711106024807f06ae432c1688ff1059a01ac15b83bf0782116c150844088b71f0c5494441862e08a411582a502821ee445b8997233e0ebc21b851123b910166e78cbb23fa35fa14acd77201a374a0ced233139a23544fa879913e5062e2b5860b096e1dba024d10f00fe0d5c18b819d05a6439c12a806b045208ac0248285051212742be856d1ad60e549a69289116644b445b838d0b4206dc1e983b1052a44e40c592c2852b4a944ed8295197235f46818d8b05b21c0214ad24f1062328c42e8cb2831744e468d818b19960a5422d845d09161b2436f8e6922f23922024d10f00fe0d5c18a819d05a6439c4038ff104aa01ac114822b1ad60e5467d837b021a0a0c7fd88970092016420283b307a603b49058de51c42121c89c83291ade373438484a722d9101612a83b91a0a101422083a70c6e3322202c25501da34348798e2107da101410d83290e121c4c38787150cf21df470e8cb119de3ba471885611b2132c665e9133196133be01c817d19dd38766ea91331b05343670e83ae9a0b44e481b8f032586332c99685ff02fa1ac437f830c99f7004c114822b05220efc1e08141225e47ac75787e5086e1dbc7f081b11fe9217e1828ad71eb6341465d870182ee1c02418c32b0e2619e467d817710be20c267dccfb23fa34326c0d1391e064b0c24a818a834746fc73a900306561c4c33c81a3196e29d46c041a3a37e400c19587130cf23b4c13081a302f6364273ace751d753af65298a7911ea28449788a98914b22948d24ebb9a5e458c8044e759a5e09dc73a419d80fe0b547f88807062a0c5c1ab835b033a21147fd889700ae057c72f83950d9648e41c64d699ad2370a720cebf1c223aec72a88491d79360689180af01163902677d123015e022c6c0419d85aa0c5c72f819c93b733bc89c924f06561c4c33c89db1da7341c7698ca2a37f480c84f9002a2c7099472a88351bf1402668c8d01106a35020d1c27704c2400c65981a31af13b4e8df8d0c9ceb097c68a88351a5127ee4fd82ff13c9262e18182fd1315067603f835b06ae201c03583c1033a395c91c8415072a0e3405c93029cbf16ec93b4e57877e06643e14aab94b223fc5558aa91e822a026f2cde522723bd20d1c1a32245330e8b18de904be39d2543ca871986098c9b34cc39ce6097c6f24a879da6395c1338db293b32aa44ec8301150d2a2631b863b088929d66da8d0102f232da4edc17702f6330a495cac314ea24ac7c849af93b62aac1808a88934f25f44d389b7130e40244d74d27a2723212108c20b0422379a209c5e5082509d62148fba84bb397c13a825d1a4d397e6a5825b1cbd4e0e251861a938b02644e24895912a4e0a9d3c0e31161418e51c906312994e9600c80c701cd0aee50d8a13057625429d1c38503713ace7598eb90bfe3ac22f7c2ed0bdd40b6816915e9f6f02447db419b91c22344472819b11b54e8613c8e9aa73f00e44a24a09833628224d6c26304f6349245fc63709810b1e0e381c1117d0af615e82c7141520de019803f18310bd620e8836848b26b44db83db137901a67f782f5048a0be401481b1036601a29cece9718be083c6cd539ba2de49629ccc56b0af211ba9cbc42f25c94e5605a80b30cc54e4e45580b6a71b1e949c64f7d89223df40f54a0d9426285c4e087bb14194e465088a21138628ec34b8a34a2bf0a348af8292857b) (ReplayFast.packedGroup 6 0x44e47818cb10b4e0b7a230ca8b15320e3c1ae84c70a56294c5488333113a1e22015c025069a028c8468431005610164e18303147500ae0518025069a4234212843108ae1154459804904560b5430a802a872709e410dcc9f040238d20bfc27900c3083c1018c3e805721543f18603116611240bf838f06ba1be401582a5054618fc177806124ce031c1a991cb01060f0c7838cf704361c4c38786790e8602ac13f83e500ea0e4a131cd7f12ee098c09f8d630412364a1ffc60f1b6d0d3601288a5014610141a685bb0caa49da1a6c0a3080a19542d18049045208ac6ef92390b8e4bd4451858f069a09548f584f105061a1c5fd91390dc61d8c7628c6f08c20ffa343cc1b1b76362429c83fe869b10146ef80a30caa48e445185c70b1e4414012804909fe120c72b884f1c164a8c1a64405804a149401280490456180c20290d5050a0a2412a84f10e4a0ec487986871b56306c6808db1091204d480e4725a1e64a94343d1390dc631bc72a86871a811016202825509e208ac01288b300920b340fb92a3147a1c943078a388e4b2fec89c8e1119763b12371d139041e31ba202c0a3004a012418b8f87080a2a6c278860f22723b142d38ebe880b22cc202861583ee0a847cf884f0f85183e6d985a71b7513c66db91391d81101695184f11472156c51d434d9cae3c74543834d1b6e359c25384048abb080c60144f18db628c21ffd2af1b56360472a40a381460e5a072c1f903ea12e402f838c8147039416980a2805743d401587c28147009445280e505a20c5c18a84f1004a0124114822b06ba004c27f8603072a397c1c3838906860d1c6ef80df271204b40b081b907fe028c2418a870aba262c2eec9f905fe278a2aed2a3272113c607282d109d307d47f2900a8147042c08386cf014511f6061838c81cb03941cb444b937a10744a144078a321db21c9ccef181e080c60042e186060bf456a40e5804a1494072429583da428a11bcb250c8e193459440c381861f02072c025009208a427f835d062a0a541c984ed01ca49ac301839507120e041a180df05c24174291823704aa0a0c6e9423785aa17dc11b8a8681cb0e4c2768025269a0e4c31c829500920d7418b8025045208ac1dc83c111520392202cdb7152628c460d85a71fb503960728013072a39941d7919f080e22bc051810f27210e4e14a831700920d7401284ff0432180c1ca834706864d3c16682a521aa148c54385f6852b01241ae81f9072a0d0c70e423785460bba10cc8b7259a18fa012d0650049078e88a855e804b00941cb419d9c220804637402b909e0d4a012c19d0026193c2b8875704321dbc3f3850f0a220124114822b09fe0d541d482d3072a0dec261874d086a1054009868f0ae2168c2f882b703c60c54168852d0a2a0e2c1c180251bae112a012c025005508560de874a80572a5c54c8a5311ea3d0453c402581be14cc72b83b324ea213c2a9802b0d4e08dc125814905ae0854012885d04f236fc3928d7c804b157419587090e26197438182950612326482d92f3072608040128cce872733bc8068c8a804b01d40648979004a266a10ac2151c2231bc1008daa842b15746748ecb1c8a13a46dd41e385a23f920cec19d0c2e42340ce86110c16004c2879399009222844188396833b41940f186150c1e0e5465781e30c2a06742f88049002608ac1cb835d10620e1c1a181f90ede248c299889f042a3af454d4215950e148c95188551a4e35fc10a803904c615742d38d9283c706741dc839d078203940f18ca310c6136c1ca90d7075e4b5c16a434da21a3754549421597f625dc54990f10e261ad410a8edb088e31fa10ac2670aba169c72d41e38c6a11f20cec19d085e19443d2923507724a3c62a81ad021217842ee83af1fea4c041a68392833b067430a860f085201241148caf072a0e5c12a835d06860c54166838707120e04278887f113e03b46e9419d84aa14442f88049045208ac27f82b707720e741e0929302120a0c6068ca309863d847c092530966218c250839506f6435c1d783c3033a4d6c96d81e30a561e0c35f821510ba30ec3718dab197235f40be9240842b44e410a8f3706561c24389865d0cf20ce42028dac833b43cc0ce8a2502fa33b489c8cc08dc72fec24a81eb222a208a0f1ca451b8a388c7718c8317f6080437181e2948b44e46f48d71184a373c522922a994701241cb86531945387607687e29bcb46743dc48c98026065c78c8f13021643f40f988c89bab4434976444b946a112c51b419d833a270a1cec6330739374e879854922723b9a6e6c1771a1d15862b088d09b5f0d3484a4d918a32145c5034d8391221dba6c0cbfb109535fe9518977064535ee20193a299334cbc64c82011c59349e549885d04c630ea2aed1f109261572686cd931ac6082460b4d0589324d82491c04900261444287860f0c2a248c31f92cd24a60d7267dc27704f2355a67bc85d04f6346a61dcc4f1bf608046c54c35986a080c6424ae789b641ec2a18ae7187533be61f8c35265e304a664cd27184d330e56989f706022c62622c201188932f6459912d082532ee2d392b081470d1c1c48381014532c69a58e24995f22847c04ca390623156009851109461872549cdab1caa099c762454f8a9e4332177c1b905de4d0a544c48105692a160bb8cf6946336ec8868ec493b7)) (q (ReplayFast.packedGroup 6 0x120a0cdc19b27210ab644e82ad04de09ac6f440b1802602c432b82e30a1e144443e42e38162195c18c81af0d8a180c2e684d1225a0b8a3e2c56b0c1618446c1478384d64e82376c243238e3c322f3d1410dd90bde2f382f68ee70274931476f86ae454a3a4c05f03e90d262cd83488a4314846d74237889208da19ac321066919fe326867e8de317948a846e9835621ea367c0970f8919b6188866c82d3097c0b446cb893a1bc230ecf612015183e121920d1e1917de2a5817d02f6329a2eec6cf0329167600791ce8aa3042c0838028849b093c9af824c8a9f064c0ac815f075d152e69a8e8502f23362298c0e3241a153c1254529948e286c161895085c7004c2c588b882c30b8c0b042c7838a0b1a26ec24f049a03ac7f04023804a008a158cf131e32413c0ca4023856202c4086802285630a4c058c0250161058661b85f681630ac40b080b10a4a2a6c54c8a11098e36920b0c1610162008c15882290c0622cc8ed86330c62282c3c181268563008c058860302c23c348e38229219a18c48ed42ad9b6a09cc76b4161804608ac0cb843102c1090e121825190be09446498d0084a309bc1368d12848733348d98da904f633fa0b0c1610932008c11591e705be02c430191db0392265c31993430f860ac454d82bd0a61058601182290162144c27690cd251244b411582df0c0622cc27f852523b6072431990ef26861dcc3e182bd03ee2a6c6ac85f7192a4af2058c02526e2008e0b082290bba00940588603048609449c88023233e483421b83a11051094612180b10a4a22cc01281610337213c814819a848702c40b082290bba090c1289390848702c429288b3004a058411485dd07b23fc482690ab048609468cf911e8487180c12887c308b5066e7cf92bc816300940b082290bba13fc329850f0a223f9c0d581ad1fc202c4009824307961f641ec8ff103360ab437488b083370af4125819a87974d8c1e5424389aa3ffc43184b11f2a0acc3ec82bd049a066e3e182e2816313fc2ee8161004a194c2888fe7037606b411481ab1fc202c4814850f002620c41ae83d9072a1dbc2518c55070e0e041d983431e96227c84785288163130c26a8fff24a612c49d382b31e1a0af454d80b11fea2a7a0b0c02502c217741218631063206b431b825509fe13741ca8a351ebe148c0cd85ed086e1ffc512424382c2177412184dd8a4a0a3414980e304aa004c1ca83d900863ff4403807b06ae030c02c84dd01da49143e4863b0d96325226ed2df22550f6686f835c84870584292828d0526038c11485dd09fe004c1ca824306ba010c403807b018601641ec84370d960ee464a92a71f5d0f668cf87c90a46066a121c013068e0d0c291819b1fde1d220cdca350336272426e860e82c33f9c0d6822926fa144414981610c6e40b41598fff1ffa08660fc835c82c33f9c0d681bb04524df432985dd002605843b7915f0b3a224415941618c3a17c4146889f0a2a11cc12181f70aa2152c20a8caf04aa13fc10c83d902c201ac6b588d325be1fb2469c3db135221447828a3f158625f41ef8abe91730e54452c3550719228e6cc91391cf522767888e8490bf09c413582731a951fb66d08ead1d261fb475145dd804a1b12298cd590cd1097612e926c888b18cc948435386ba0e3c1a943cb8a62276c910844485c72a6c1718a970c96177489f875d10be1cec72c8aa112e60f3c1e5807513291f6629185f70f831f043ec924b1a15098e13192a286930d241e848578a2e14644af47c19a8a2e046d947b993d627a41ee893688fb11f41ca4783a19a471a3b1c63d07191d366a0827d1d891d2e67e91191a11058e0b184128e4b32cc88c8cbe8ddb004c8b786ec831718440c546f987721a1c1d7452985c612ea1edcf170a520f6c4b245299e2e29c453944539f920bda058ca9b152e192c229875d0a521e6c0588a7e8dc7313c4258c888d0f4a0c1e045dd91b223f442f88d30bba23ea140c1c9050119561dc87b9150d18564fd82fd251517760e0845285c30b842ee460f940228d450489be8b23320c89c8c2480172b3c0058b1287b70f6c1f089608a9306547ef91008a5734a488c8d4c897711848868ee71d7d11862a48db2824711cc7d78122880b00cc01e8c008727180c459849d266e4a241c6434d816602d401442ef997a10da16fc1b3035e064210ac38906b905fe0cc83be82c308641ae402ba33e45f41bb4025804a229401540a385460a9417781b5037101260bf83928057028c01586551cbe028c015834d004a012411482d30caa171c2ca85910b1e48e46ef92f5220a058445c8315211a07dc212821515060e3c1ae9025109e12ea10ac263080900ae1158049005608a401280a3069a49a4142924d093a155427f82b711664d3494484ed1e12423422a8425059a18fc0fb858319862b9c1c7835d05be085458b89f506022b4210ac649098e215c2d9402b804a22cc0518229009200ac115924d211a109412a82cd03ee2b9c45981f7071e0d748d0821514720b7e51789c3262a237c51d8a33146e253450c80bf0a2e06fc3218f82842b0b7c10a8cc9123a01d44d14215a46629b455d891d1346085458a42df8fc6118416f83230b4e35cc61381ed120601d44bc44618fc60b7c1918c1f0b4e2ffc6c28dc70f3a1b0c915402b8056284402480a300562a6c27f846085bf) (ReplayFast.packedGroup 6 0x3cea302c8191469175684890928a9b31146fa44ed95ae359a051c89f01450f7e8d6824282cb05947f042a98c6e18cc44882a8879b23645098a1521c227fa172c633054a2c6a16dc65705a2211a167c1ed14b907564f6838f13cd007621f81190b0e007406082db03a907f67ea92b703f9036e4e983d081934c14389407989da220a02ac0551c02365c51e82010406316c9048e7680cf019c49d407780b601f202acd9700aa316c7fe82ce80ab153403c8e771b2e2e545c986ad0cde111c355865d041e00c424581d1063a1294027807700aa0b948c6911b0196032432485170b0a0f7c08d80db0f121db482c84e30d52175430240db8e7a06a406d83cc8d5b365c03c8e77088e1aac32e8031172a2e4c66b822b044e39e471b84e703f239bc18e804f00ee0b948c6911b011a070c05f811b21b919be0fc8e6e8a9b01e473b8d9703f239bc2a68c5b00b6365c7fd82cf8f860b3a2a6c48b041e1ab422342e58916083c027866e80f301e412a8d97059f44e4736407980f2335c82580191cda0b3c2a6884e859f29146cb407990ea316c03c904b00c612d40fb8a3f1cf23e0416782e4947f09546cb902b0d661c447928e6c80f3365c0188a3f1cf207e45238e6f1ca6082c92486b30ce201e47394a47947e0294116904b00be12d4154850d1b2e0c5418b936f013a18f4736889b109e29163e19138947f365c51e820b004a394a51ecd97221a39b233ac84f00ae00343748189112502be0448f2f0cea1ddc7ec80af0602069a518c5d90602405250dc22709f9282e2a792e6935b26b49378d3e94130e041ae464f886a193a35bcf3d0df5193e2a792e48c4f008c03f454f886611f6011839688874af450843aba48a0eac83e439d873a08ac1ce80b5002610cc973849b0a9e063c31a8571099613542598107076a110c7c7847c8a9f4b9c219854f002616e43278397072a1adc313863e8a9f0e74973849b0026132c431925309aa27ec25884b3016a004c05992450392153c1dd4a018c664d024b0c01312c10e761ce849909364b9a1cec435140215c4973839d004a4422500c43525263c6478984d51ffe218c258937105aa072415a49fb8c2618342a092988e9b33ec3a64477820e030a0acc1b302b211da37ec30d00761bf40f54937887e145c49b49f9927a3da23a8c7511ed10ac600982b093d7316462685fd18b527a670d8d6704ce37e23e2ce0925b21f124f1d2970b5e16ac6f640a381464e224f0c46b08ce462a4efc19922164342430c32110c1276e1ab8396856b226c15a49c9876e42324dfc2d10741265608682d49317063c9cd497b82fa0edc61c497786aa466a4b2c54708dd258635b8df092bf139c10f4943807242da49ed203213d18d631a8e2a8ed713443b5493b89660d549134567884a0e9c2b384590c6e48da337c0310cdd09a61349200818f015c0634937817e0772154c2a903ed248e104924691f71edc07f907891db23b46568cf291db351467281791d9d1d363a68daa91c7309c09a8d0e88133c042048cf48bdf401c30d40df87820efc06f842b1ac211ec1d742b5a6860ad222dc89f0bde18fa170c2e108b5165e2cb86398c6a18e430d46058922410c92444099bc22bc477f42f1841a082c64241b5871a027e04f84090369027604e81b509f20bc20a8c1510f6513c66f78fb08337066c6d1440988120dda243cd5109e1121630284851df6123477c4485890a121c77e48d3827e306a123cf09048d22fe246850b1ec63d5a09fc13f04be09e462d489d9dee36aa44aca9d1e522a5a43dc4c714c120c60ff8e24905334bc9608d50903b1f9c6f847ff8c6618dc8d790888ccb124c33247c58f8a38223f6cac513be106c560416989ce05a2123c24708dd1f660dc80e70ee51f166f381ff1c5d1da60c290288e733e1415293448c3b241c30e88ec8d9716144bd468fa0b60b1c4f9461d83da238a2cbc61b117e4e0a296c10d0f5d0eae00f83ab1561143e865859689bb4b8454944bb8b0a24f2241c915118e246439c891c8797376c3b48c2087272a8c1ee8aa8868f17642eb8acc81e30ec407842ef927e24ec4a142e383ee12e47e390be849b089488080991d69084640e89188347041c2a64163886e3f8c88840b19812351c1078d00804f385c97c8db4804700940588027004615f4459856d045608a40d182110516127489688b3269a1b14009839502c60eec077824d04a6478c83483af03660d0c1c9424d91661b141d087970d9606ac0d881b306320e4c31981f90565058e1d884370b6a0d5c1a3804702c508462be8525093a4a2489686c504aa004c0878109050e0ed41db8395018632541c983d91cca148c25d41a3821a0b7c8f3899723b6072414580e70c66094c159861d1f3d009e00980b123b2134426785771f42068c149810925d20a3401385128347143c296419b8422326c1068c2483171a3c2e784cf18590586867938e816302c424e822b045213fc009819b250249a4287860b0c223f9c9b886c5195e06ec0d6818b07961f142b590bb057a13740b09287255634b442883db1352148c26392bb1c123c142fb89e08317004c814818b06b9066e058849d045608a400986570d8a11d418c81ab0336143c30580150d1e22849ae419b893a004c459934d0c064a24896889509da458444181f7049a066c17181a3093a0ec417742e389fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad43878365168e4cf45b8436584f24cb48c08b4a83cf2e2c5d88ba106ca1e1a033c06717de079c986435187220dc422a835083cf2dfc0f38b8d00ce08a45f741e786ce2f645ac8b4300ce2fbc5df8375179a1fa438e86b503ce00941058b9e86eb2d645a1853100ce2fbc647837507022e1c00b919b14262fb21b3cbbf16b22d0c298806717de0d9c39087150e2e1c243f491f5179a34145f64b5980fe14c6033802317dd0d967ac836c80cf2dfc1b28bbf00ce2f3491d87e880cf14c45ac8bbf06ca124488693310402083c5ec8b8700ce2fb2298cbbf20aa14c23f4c43f087a4c22298cbbf06ca00c4248843b1e1e4604100820b04aa2e1c5cf8227171a2eb4932825f0fd2285402a8bd90f7e0a84298436596860d945ac8bbf175a48245f69055249249941018a151ffa2e1a1b2cbbf06ca2f6404b876f179a089c5d68b8d09ce00fc248843f087a3da489c87b30e120bfc79e865d12be001c19d4365887e10ec27283650e2a1c2487842238046088c1164ae7a4122b9a601c35b072d2b9e59282b703920c6431988071806198c159939515cd300e7f882b7215611d40e49371057a227c30087c5030a0a2c149854704a6265c0ae880097ff2ffc165938a97ff4e044d14b9591364d0a275cc5f221a306200acfa109d600549444b93844e3bbc0c84b8180ca466a594c5df2109130684484c10c3d20c607d804c8bab424c2ea8830964b2c940ff820d1c652c966f582071ae92c6e73482031bf52c4e6628dcd1b6d2bce011822c95e343641d392d283b7076c9bc49e3883a07048308fa703011a7634e88a8919309c46a9486fa55a007c9d247d9938a08922a4c8070ba102062c38549010216da2a4c1bd20e1116e18a822915e2170c22d86390506232427a8515044e130c966838b0a1e2bcc78e886f071e1f6414180f3056e31e44278549082a2c6c4f18b13234e28d24f1c8c7120624644f19242963726845878b17236a2c12589d1a7156e267c4348a6888b717141418887274e178c22d4af385460a84916863c88b70a0c07182e51bfe4e9c39c845a95e30a0c07182e5062a2bc4151831710c6132c8e382ed05d618fc0dc838b095d2bc64318f1c95db07140de89f280172c4455b800b152d2b9e02191e6948b3e1c1ca49e3a5e6441490b47cba00a25aa3b1c0110492400237dd1590ec50c2e13d85fd117d000e16c825f09221804273830b0df61bfc79e86b1043e000c0f5467184ee00ec8c145258c2e126c292449984be3dc2058d37f146901366a084991a8e34040588c090ce200fc0268d49091e278c2388f69221a44e438487130e1a083438a86790eee34d45228807044e08948878ca905424d1490c87cb06ee350a3e5c4e50ee6453c629808b0a4e0dac3e5906e948b02c4604867123a6013411649e3816230248268670906b123c8b2879c8ce334646808499106a351a24cc0b124123022058cd01093201ac058910c893301ac886820b219234d425a8f9b096a291415081f6809b01346a38d010c4e302422386b30e2247d46a0404da41235046808497045624f40128d351812082c78786b30ce212646048d411a3201346a24525a4d61494944807884af09ac12b826d19f9101e1898406929f278c4a78da0959b4cec11644cda3761332564c497007e3c3c35987111e492b16306861311210a6e14d8d169587143c6f24ac1862a22ea55fd0cb05a92ac6044894284d317f413446c38d862a12332c3811f3909a616c826888c7199423187b281bf0fec7dd409b831a025c1fd9135013611e406f4269a2ea09a2554c4e501163ce4843827e950b0b64047895e82f72a140bd817919cd2a165428ed4954745dc2af4aa183920642410c5fd091a208254fc7091ead22fe2b18463117d2a7606b803502ee448485a81029527246c90988de9507035c80f46658cca47c22b1c48d0ac6404479244ad863a12b2539c2a71ed929c62b8881c94c3146452a4a5da4221d743cd83e10c962bb42c3907315e522de15f81ed0425222632488888c3f11bc25188b70c3d293615091d482d312440b446b79f9e1adc183424b836206b40db80e705463f84125424fa5723d44127416580260592464c4f5095d1dce2478f6e809b00cc02643ad88e60eb2374c1b30dd10b9631d82e480bf017c7cf40eb81d61dca19bd29311910cd619b833480d3004c034467f838e19fa523c2551cad190e9b58fe48bbb004c2ee44538026114a1d6c46b075900ae784802a8c5f0c4432185870c5d28fe10290388bef17dc2a58cdf02ee34e251ec023143f00944aa468381a21a0c3eb45758aea13442e648319062371a50acd571a26443450f8d5d241228546084a1f9a26355c8869139041e08341018c111a7e347c88782a10f852856100820b1a3e285469f46d79f1a1b5a50aca150932357a50ac4ff1a26315c9048c11006212d40fb82a11aae285438986b51a964d948c04a159ed2355a24cc4990046210a509c2092219197e027865f223501f603e914300ae01646b04063a282017c0318d6092ab1b141cb493b89ce18043d9489f913e255450f82c31499227e44f8ac91379227e16582c11305208e2fe882290eb450403d473d8e7a01fc011822d108f06240c188008e7b0edc403873d0edb089c83b82248e7b089c9b8847525264572356ceb31d163a142fd8e888d531914183466f891e) (q (ReplayFast.packedGroup 6 0x45dc930f176217ec21d843901a610840b687bf0129034e0338191177a01dc3aa86b501dd025600083c080ef004c000833b0322019c21d843900ee2d2c5de8bb9166a17ec9878bb10bce05b404a842116ba1d5435a879116e1025621d843902da060c0c4842111261d3c38a872f012a0e7c0698bb280ef09a400980010322040c5f48b3d00ee2d9c5bc803f069e2f4c04b87bf03060624083858880ef06440008be900ce00f41a78bd3012e1dbc5e387b517ce0d6c03b8b850682197454f410382062ddc0c88067007e026c5f241038322019c0818b4116fa00fc0f3920917d5040e0338493020509a6033849300020cec0c88b5716a6040e98d87530e1e0ca2077cfbf16e1026e2498751263500061b38b71013600040338367176e03bc5ae843d08721e4435586b30e2a1d1404a85d126222cd204ac097012a0d92077c3b300ce06441b38bbd176614dc1cf872f0f1e2e843d58b7081370d9c0338191177a1234000843b031e2d745d085fd04f6026c5d9846d1e9d026e1b3806700022e840c78b5d03222ef413d816d02062e2c1348b91016a02cc0098187031a026c0778bb100520db403180650e422e0c5d787170681040e13d85fd087e10ec5b8803b1ed63d5435586b30d622ecc38a86890efa037c08187ab176200248ca43678002019c1b38375167600cc1f18b6507224c7c7ab8bdb0e120fec32e8fab0fd20e045e243e3967600cc033931f26410dd61b3800108060dd459b87cd165a019c01e81e7167e10f421c8f57263e1c3c59c8743226a0f8c2d584f716650dd6033803324560dd4384931f0cba1fa41f3849516c245cc5b144958f9a2f3a201c0670322100c0198375069e4c7c993440383222d041a7803f165d0f9e5e087cd16bd0e460c88be516ca2f4401e834e86cf06441b38be50002004c020806707ce2d9401e931f069e2f6c1c88bd087cf01040c7916f02224c1c5bb43678002010403383e7031e45bc088914304aa0d6c1ab913916e60d9c5bd43e787ce06445b4840316c24c4c38f91fa8807000400980410bce026c1df43e780ce00040098041032203cc01e931f03ce01f41ad8beb17be0d3c5ea83918136179a000c33b00ce2d2c0008b45007a2d440f38b5506ea48245954375887a10e4915813523510d3e989871f0661000619d93230676019c1cc8001073e1ccc387922b00fe2caa19dc06706760d3c246837500724c647b4870f0ea64c6c1c88bdd08720f9c2128ae287cf10ec570439186ea019c1a7848d26620cec1f3840307220ecc5b04403807212347b4870f0ea64c6c38986b516f24cb45d243e780ce0d3c1ba8039091a3da4387875326361c4c35a879116f2019c1a7833b06ea0f9c2fe848d26620e445d143e7807212347b487130d6a1e443878753263610ec21c83e716f20fec586842f16110f9e2469331117e09ec5d1437586ea2ec41a7833b00ce2dc42018bb3073e0f9c39b440387222ee498d875507cf1ad49968ba0872310ec1fd8ae086eb019c1a7843f231e1c8c3a9931b17721ccc1cf8bb307662d745548ba086e310ec21e8439267e2c0a1a0c43f087a0d021a7c191069e2ef21b3c43d08720d9a1a7c33b0322019c249803917ca079c9988beb17ae0dc45e5834f263e2f821b8c19100ce47c4384865d0fd201fc5a0434f887e10ec2598381069e0e9c575433b83220cec5de803906ea2f2c5f2819100ce079c8f88beb0e120d6c32e83e68677019c246843f087a100c1ad835506e22edc59a8baf009e0cec38e87190d6a1ccc3a1802d087a10e41f1839f0b562ecc5cd8b7103d647e4100825504ce2e0c4f88b9086e3100c1aa8067091a10ec21c803906e20cc4998870f0ea612545e0839126360e3c5e383fb1611125601c83310e1a1ddc384865d00ce1234998837108060d6c21f843d06760ce43f4800708be2cdc4a187b30f5205b42f88b3d07220e3c9ab440380ce123421f843b087a10e42018bbb00720dc41ba833126622f24384870d17aa19743bb833908be1ea45f383fb07220e3c584440380ce100c01c83750662079c99487088807019c21e843908062cd41ab8baf06ce2eda201c0672332111c5b843e78fd22d021c8c43f087610f499a8af686eb0dc40338493266200e40c8843f08760d548f883910e1e2fac5ea875326360e041ba8be68723019c24993310072064421f843b23e2079c3878be517a21d4c98d838117c60dd61fd8af886e3019c01c931f03222f8419887090cba0dc45e1835517be079c5ed4371a26e1fa45ef835b1671000621f843d169e4c7c1cf800100661cc4595871706ae0cec5a643678b4e311c89b436597160db45d841e7887a10e40f3422993a643b20f3cc2f23e10646115806703222d2c999932f16910646033836506e206445d0802506cd0646033822b06ca008c1b88037092a08a499686b30e220dd41cb8025052606448fb81e68323115422b827909de100c0c8839122722d721c8c43b087a05dc4ea856713ad0dd699686ab0e5e09e41cf913907662eca1b8c43d08722dbc0128b7716da09bc2d5837116b60f8c39f872f073e0ecc5ba4371887a10e40bb813707ce1d1c00243658456019c012836516f20ab489c8bb886cb0094114836506e205f45a5932f26650dc65d08b6f06cf21345cc436586ca2e845a48b8909262ac21b2c43b087217fc21087550ea6) (ReplayFast.packedGroup 6 0x24f419587090e5e1d2c19587090e5e0d2c73892ff074637621a5c32b0e1e1d0c384872f0e1a0f9409a834b100e30821a5d229223211746ca8d79196602bc6c4404b84aa0b840258dbd1b8235a46e187fb239a3072025c04b19a233543638ce28097292412a855502ee012c7618177007641144398fcb1efa0d1c32281350c0e1eb434087051ea60fe457c404b9dd62ed4779804b1c8d0b866558d031aaa14ac8a4902a849f091c9a890cb0721091e1d8908c82cf0f4c1eb83b1154905467d58a1a803b059c2bb856d0afe0c840c88659211a3e1c1d88013069211bc26f810520b60d247a88255071e008c362828509aa487c0a88223003a093c879401d820a330c8dc801d25a2327442a9139273e131c589415189aa041482d801304aa3eac1138dd3048e093c66191b9003a327414c815105c226120a8c2d90602054461d42e195962b44817890a803b28dc511894d144228bc51d8a190c8a0072127c04d18664a8c09a894c82cf0c841c78659211a3e1c20a83b1002604147a8834908660d2c4bb83910ad249441278167243e06c486282e125460f52219c3b107524d44813835c87ab28444a68a21147642e450c439185aa1b12190c3910642008c9cb43218f4a06b47fa80130866008c42783210f4a06b47fa8013085e19441c780230c323fe41eb8977093d0e463d281ad1fea004c0119235064315e42518390832310940c842e99f8e2282002c137000903be12a80ef04850a6e149829101ce0a8c12941a984ee09e450a4173807609dc8a2416f914212dc1ae4155936e2c748238b268097036419084e70922022401b81eb1f7a41147be88730d561acc35780bd0c8a3cf40aa8677015e3f6489185d902f205cc0b786070f5a1a040d4804b01a108f639a823c825305340d486f705d103267b6815f05c501f61ea83d1025225da031c6cb130216344d54033838e1a0a005cd37092a002c69e803319fe149424640339a7612240198ca7001634f43138c0723ea1c4c35a8cff041e47e2019c493001701f4603800b1a7600cc67f400b80fa301c24a800b194e33fc88682011a2e018c825407d892a002c65380c91a760d6c03e40c98016329c02091cd09860322081c3570205002e0058c072412002c6038cff1a6a1254886913923de0a6c12a82431a4a151c826910f08ce2b143fb858080170294005406780ce15ac3014495892a1262005ccff194e13fc43c8d37221a0cc489c8013041e080438982431a76345c35a849b1ffe34d41169377001512662fb81970209125669c8d37045634f41138cff1a6a348c01f893a892708ac69e400b892200b40058f6b0932345c50a8d25096a2592246c2432271032669b8cff05364432019c03301920cc2005c49100150a7e0f687a30c560a7a069c5b91e16034a236c039006600fc5f940e18c860382234c54f2111075630686130c7d041649c89f503aa27cc46a81050b46270c919819e83ab24e44fa88d5020a168c0ea4105938612344fa88d513ee124c49c83dd13de164c4f3844915da193440d807508da27b428b8f53017e1a043de86570f1211a4297849509860412236c939091a27d424983dd13de279c96b846c88d3119c234876a892b10544088af1074e0d242f2449391aa270c246844912722bb44fa864d21f2417c4e6448d93ee27cc24689f483ab270c4fb902f03a912364e186c511aa0b4449c846d93ba21a44e644459c1e3ada21fc2071aed10f6448920e887720544d34407a40a101a21cc5fd15461412210c3b911521be220fc2cd0b3d01960c4818300ca004c0598550881f40d43db440da6c64af2205c0570719101e31f85e5253503c60788290863b0c6c18e8ee0880700c460543e7816a011a0d2c6f12345067e0e3864b00ea0f84165929f21ca408c31681a5033e436a1f1c00f002e007c4e2816523590e7e7b191e4872319448334249803e092411243818936228426b43759e5a43e2000c001080d0dc6000862e86db00042cc436780023d0a1b2c0010ab1077600081dc86a30004547434f80021a8a0d4c00103510d06000866a8677000434f422980021d9a0f3c389037103be05187c281a7126c2a0846e8137025c3b74079893612cc26940678026162c0338471096222cc0f3860b0c7d019e2c5849b09b201e4237400b8062214a000c00b211a0002005c001084a000421f843b15f20e3c04d4001887610e458480670002034c1d8843d08722c0c21f8afb06862bbc2da888b000210a41d4935104521f242bf9207268a002a069c43915c5019e1b883bb01de034c0338001087a10e41db83b50816103431b81b121b22c0a077c0d3087610e458440d3800210ec1db80d3071e2b8421e819115bd034e00083b7087e10f4069819115ed034e21f843b15f1019e0338001087610e41da80d3067603bc1c083d107a618dc0d8840f161103be0338001076a034c077833b887e10ec134838115f206462b38633032109a61e8844507a5034e21f843d01a62bdc1c78ade83cf12743088512832318c45784103870201741a840ef887e10e457d40d3887a10e4581409b88761094570409584ee471203bc49b26c1019e1db800180ee0254019809b0002025403b803301a6019c9978ba48137019c2498f690e1e1d4c0c8843b0872026c20f85ff1751034e0c8806716f2026c5be409586762d2c0338191177a))) (q (ReplayFast.packedGroup 6 0x2cc00981830312011418b8995090206e40838013008a030c522437d872a4b5c1cb43738c4a0ef21b8c85905210dae012822c86c717f418640018d0200021b0cd1b04ee4b0a0cfc4c7033d0d7e0d88a728697074c256415983620562018c03113590cf60098a70813f3c2c04f4335807e100a197c01f0ec50cae23f83ac82c711cc0b1432184aa195218ec0130b2d0c461078922836b06cc0da41a1838e068217fcb2510d9056e24d89fa82b3056c0ac418b8aea062a170c2550c1d070622281c1041a10fa14bc00b052e08341038cf8852f343c0ff8d1c84d3415c14841c1a0fe37b20a9c417089d01ce4b48a0e80a301cc4cf81c1134a26843f887f5118e09a414b895d0cfe01448308fc1020a4bdc0a98df6852f01cc4cf81c1134a261414b8105225228c44f1821711590a5e13492f7134601cc4cf88c7038e07044d0894d12ba131c28c8799131a46ac0a9c15301d909a61348073133e231c0e381c1134a26843f887f512ba19fc028906121f63f04082899d082a4a542f68f9723d203b2134c985129a07044d28073133e25ac34b810503920bfc46381c7134219144ae8519017a417c87d8fc1133a10540af88af0326029440081a3105a4a8c34084c30f123cc2039c80f020a2634134905b118e26840e089a50c8a1fc43fa838f211a266420a8517017e25348cb896b06061b14168897912ba3e4434a8f050da21b547d4877500e61b9c3968f990efe04848ef80a70cbe3cc2134c9a3101e04144c681c1134a26843f8838f118e416c4cc8517017e423420a8425133a175c0a7872b06c60d844a69033207601cc3c487810f0a1c14396878d06e20fdc1bf850312f20ccc865899b07360cd20e0c94d1342070426389a304d226320e0c1c1056e268414b89a304d20b442a18979118e257405e86bc852f0a5c188899b0b0a0b82188c9a112ba14640e085a305aa231c51e9065133e469c20a82fb9f12167a170c9a112ba1924170879f0f0a236a170c9a1147a19242d181c1056e16dc2d9855505c218842178df6852f26342be82e0838326840e085711346131c2aa86c5133e231c2d880ed12ba0e84978897883831b14463865326e204144cf81c11342193451e8297133a48f482f895c85c3268413489a3118e28f42638621082a10bc4cf91a70a322572137c51706cd09a62b88a3d0fe620720a9c7f3082a205485983a70692442c0a987cb0afe0ee20a9c81502a643aa12dc4711e16104a12cd1691421093e00582771d11091e24484cc847f0d943b2423d89ea13e444342319f8e05ba115c56903b5087e8c48f1b1fd1081630d930a832311b45fd8f35183900d649e9203197200d468141678b2a198a0a9c5e523d105467a284fb1af504a616982cd0b4104060268a7504e2152a06cc04d250e09c412d8d8881a701742054015840a082c15b90cf0026040400a887104aa096462680d901a5005624d84b51ec214fc00a88828203082c63f827310e103de1da8c7481c3065c5f8810481a712d424d80130a8e11bc02f82b726f6135c2dc85bf1106034c2f588a501c1036625a849b0026151c23784df056e18ec0fc84f5209613cc5618643188600346398c7718ea0b5c834808f045a087c37486c9009a1a24138803b222d02ae102856518b9020e8eb903121e1014e1128af280a319fc87c404f8c6618dc31d90cd116100c6137826d142900b6362802d18ca300c1cb80231d563aa44ed8e9d094a3a4c244839506f60c746d0912b228e43c442d87090e161c3402d865d0cc21ddc3b88339000e014401884c700a6013c5884053a1e21c343bb87130cf21c4401f81d11d521224016805323ca38f41138cdd1d06250c055817d0f79014e0168c6500b6095433485f10a021a9429985571d5a1604027c65703f900c648d8b0f099212ec284402d805a013c75582271c7a139c7498e831b4200c489587b3269209dc300800b076e3a9a027c22b005b00b401180531d5200b433488431c0e01ac4468da11d2608c4355865d1a0a3a748a6900c805b3aac6d0806b1d26451c44682012256337401683310e1a1ddc38986790e12197479e80531d52368424881d10cd22e7442183551d3a013c04180d9067a117c25584a90e36141c32283670bea3a0a06ccea106f60df48f98f451c79020e38a831b005a139404591910ee6453c8c7913106d6196c06585171e620c0c07b8153083642f43c44053898601ac4a49146803b095416a400f801e0d5c84683b70039012e01f8404805f00f401d802e801f091c009824f0afe036c0b381b121960ea47f5800f2152094a007c2470026093c2bf80db07a218ec31b8269076e10c49a8816721960c840c8838f00460544082905b0026036c12a83d10c7618dc1348455082a06c40898555071e008c1e1800f09fa085c02582e11492020c01d80d9025204046758eed1dca3b7c0298e1e825339ac7308e6319aa37ec029c49100a50406082853d047a446418887370d161b84080823f05ae0bec58c8aff123a330c56c80bf02510bee0a68f1f162e2c34580891f0c92176c49b40d98362229a041c8a71ad1012e12a893d06561c2432e872f260e1c940258d0902ee36c2025d1191b2a363467e8d8f091e3d6c06c832f1ac610f46c3400f820a416c00980db09be0954134841506920e3c011844907860d7c7a2837305f6003c041804b2272) (q (ReplayFast.packedGroup 6 0x6d20e5c51f1149019e2bb8066826726dc03a892c80cf003c01685bf063206b43628475024e3f942dc849b026601fc26b80671f2a01cc3dc9109001e00b4514807f103e0c0c81c4133801e11d4011822b0266002c9cd822c826716fc2dc800f0026133c0c58f0b0ae200b418c81ab0d8a11d424d8133082a1044493813506b601da099c1271fca003c00984750d8a16fc18c81ab099e008c11585710316137c2dc8f0b215244942d181cb026608c47278eb11c7e098416c8a9d135e294487088f08463003c00984750d8a16fc18c81ab0ae2062c2dc849b0762096c21b422f954e23e48d390f714c104ce079800f005a130c7018e391c963a2473f808f02663a141d88e7b1d0200f43838945109220d4384822f0e2a3e8c1b44133801e126c20a8411124e0d6c09941cba24a003c24d81bd1c06392c0e58e8508221fb449387dd0da603ec4f241cb81e6003c016849b076239ec740803d078e212409983591cf906f630a89d8836b0b1c0b88805128226ec28d898882e3215c8d5416980a2096416282bf14f1056e2dc800f2211049e2dc800f24ae056c26781270a8e1f1c2bb85b9001e16fc31485b90b7e003c3218319035642a20adc5b9001e126c42182b3035a16fc18c4123826a014206dc2871e99031633d86811f521e2444487d71255003e062800f0026170c012849b09aa494c26580db211a115422b815b1f863ee49c683b704aa0b5c0e590f281b7031484680251076003c24d85c3099603141c782271f3a494c009815b076e1f841d8912702d10316012800f0b86126c26a84b30996494c091828904aa20ec1ca80c521e608b404c805305ae072a062c12304aa170c24d84d5037a003c01280c521e612cc25884cb24a60c5c1ca81b5059a0a1418a80a522de450411382f301b604b40dc838502d20e641d8868f00a2041424191b9144a2ad40b8836c82d343cc23091391cce3bac77981691c8d072e0e591391a9e1c0467641cb9bc6370c6608d0b091e09720dec57d024720ec06285c3004a126c16a83171ffe406c26a8fc3099647742f185e10c1a048c1dd859d27362ca2078c0f1119d056628c8fc5234e3ea40aa877f1e6103c649683e11265036e009849b0ada11bc25984b10afa43b418b82e8801f20ec1aa85c3001e15f455f906501d9003e007908d0b86036c07683a72412170c07687e11076126c9bd92531fea06c40db831704620e541798fbb1149036e00780db05120eea06dc00f0b86409c1d4908d01d9003e00980c50b86126c1d8800f086e03b406d85b50729003e2e180c5020a01440de883b084a0e3c22b800f250a4bec90b8517017e03c45838b0b1632053c2eb8f9b0c8a19b480c82cd157503c641d85c300a24a14912838f25f640bc90b40c581e203142e18435203503c62e1849b09aa072406285c3096a0b541c8908b235a43f419b806526d103162e184db051203142e1849b2412011c26a81591541031614480c50396109c218800f1ada03a2062c5c30996126c929835500260a241428395036608742158f8f071a06dc06280f1069900be0178d02823f1464324852e80ef317c033802318d601dc3868777183244e408f8bf7044e3174620827709ce002c33781db876e319a08fc067183244e412a803f004631ac03b87130d6a19e4384872f1e7a1c34247802d04de047c6208c5d23de312c2a38f1b2382076c81383b707424204076411f81e61ddc2aa915b22463d9c0d380af1fb206fc32282d7023e470462583b5074a318a137c00b24ca317203bd0f11831019e598849b0986317c016806718d6123c4218c3109b616fc03b838118c2174c57283290ae21c24574865d0c8a3d6c80683c904dd11161138c40887f0b347f24269859a09a21fec0bd0ec21a0487c813b01a108e611c86f307f910f605e909a88773e240128fe6886710948b5441b8b6a10da209c8d111c2107447244079be2004c3f388f2880b0adc36284750cae0c640dd84050c8a101c205841d08263f0482f8957057e293a209c8ef057e2302205c971057e29f2203c935057e273a202c973057e29fa201c0231be225842e443f9860620c204cc09901420e320d9c1b31e290fde1048c0087cb195c43e43d5850a27c21dec04124c10eb67d486e5053d0e8e18a80a2873702fc28b8032872307240f3437f8b1e154a1a7c0d11e560d3a190c4a30ca6186a17bc93f130e0c044db42cf950229f44e789b114ed0b2651082cf1559097681087130cf205dc13f8009203d04ce0998dfc8437095437641e79fbe01948634031806209720c9c21b064506261648a38830707240af88af00ca064a059c7a3215e08ca032c18f211a01944ca8183031202cc02283950026120419081b880cb079c0c48183100201941ae82f68643004c022847685ef063c881839683cf02cc0098183031201141bf85bd05ee491423d835503ce2e0217bc2f706fe17142e180b3031e060c08683b907220c84543819910163ebc9028738872317142de85c32206004c1cb802309a2133c4b0840708221f7c51242f7808a02cc009837f0b7a063c881839706aa491401185c312c2133c26885c5098606240c18801014a03cc15b810d21160ee42a88a95072a101c00d86d7018606944058113090221fc17b851507221b7c1e6859111f22a9c03a91a712e10e463ef8605042210ec03a895286ff) (ReplayFast.packedGroup 6 0x8160e58e8700ca4e6c9838db681833b5472181cb1d0e009476c8ec9174e00f419887090e1a1c543bb915522660fc41f78f3d011e123c2729171229e257c3ce85170bf2030479883670f121dfc3968fa90dde1edc11a90ff0a760d2a0e5c1cb009a3b440ffc13700a1072e0e582b7219e06ea0e5cdb71d8244e413980191db60edc76a4135809a3b049118db6822304d40264019808610546db81bd03963b6c7fe807b1c3242ac00c805d062e3b1c89c927d04aa099c1bd81110cea396c83b92ac839710546db804300d63ff403d8e1900b201741da8ed11d8e0f4c8468ecd078a49f45828b03073624520ded10d1b6d06ee6db910d1d8106d634c8f3083670e7c19841a587be03620c5c5fd0ac505fe8cf90cd086d05c61af809d0371036606c8257001609dc1308d86822f0c0c4324115822a045c333416383fe30fa0adcbf50371056615192a082ab3c941968bf6828314442bd413b87da271c17a8419139504e61228b211439043e02880fb020904263d3859500c6441a06ec0dd10d5038625f805e819b0e4c4ba409985420c5418b86a080f3022485691f280cf22e41cb4031806201e44aa403180f2008c04c880d1fca195c18c81ab08a6018c03380310522100c26881af08ea1b1400984c325d23e843ed83c107ca1054066821722b2072c90480e0819b081427e409980c6026406682db225d03360318067077d026603c806309a2133c32b83190356019c0098fc905f246141df4079804a0264116802505a601e4031806712c20b4426180a5148e042408780cd00a1043e47f88d911fa23bc47388f7021e07b4366878a819b0b4c16882b71422070c03a80cd0cfa1a0435f8789042604e40878a811e0a296209cca5703da29fa087c6451e623e4c28b8a54821301e4031806705a20b4c52384c3071e042204cc06300f2004c11e87c700ce00944b084d10b7a0c541e08b930cae004c1df81410d3a0e3c0b1407985a60b44033806302fe0b4c033806300f21f0c1e083bf24ba01fc01285a300e613c411691350132043c0938c1b1852305c3fc8c14824f0cd40f5410f942a31fc64492651855026635586b11e7a1df404c8ca118fe01546248a851921026688989eb0abd01e603f82d3004a019c03185a3044e1f0c783807300f2306c6148c2b183a2fcc1858c0080f344e4371406780f2019c1d9809881cb4b1c9ba40e1941a2234555822f080a06f481c409988ea1b14031865700260e5c1ca840306aa106c0c5407980ce0b4c4c58063004a13c490482d3056e019c16d83b3082a168c00984c303220c541168217047a116c03c809900e62a1c26e8f690e1e1d0c070810f01ca2402087ca371296280c0e185191f8a46ac7d48a2b0efe4e1c7988a2c81cb01d44ad89931e820faa070c8e911ba24444628519027246ac992890103da04642c6929c81330d543e3935106fe3f24126407983220b6c2d1809900f2101c47f88d911fa23bc47388c10c8a146445b86c10a5d03164348a78813304fc4698c4d109631fa033c09905a6018c34380db05a20ee40cc908d004a188490485bd0cae004c26180c5072e0e54267835501c2039403381090dbe204419585e50c46221a084ca7914a62a6447a8a111e822a5a033c1c900cd0386785838325f9031684680c481b7019492c40998d8a0264062c4d1072d026632b831903561b1403180130fb64ba47d085cb10fa0ee421088a10b1e06941b7839480f329e454c8a1114a621a4028406980d201e450a8279180101e613b827b185501a602686db04fa306a033c10b0561018e04c80670276003c362901b0936135425884cb24a6482403c8fff09860e540318069018a148c3e98f94818b049c0164069947228dc12a86c5002615541be8241055e487429180db07ce43cc2b085b11469018e00786c500ce482424d8fff00c60df4076888c80c7003c033849b24123ffc446800f02761b141ca809900ce406c00984db0996126c26a9253241201e47ff84c3018a089c296828b01c202d40d991db0bd20874320863113522144034806281c345bc8f183770f2e48bc1c640c5801e04ec362839500ce406c009849b09aa136c01184cb24a6482403c84c301c2031406d810f021208b40618c8c81c306cc0e490e8818b038420a83b1086e0d244d483db10a2056428c8217234e467c0aa864500c50266033800f0d8a126c26d802324a60262031c41507620d241ed8519017a3e4c8d380c5213a1dfc0aa806306a2261a09dc067093613540078fe70962494c86b86c5035e04ec26d8023013301e41ca8fb7013208b209dc0670996126c92980790fa20e52070c19700a2038408285f7027623b2093cbff20c5019e00784c3024e1b14033815b02e225444be90a1119626cc4b182b90a32102c3d185731f5226dc3bf86451f2505c60ad8067001e1b140938171057e0b148bf4171801e1b142bb82ba82b7003c362839702e2019c2df800f063206bc0d581bb0d8a11d400981270b721554261815b0aee062c78590a9039608c451b822b027606d2118c2bf058a1014540422b9b221f5c8d5878908260ff41cd8a06836b06d415f82c5059d06d66c8929e8067146405e803282e3003c00985bf02e2062c007895482e316fc0078319035e06ac0dd86c508ea16e424d84c308e2497478590a9039644240098171082a3fca0b8c1711012)))) (q (q (ReplayFast.packedGroup 6 0x1df41db83b31d361e0c7ae8e90806f05f473d40038072366c342803719b639ec001803b0a92002c0c6818704ee224c10291d301aa17540f440039cf6089c71d86271d32366c3428e971d2a18040018e4d23a638142ea84a700ee026c7468549108e002c13b8671247e051c16b8e910d5607c489740779cf63a6474a86011b363a3c18f81731e8e2bd47b9800b0ef60b5c29991c10d6a086c0f240378072189c74c8d9b0d0a00dc03b8e95012a39ec30080df0142210474740df8072189c74c86011b361a148fc86b10dfe0c3418482770f06097c16b800b23823932050c0a11b361a142ea805b209a443c8ac84bd05ae0cbc33880290086002a04ac0a50c4e08b203bc077030a041203bce970c4e3a6406f87270e3a002c6cd80a500ee0d5c746810306f608b401b8f451cf63a3c89e809482073a5c252802d00160ce48c783c3078a3a3c74883fb07623ebc74d85cd051e447206fc00b1b361ad404a8e7a80ef00b40058e7b1b3602943138e991d2e025411686ab0cba1c548c98e8f02063d1406f8e8d06f63a44252914a8073317c01c8a3d18d500e601c807718ce306441b80150c0206cc222407780ee306441b8c6d21e21c4c35a8f6b002900e600a848f02aa1c4c35a8bf70072306427581bd1ed6032a03bc07718d2317c1db800b1832005413b913a837b317c5fb81bd00c631b49978014837b317c01c848f18d23da489c87090cba07e463080150d8a09e413b8c6d001606f44a180070ee20dec1ca41bd82fa076a0c0d36f0cc5052e12a82c501f606040a582fd045e11f40de825b05aa002c7f381ab043e2b3c568819f15a506f60e18075037908be0e180750d8a0b5412d81bd957a046409e868d1f521b940de414b80ea05b412a80fb029506f614f8a6e8297052c0264181860609540b6807507f2052e8148014823b083c712408d811a2bf45598f0514c502368588f53081e29aa044c0bd01a201c633e867b0dce3ea414f406d8a3202f418981c72462091481f8799048e1d643b2806d00e23ea47e287a309ce022408a808d016619ca08ac3650682434c08a86ba816702f40a6814b016501e620e8fc10eb61e347d287590dde1d94323830f0c123f440a681810bb21eec05386070a7204741178079068102ee2ce81bc80f302ec03c425b84b60e5c2b88a1f270d099e33f8450842728f4109425d8a9e18d203bc00f00ed06b60d6835e84b7008c19e4259947a1ae212bc60b165102061618080848f0dd44164245864a43e211ad05121524782118c29b037108be18980bd0675074616681f4809718d40e8402f80960cd4017422b84be34a2009c0130755087600983bc8427004c190420580260d320e8c0130981072e009861e837b004c54440c38026030a0c7c01313a5060e0098f7882c7004c311413b8026128a014c013005103de215818281cb04ec52182f51481032e95e8063019631b40b18c2a81974b24072408f885e10ca041c03d048d00566378c1b002a023c8678c33254607e46388099189a099c1328c7f009a31dc04180f6802b0054047801901961acc3888bf9007221da00ac015011e306c0c792a31866089c12a8c7702f601341328c4d1f5a2b0c638835d0a1e31d41e28ade831f063c60d40159836317400a818fa21a31ba047c08f031e31bc60d800f18fe488c89c804d036b09540bd408f811e306a0c7cc1b031e023e62e8015036a023a0c7c03117f231bc60d8025001e31f463f8f25244644e4384804d04ce218c79e818f189906ee01884da836b1f54637418f8506471c16b8fd908b6310a0bdc065273505c67b684b9013904d615482cd062a0c5c3a484b902e1032e245844723f22fe2047c06318fd01be6e88d751bba21246ca403b831e152200cc1bb011e31ec6db81d1007602940e58e87004a3b6400c8ed51d8200e418d8135121e01bc792913901961c24389870d0e2a19e43bb817b1d92022c8b8918f2262453c32d8517036a1dd20bdc025045a3eec2128396826b3b0401d81cb1d0e009476c8f250e1a1ddc38986790e121c546db9139221a023c63d81d1003200e418d81351d92022c8b8918f226246448a78517037e01bc798865b0f121a6c3ba413583963a1c7608db7221a006476a808f25460d745048fad08ca0ecc243408f8076072c74380251db236dc00c8ed51d82023c09a8edb1da23c9489c87091052197403f83571d8e0ec4766882b23923862047c0191daa36dc76093070ed10066047804d1d8236dc00c81bd254607e4102817b1db5081676081cb1d0e00646db81bd254644e413380991cb505ee7638ec103963a1c8de8ed11cb6020c1da8ecc8033023c02680191d81023e20a81cb1d0e009476c803b1d8200e424780a5174e05ec79287130d1619e46db8ac912861e840048087010a03f40e1807501a219ec768812f068100ee673808f012e081420081cb1d0e36dc060804d007648140128ed91d82089c72183310366488c89c85f11db6095469785c10f623d347ce866513c20dec763927d1c3108160e58e87011e03041028db71d820eec1139139221a095469783d51586026c951420583963a1c04780c1026a3b6a060c0650f7d023e76082271b6e072c74380251db2081402680c1007a3b24721808f24463b6c1989139036645c438483b104ca191479e87151d9a257c3ce913307ea0fcc17386f51f25) (q (ReplayFast.packedGroup 6 0x25ba01dc03b017a2a6428c8a970c9a270405b89d10daa1e243d18f91111214bc1048207139e2a6c168808c80772a5c0e38a990a3202f4189864d083a418401d90e10f9e22643ac876520be02a405385011f5220cc41780b30f4604544a3407980f203d40e740b795322a5c3b08fc1082a22548d885e104b101e67e0875b1f4a071c03c80f9053901c608c8070812b2a5c4ba80cd07c222f454d408d800600e2044c039000601fa03dc07b0d89021e0438089122623ec4754089838601d4046408791be281451780bd0129021678d92391bfd01ee0e692eb0cb201ec88282d320ca02143b483b7109e1d5c018932b06a50216082805105a20b4c042808714a62a6406288f4810f0fe40a5891e810b28ec1fc8a1080f7150c028807f05a60adc03d8015010a021c8828105021e05d447a8a7914a604640444087a20a3d22042c2b7010a237c50c81c3023204f43488f231409021648782b7010a2ae408c87ef0d1a0eb45354085955e21a452f407b85a2042201ec1b702b100ee28c82dc800f000c128803b129e001a01dc0030076217c01e85ab0b5e44e477d403d90be00f410685a921323bd201ec85f23d900ee001885f000f17341498a9a800700f403d80230006093c06c803c8007001c0358003007a43c438986b500f6002c93288a30032018c121400780d6000c01e849721e21c2c330800700761c343bb87130d6a01ec0059265005a1e442848507010e117c27084e3099216942d68b97001208a40bc9254800f01ac04284c7098a0d5c01d803d00d6000c87887130d6a01ec00592650e1e1d0c384865d092e00b489c80871cfa001c740803d00d6000c03d800b21e21c4c35a879124ca3a2c01e806b000644e487887130d6a01ec0059265005a0ec40808b970011001e1f483c501f60cfc0038942810f01ec005803d00d6000c87887130d6a499466c408580d6000c886803d80d600f401d8cb4807b01ac001807b0016008c6d3802d16d602dc004c03d091e3da438986790d1601ac4a180ad0012021c04280fd026204bc1a740b7801605dc6cc407b805a01ac0018023008602dc2478ffd00f601740738d651b3a0ca4384870f0e1a19743be87530eee20ac05d8d9f076a36a44108d9881cf01ac001802321e21c3c3a980bb01b301ac89c80028177010c03d805d100e3ff4016825520521da40b6873d14163c3435683b9055a0664287842302ce112409c40b7805a01ac00180231b4e43c4384865d016e010c7fe807b076a383402e8ea510563a7a05bc06b0006008c6d390f10e261ad475c9307008601ec7448675265a338205ac97f118600cc4ac409f8b4614a41658f8a812f2b1c15f89b88127233415f89068123153c8448635085a194c0e486cf013e0652039c23d0995019e217861700ce4564008822c80cf019c13a8fe080cf018c30b81ab0362054411681b1072a0e141cb8d610bce2822025c2d7225d00a60208549030e2b0200fcd8b1b824b746d54011a0ca11f41cb80110bc210a435c4011803e02d402280410022419423e825b014a00a49718fe7044e06ac0d78fe124f603648d883cd07b2132c0318f8f0c72019a014c01f008a0044014846b0af20efc1d7906508fa18e400f80450022096c329918901aa107c02582d48053007c02280410022419423e825b072a058c329802905aa0df42a280731f6a4742039c47d001e07545048227030500a6329847d0afa0a441b892d70bdd007e0148227003e10d48a0816522de461c0c9906501220edc2be85790ad6018c8d680d900e64ad422140738c26183423e825b03aa04ec2cd816f00e50246014801f086a089c8a0816522de064c832847d0c722804048939b012600e400581230059024e12d82bd0ca63f9c4588fdc8123419423e8639003e10d405b8091230e0e5c1ca8fb7068a22940a082128053007c21a80b7012602448a0906508fa00a40bd87ff07660c5416686a707a20e5c1a183948053007c21a91410326089c832825b0052012c18a82d52726194c155812b012e018c0ea8fd700e5025e00f843522de419423e905d0c35012e2be8290805302dc04980912282059423e83152726092c2be82310c72194c824401f8326419423e825b0c4218d484492e50af215ac031801f05aa194c7c48315039600a402580bb012e0354073838910dd025e87a882700e500a616a8315035a07cc4558029211602da039c98f224e01cc5468c96803f064c9b8906508fa188403192e5044e06cc00b801f0126025c2ce8165208246b406c91b1033628420d9d371016d064e12d865310ea10d450584690c9e211c6b6936923b607242b591d3056a0b520b1c99102c504ee09d84fd23c1015612f8054831b005c112415582aa32720becdab1b9617f46e441738bae161c14a41558bfa018619180610325051e02880b107c24d6c03a891c827f0b4480c4103827e005207fc2552031037e824826881ab22d416688b0817701948e580ba814300541078018813725d447f8075142d025628e87b701fe08ca03bc5c122b900ee3628039008241b41ca8041100e3fc48db85d1018601644238d610392476c400863302be0874074403784aa213a001c003241200e2001c039000605b42a48cdb006e002c0bb8e7a806f00e4001816d0a92336c01d80371d2900ee6cd86850c4e3a642a48cdb1cf63ff42ea91f90d62) (ReplayFast.packedGroup 6 0x234172803d235a2bcc048c2ed05d618fc0dc838b24ce22ea046c1511a5d015e18b807f00463fc440392d500b6382c526863f194a34c4792870d015e348404e906b09d241347f4813e80830c5418b8ff1108a3fec3b4805900ae01741c88a450df60daa01fc03b03be07847f88807004e00fc7fe88450ed23da43898679241205b40ef80190d26080c89191311be6384c27d876c807f00ec013804d04fa0994087816d132e00ec03f80231fe200fc67487c11dba2eac004403f8076008c8d68cd3224e2e3c0048e5c805301fc5798027812e01ac03f808d23a602ec03180250a92211c014816d004e4b0c2b790371a36027c1b086010df9009e03f809700d6023418b8549005240f40208ac102be211c0a18149236e474c05d8063014a0e540288091007e38540268027026204bc1b68210807f01fc04b806b011a0c5c2a48029207a46dc02e80bb072a0dec01f849700822b040ae884723a63fc47b491390e12095413b825f0cba46b4695900d1a290246048825d01a502ee04b806b00fe023440380411fe20c5c8db8ac1062a016402b805d0a92211c014889b02be036431d821d253602ec1668373052102ee01d927b0f85027e9778ef8812f482410682b700d60064135803b0d8a02ec8ec80970286027c92f8033012502ee15b91d3100e0104331863323b61522054c2d3059a1872038c64d210500b602880a9012a050c0a5806d00e224bc080892504b602ec498802d019e0b4c16888d70076241409086eb01ee1d840a9892880e3050c0a5806d00ea02fc05d808905a201c205dc06d056e0b1405d803a817f050c0548095029611240368b1f1352046c05f82b7018a025c1208add01ca27f49b8823720a610f2072c0bd0626052c0a683410cf610f205fc0a9089226a404a806d163e046c0a18075029605143488f2b087902a605f859300a2050c0a5806d04b6195c4df80e501520b4c01d807112622414018864703da171c09291d5029e235c34b80fb022e24349a28928829f0b4c01d825b126203dc4948239121a06041c84071887a01c455c40e5856e02a205fc095162902a62c980310cae173a04ac09b0286052c036805105962974908875f1e5610f448280a91242025449292d715c90256908875d0e76192c9628bfd079e025457240a994ba241490887590e523ea43ae879b07c20b2c325878b0f6e0ccc86589250b0a41cc962409b8296050c28c806d098e4a7c1f0805080db014404d814f015201b432b82d10b2a00c42e740a981ca02fc0a780a90136060c02881431432486c0828a3708ea03dc46f8a21103228cc7e080bd02ae08fa072c14f00a2061451c40bf829e014404d80bf00db28e41f0806c817f02fc0a1814f146e062c32280a900a2026c90d818303122344409881704ce105494a80e4831311d41c8818f00a2026c0c4418f8062195c2c985c70302151c98e41818cae00c42c985c702ba42a40e4883f076e2e4a0a7c09b146902a60c180a9147502fe16980ba8153014404d921b146e28d446f8839107a418405481811441026e513818300a228dc03d8a390c9242342188425071e041482d88df1476026c5198a2f0076175c0a78517017e07749a38a18819f0adc16980cf0075062e0c18a3a8313375c036c06d1469060e12d8a3900a2060c0c2c3e100db20f40364183a0ca28d20c0c67f028505d6166803a82df195c02d81fc82d32c8c16589b282cf15f401d4079860201e205ad1d90075027e04f82cb058202d20b2c1e7030a405a0b1d349007505666878d1d0402303a0aad36d076e048a0a8c2031a29052e0e28050828705445348a6b11d62814028819f14da01d40a18105006205543fb8a5b02960afc01d82d3011905561cb8151940a01ec536805114d60544475414391d629ac5028051028629a403d8a6d02a340bc52f838f14c5050e50288eb00a201d4535864d033e29b412d92f708ea3e5c5378169258a297c532859301ee299c20b81a10f7a0e6405f925b14c5047e05e85190daa3ea4340877f213a047c3eb89b4820f0434027c0230062018c0a18063020e00ec43182e11e1a08b402781a32729050e085803101ea218c8e3920d02ba476c0e486330442060209ec18f07ad025e51b809705960b044bf413b832213c400a87410256307462786dd190104ae89c8c2b17e6062c614412382aa4a8a058c051089a02c2036ca371072237c0368a048163014448c8a350162050c84e411583521102084c2f12739040602883dd124903f61b8803a80f30534322841d0d2e01e207cc317074503d61468f0d0075039e086803a81bf09c402640d981de037c01d40cd852200ea062c03b064e062205dc03123b102de1218293007502ce120803a815341843ad878d1f4a1d64377841d0bb20c0434b8fd1053a3f4c3f5803a813728dc32481bf0ab60c0c0878f3280772a6401d8a8b11ea0e3c548807b153628448178050812b01ac442403b91ea02cc01d8975015202f454c8a97142e026c0cf88690066091454d8a810986195c1688094816702a454b81c71532193423e825b153602cc82f819f25e23f0487c8967082a0bec4b640b395322a5c419882f128e0f8403640a980762a6454b8a5904b62a6c4ab819f13fd00ee5298a1100762a5c0e38a990be2193482f90f921f641d454b8a99038e193482f8fc108ea3e5c07b8a7b10d2))) (q (q (ReplayFast.packedGroup 6 0x35c00481d702f207bc0f687090cb61b64053823b0c3a3c7c484400180760b34169807f006a3fc440382b70522127c0758021094200040028ff1007e0e542908d5b017204140288ab501da32b40588177198100fe00282170ade3fc4403838f018e356c08280510786331c56b80871eb63ddc4fc4001800a050c189803b00d60ffc6d58db91b6600640268dbb196e359c05490131ef63d9429380090be602f40df80d10a6a000201cc00d0a9208b2015d17b0521005e02d81d0801b001401d800d05060a2400b8227026a327442a8d0d0246018429c85632551005e002803b001a0a241418017193a4a8c14c8d0d0ff2018200bc00d045a01140328315035a4e4a006c03b001a089c09a8c9d002e0a1416982cd000a215495192a91e4a1c4c33c87030056307c8ac837905ae28241828ae5162621ec56b402b800a21549518f07011644c413f8b1307ee2b5a00bc005007600341138135193a3c1c091806108c64aa2006c00500760b3418b8315001a0a142b780170afa00ac0b6883f01924aa464e82991a1a0b642738039060a1bfc3bc866f076230e2015c005001a00ec116857d050a15bc00b802f228207449548c9d0532343416c80390056307c3618f68805700ac1d8936d15a900e600292a9005e3da438486d901ba0f2a00bc0051b5636cc0268d8900ae403a006c00d002e0052006c22d00760a4416982cd028602640064017800a00ec1488c29184e308c6158c150b4e17f427384390abe13143c7879510c21c0c61082cd00960c1a006c7e302460184008800d000a35cc47181ed1305003618885a71379002e58784c71621001651e800d000a002c00b80631e19005e036800d000a002c01c80a1013e0062006c00d000a002c03180f4801b01b401d808d000b0154113800d00da012400b800f0016001489c803f1876010c42e87f90a99012602a8227001a00ec005805f00ca20fc148857d0091017e02a800d007645040e84055801a01b401d822d026a005c007800517f613c40f586b30e220154358877d227204d400580051876010c411885c80ab001400a803f24561b6a024c317059a03dc171400d80da002c0028255012e05ec1168049001e01cc02a8103040227a482584b50a1a017c006818d062a226c440404984aa025c0bd822d03be002c024805504be0c5418b8a4b014a16ec4068171000a01440058c9d10aa027479287130cf202ac0b680ad226201d462840ab800a25ec08240a580160b543fe89c9000a0e5c07690e306b9025e0058d33012e003c1078d2e813f082c04f4039800a083410780388143001400a826b0071027e12f8e50812f002c002801504ee097c6024055801609e402a405782220052024c0050141005e89c809c8017005c0058025012e038c024845b01b608b2024c0170016025c07182e501320c5c01d8025010a015c02491c11e36036c036822d05da18fc00287e3076e0ed40aa8635211a3d4409c409d813a080408e409d800a30d2024c005009201b2042c7f70109025e0058099002e00ec002809700c606a43a6804d221a488c36d40978016026400b803b000a015c13b8097221a0564107855c812f0d840364057800a4a8c03640178016009412a828505060b3404c806d000a13c409386b10dfe44e442e803f008617f400b83068087001464382011c4d00fe002819c802f0b5c8bd400b802e00fc002800b0d8a11d403680570086252202bc04f0375010e002840d07b2263a005c0b700c6002a01fc017021a01b405b806301190086075823522cd005e002803f0d8a005c0218f1b00c61fdc03680211291010e01f80170d8a28f40028163008600c4431920d238e0e848c4884f00da04e48258c3d019617f4055404382c61b142e68021800a213c036802107b207e493881f4802f095400b80971fca027200bc03f04aa0a1c1208017012e01b489c80572282412a00bc043037600c42658053002e412c04ec06d2272015a021ca3d09e200145fd81eb0d661c4403690f1008500fe05b8063012e002e002803b007e002c13b8160812f01b4046d30700850226018886280af00148608fb32709010e0028108807f09ac06f40298386009e18980bd069d0016036803f04aa44e40028ffd012e009c0028ffd00fe008c0149209013d009e0028ffd004e48246654029800a3fec02e805900863ff401f82551fe2201c81586b10dfe00a490485d5062e0a245608f030bfa0c1c18682d702da0894835927302d611c423c863f0f9204a2002c03f00fe009c0028293011a015c0448097a4124b0a044c02700fe008c01f825500ae0014044920909e24afc35886ff1df6331c1b1809e8113130c78192c31c42346c04f85a70bfa078c3c8400580ae009c01a803f04aa01fc0118063000a17546638d1b013e0a1458d8063199640ac35986891efd001603f802300c615bc02b8027007e095403592bf0d661a2404b80191aa63be47788cf102ee02740028088813b018c14281351cd2455c7244097807e01fc013806b041a0224046c13515e5015e983803f804e00ec01f80570e9a3ff402092090ba9015e7f8802700ae2114020873c80af018c01f803b00d6015c044820d1191015e031803f00763fc41b08a4d00ae09dc44e40578456013201fc03b03be078403f8ff1004e01ac01f826b04ee097c0448317062a01040d4806300ae) (ReplayFast.packedGroup 6 0x3c01187af018245bc9c9914122fa04b4008800b00a2041400481d303da0b24433890315722adc03c8abc801713c4261908d084a0e3c1aa83b300fa160c00f83131ba60ca4010870d00ba1ddc861850b0a3219141a38366800f00140738023045a000c0a1807b000a01640368175062a003c15b84cb020a001c00481ed1576025455b400980ae051c02a400780a2085c07984c3211a0d541d9800707a20f4c2c18113001201d402180150e8204aa004c91b2596240a003c051049a0b5c09d80751236240c48e9217010100160028003001e1f0c43184cb062a0c5c00e82a3054a001c11387c3077e0d5403540078006008c1168047002e09243ec80c305da12bc31f40058006003c2658315000a0e741f38b931fee05d418b80f707823e1c01580fd02fe18dc00940058016089c0018143001e01b4066817510c6132c011916f04a61f9416b9189159a00bc27883c1086e0e3c0288009000a3da43898703060e00640038034803301d448d8903122e247448986a902e5001602d80050d6e00a2005c0230006050c03d800f00da05d40159189020a0144034800903da01844818abd00ea001e2fe803c8007008c003800b007e006c001806d1ffa2b9a005c0070016019c01f400b8032001c01f8067000e00fc011800b00063ff403682ff215600ec0138167076e200c3e28601113d00ee17f848500de07042fe855f0f261c4419485d4801b07e43d7839522824ad47db40078046006c006847500da00fc00180071fe22b9c029804c801b006c01f8003007601cc0b7800d00d901ce00d803f000600ec03b8050801b0a5c136800c80a7413407f8ac51f1201ca026c0530166443a01dc01b028602d436280230076059c036803f000600b402680b30742014c14b90ab111e0bfc09b813905de214430082f702ee4382029c807209a474c2388052809b01b4887829703fe223a01fc01b07b201b201dc01b016d00b6036802d02d1006e011800a8033008c00080b4801b006c0268019001a020c01f401784aa005a015c02b007501ee21f803a809f0954027407784aa0312002c00502f9007e002801e80e709540d2406f800a253a035c255158501a600284ec80cf09548144061800a2b6a02fc825007501760028f3e80b700146be4059850600ea02bc005182501560028d6e809700146cd4049800a3662021c005183901060028da6807f00146b3403d800a30aa01cc0051b5100d60028c28805300146df4027850e00ea00dc0051b6500360028daa8003000400d84310019006e005908d072d00060058397001601ec18b83150002116412a808e801b0e5c005c00b000209540068ff10036036c020401b9fe203dc18a8255003646dc400805d030e15149ac821c8037201c4cb91e705be065c21a8317062a0954116805320d618f403b80ee801b002c00082552052002c2a4800b062e0c5400082550ade08b4006801b1fe200f493c82a5012246b200dc005006a400c5258f690e1a043c02881050eee344468383f9229d00367f882550f86291c152927b05460242005c00104aa0034014880f062a009c0058547007a2e52005c001001a006c0328039001601b201cc0f700ca0c541ae900b03f603841538d611cca03a200dc00d062e3e1c18a8029007200fc08583b70bba3c6400d403fa3ce011c140801b80360e5201cc03902160edc80585dc8073011c80582808053003418b8f8700020954014835d00720e5410a838701f100e6131806c8053003418a800104aa02643e1810b06ba402c79080e103b10086002806e802f056c9a1400d862e003410c8001002e0084042806d076e098a010c017062e0c54006821900020954036884f05aa0ecc1db8f5104c63f5c8e580a3042a499a00bc3150432000412a802100f60b44036800b002e4a84013c215072900860028317062a003410c800104aa01b416a8c9d0016005c1ae802f255200842f8806723fe307a010d15d20324b341d880a31ea20e2499c4017800a4a8c08a806900c2082413d8cf8801b001484683170432000400682d104b601b464e936d004202142b792a923f61c343bb8016804330e412a800b13be2042006d08d062a08640008255001a01b416a859d0fc64db401081390c421ae421d801104ad008673290ca802f3d1c0d38c1f053228241bc400d862e0c5410c800104aa01b416a87e326da002c151800d0c4218d435c843b07c6177c06a916f00a5003612a908d02723994287400b800a4a8c4148d0d04c230041048cf8800300040364009800a015c6d940018076003400b83170012050400082891ff6017418e4001801200ec327803b001a005c18a80090a9200ec116857d0001002601d800d062a15bc0048027044e0594086803b100e0b347f8916702da0b4c0358aa102924934010800b00a1009e0b6803b05a60b34035822d00ca20040c38149211a01441e082850ade0084005c1431526002c014809502322aea010c0051b8e364c5418d0e801300ec00682cd05a6005c03f83151fe2201c0358039044e002414182891ff6225c24f805900ba052401381431496041482d8020804f1f2409e822302d500860288ab5004e2a4c90b8408801300ec16682d3000215541428009000a050c0828b1315ae07b455d84c7157100260028035042e15bc0a183131b5636e46d9804d1b1232dc6b3831b13f2)) (q (ReplayFast.packedGroup 3 0xc02780890062008c362934905c2086c03683a1231200dc09c904b019628fc2fe8c3c800f00240028003020e1b140a18031000e00b403684cb0986008c007822d002200340658a3f187a22342d585fd164e002c01980f0801f00c42618217001e032c44685ab0026024c02f88508027047c7e2400f896a412c0fb80b30319001e0028023000d002e03680f1026601d40a5809b089601c2003c04b106e001a004c005016d001e0248041007217f4231400580060d6c0018031000a001c001800f004606d4116845b02062a1c036801d00a21ff403a9216800f00140038065008a089c001814300f601640368175062a) (ReplayFast.packedGroup 0 0x800312a9000601280010376000e001835b0006018c0048007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24371 : (runProg 6 (evenMask 217) (s24371,get4 s24371 0) p24371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h76 h82 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s24371 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4106 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,(R (R Z5210 u84 84) u87 87),Z973,Z973⟩,⟨Z2329,(R Z6731 u82 82),Z2329,Z2329⟩,⟨Z3197,Z7331,Z3197,Z3197⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4508,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1311,Z5520,Z1311,Z1311⟩,⟨(R u113 Z2540 113),(R Z6842 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z7637 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4828 u36 36) u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1510,(R (R Z5795 u38 38) u102 102),Z1510,Z1510⟩,⟨Z2755,(R (R Z7042 u82 82) u94 94),Z2755,Z2755⟩,⟨Z3603,(R Z7846 u108 108),Z3603,Z3603⟩⟩,⟨⟨Z695,(R Z4989 u76 76),Z695,Z695⟩,⟨(R u104 Z2004 104),Z6243,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3013,(R Z7194 u82 82),Z3013,Z3013⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4172,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z5249 u38 38) u84 84) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2371 u42 42),(R Z6758 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R Z3228 u94 94),(R (R Z7357 u98 98) u108 108),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4682 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,(R Z5574 u120 120),Z1369,Z1369⟩,⟨Z2594,Z6883,Z2594,Z2594⟩,⟨Z3462,(R Z7662 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4880 u72 72) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5862,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),Z7069,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3663⟩,⟨⟨(R u15 Z732 15),(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2105 u42 42),(R (R Z6495 u94 94) u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3068,(R (R Z7233 u82 82) u108 108),Z3068,Z3068⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4230 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1262,(R Z5303 u84 84),Z1262,Z1262⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6781,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,(R Z7436 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4737 u72 72) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1403,Z5643,Z1403,Z1403⟩,⟨Z2645,(R (R Z6912 u82 82) u108 108),Z2645,Z2645⟩,⟨Z3515,(R (R Z7694 u94 94) u98 98),Z3515,Z3515⟩⟩,⟨⟨Z588,(R (R Z4918 u76 76) u120 120),Z588,Z588⟩,⟨Z1791,Z6023,Z1791,Z1791⟩,⟨(R u113 Z2940 113),(R (R Z7118 u94 94) u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3726⟩,⟨⟨(R u15 Z762 15),(R Z5059 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6571,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z3110,(R (R Z7251 u82 82) u98 98),Z3110,Z3110⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4410 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1294,(R (R Z5471 u36 36) u87 87),Z1294,Z1294⟩,⟨(R u49 Z2515 49),Z6820,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,(R Z7588 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4780 u72 72) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1464,(R (R (R Z5756 u36 36) u38 38) u102 102),Z1464,Z1464⟩,⟨(R u49 Z2701 49),Z6980,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3561,(R (R Z7736 u98 98) u108 108),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4960 u76 76) u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1885,Z6139,Z1885,Z1885⟩,⟨(R Z2989 u42 42),(R Z7173 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3762⟩,⟨⟨Z879,Z5125,Z879,Z879⟩,⟨Z2261,Z6667,Z2261,Z2261⟩,⟨(R u127 Z3153 127),(R (R Z7284 u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4054 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4111 u76 76) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,(R (R Z5221 u84 84) u87 87),Z980,Z980⟩,⟨Z2341,(R Z6737 u94 94),Z2341,Z2341⟩,⟨Z3201,Z7339,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4604 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1330,(R Z5529 u120 120),Z1330,Z1330⟩,⟨(R u49 Z2544 49),(R Z6847 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R Z7641 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u106 Z495 106),(R Z4837 u72 72),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R (R Z1524 u22 22) u32 32),(R (R Z5807 u38 38) u102 102),(R (R Z1524 u22 22) u32 32),(R (R Z1524 u22 22) u32 32)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7047 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3632⟩,⟨⟨Z708,(R (R Z4999 u76 76) u120 120),Z708,Z708⟩,⟨(R u104 Z2010 104),(R Z6307 u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3031 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4178 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5271 u36 36) u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2380 106),(R Z6762 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3236 63),(R Z7361 u98 98),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z258,(R Z4698 u120 120),Z258,Z258⟩,⟨Z1376,Z5583,Z1376,Z1376⟩,⟨(R u49 Z2606 49),(R Z6890 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3467,(R Z7679 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4895 u72 72) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5872 u120 120),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2880 u40 40),(R Z7097 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3680⟩,⟨⟨(R u15 Z741 15),(R (R Z5044 u76 76) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u106 Z2112 106),(R Z6527 u94 94),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3086,(R Z7237 u82 82),Z3086,Z3086⟩,Z3874⟩⟩,⟨⟨⟨Z88,(R (R Z4242 u84 84) u120 120),Z88,Z88⟩,⟨Z1273,(R Z5309 u84 84),Z1273,Z1273⟩,⟨Z2454,Z6792,Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R Z7450 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z354,(R (R Z4745 u72 72) u76 76),Z354,Z354⟩,⟨Z1410,Z5652,Z1410,Z1410⟩,⟨(R Z2668 u36 36),(R Z6921 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3524,(R Z7709 u94 94),Z3524,Z3524⟩⟩,⟨⟨Z618,(R (R Z4924 u76 76) u84 84),Z618,Z618⟩,⟨Z1799,(R Z6059 u94 94),Z1799,Z1799⟩,⟨(R u113 Z2952 113),(R Z7126 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3733⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z5070 u84 84) u120 120),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2197,Z6591,Z2197,Z2197⟩,⟨Z3119,(R (R Z7255 u82 82) u98 98),Z3119,Z3119⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4436 u38 38) u102 102),Z139,Z139⟩,⟨Z1298,(R (R (R Z5477 u38 38) u87 87) u102 102),Z1298,Z1298⟩,⟨(R u113 Z2526 113),Z6826,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z7594 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R (R (R Z5760 u36 36) u38 38) u102 102),Z1471,Z1471⟩,⟨(R u49 Z2719 49),(R Z6991 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3577,(R Z7745 u98 98),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4969 u36 36) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1894 u38 38),Z6163,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u106 Z2994 106),(R (R Z7178 u82 82) u98 98),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3767⟩,⟨⟨Z888,(R Z5151 u36 36),Z888,Z888⟩,⟨(R (R Z2266 u36 36) u42 42),Z6695,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),(R Z7289 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4118 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,(R (R (R Z5226 u38 38) u84 84) u102 102),Z990,Z990⟩,⟨Z2345,Z6747,Z2345,Z2345⟩,⟨Z3214,(R (R Z7343 u94 94) u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4616 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5551 u38 38) u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2548 49),Z6862,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3436,(R Z7646 u98 98),Z3436,Z3436⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4865 u36 36) u72 72) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5812 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u86 Z2797 86),(R Z7051 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3639⟩,⟨⟨(R Z718 u94 94),(R (R Z5017 u36 36) u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z6411 u98 98),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u127 Z3049 127),(R Z7223 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4198 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z5279 u38 38) u84 84) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2387 106),Z6767,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3248 127),Z7394,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4710 u120 120),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1390 u95 95),(R Z5615 u36 36),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2622 113),(R Z6902 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3493,Z7683,Z3493,Z3493⟩⟩,⟨⟨Z578,(R (R Z4902 u72 72) u120 120),Z578,Z578⟩,⟨(R (R Z1737 u38 38) u42 42),Z5981,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7105,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3699⟩,⟨⟨(R u79 Z747 79),(R Z5050 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z2168 106),(R Z6539 u98 98),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3092,(R (R Z7242 u82 82) u94 94),Z3092,Z3092⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4336 u38 38) u87 87) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1286,(R Z5419 u87 87),Z1286,Z1286⟩,⟨(R Z2478 u40 40),Z6810,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),Z7575,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4751 u72 72) u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u96 Z1427 96),(R (R (R Z5677 u38 38) u102 102) u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2687,(R Z6936 u98 98),Z2687,Z2687⟩,⟨Z3539,(R (R Z7724 u94 94) u108 108),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4933 u76 76) u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1814,(R Z6083 u108 108),Z1814,Z1814⟩,⟨(R u113 Z2958 113),(R Z7133 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3745⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5105 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2236 u108 108),(R Z6611 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3123 u108 108),(R Z7263 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨Z152,(R Z4460 u120 120),Z152,Z152⟩,⟨Z1302,(R Z5495 u87 87),Z1302,Z1302⟩,⟨(R u113 Z2530 113),(R Z6830 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z7618 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z455,(R Z4814 u72 72),Z455,Z455⟩,⟨Z1493,(R Z5778 u36 36),Z1493,Z1493⟩,⟨(R u113 Z2733 113),(R Z6998 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3591,(R (R Z7760 u98 98) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z681,(R Z4975 u76 76),Z681,Z681⟩,⟨(R Z1918 u102 102),(R (R Z6195 u82 82) u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u106 Z3003 106),(R Z7184 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3794⟩,⟨⟨Z941,(R (R Z5160 u38 38) u102 102),Z941,Z941⟩,⟨Z2304,Z6713,Z2304,Z2304⟩,⟨Z3177,Z7294,Z3177,Z3177⟩,(R (R (R Z4085 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1037,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1037,Z1037⟩,⟨Z2352,(R Z6752 u82 82),Z2352,Z2352⟩,⟨Z3224,(R Z7350 u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z232 65),Z4644,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1362,(R (R (R Z5556 u38 38) u102 102) u120 120),Z1362,Z1362⟩,⟨(R u113 Z2568 113),(R Z6877 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3455,(R Z7650 u98 98),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4872 u38 38) u72 72) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5816 u38 38) u102 102),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u63 Z2815 63),(R Z7057 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3647⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5021 u38 38) u76 76) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z2083,(R Z6451 u94 94),Z2083,Z2083⟩,⟨(R u127 Z3057 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4217 u38 38) u84 84) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1236,Z1236⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6775,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R Z7423 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z300,Z4720,Z300,Z300⟩,⟨Z1396,(R (R (R Z5622 u38 38) u102 102) u120 120),Z1396,Z1396⟩,⟨(R u113 Z2633 113),(R (R Z6907 u82 82) u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,Z7687,Z3501,Z3501⟩⟩,⟨⟨Z583,(R (R (R Z4912 u38 38) u76 76) u102 102),Z583,Z583⟩,⟨(R Z1786 u36 36),Z6007,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2921 49),Z7114,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3716⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z5054 u76 76) u120 120),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6555 u98 98),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3099,(R (R Z7246 u82 82) u94 94),Z3099,Z3099⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4370,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1290,(R Z5430 u87 87),Z1290,Z1290⟩,⟨(R Z2503 u108 108),Z6816,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7584 u94 94),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4770 u72 72) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z5700,Z1452,Z1452⟩,⟨(R Z2697 u84 84),(R Z6971 u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3553,(R Z7730 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4953 u76 76) u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1854,Z6099,Z1854,Z1854⟩,⟨Z2976,(R Z7163 u108 108),Z2976,Z2976⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5111,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2241,Z6627,Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R (R Z7278 u82 82) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4478 u38 38) u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1306,(R (R Z5512 u38 38) u102 102),Z1306,Z1306⟩,⟨(R u113 Z2534 113),(R Z6835 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z7632,Z3380,Z3380⟩⟩,⟨⟨Z470,(R Z4820 u72 72),Z470,Z470⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5791 u38 38) u102 102),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2744 113),(R Z7037 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3596,(R Z7766 u98 98),Z3596,Z3596⟩⟩,⟨⟨Z689,(R (R (R Z4982 u38 38) u76 76) u102 102),Z689,Z689⟩,⟨Z1923,(R Z6219 u82 82),Z1923,Z1923⟩,⟨(R u106 Z3008 106),(R Z7189 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3814⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5164 u38 38) u102 102),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2319,(R Z6720 u94 94),Z2319,Z2319⟩,⟨Z3191,(R Z7321 u94 94),Z3191,Z3191⟩,(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4108 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z974,(R (R (R Z5212 u36 36) u84 84) u87 87),Z974,Z974⟩,⟨Z2330,Z6732,Z2330,Z2330⟩,⟨Z3198,(R Z7332 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z194,(R (R (R Z4556 u36 36) u38 38) u102 102),Z194,Z194⟩,⟨Z1317,(R Z5522 u36 36),Z1317,Z1317⟩,⟨Z2541,(R Z6844 u98 98),Z2541,Z2541⟩,⟨Z3399,(R (R Z7638 u94 94) u108 108),Z3399,Z3399⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R Z4829 u38 38) u72 72) u102 102),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1519,(R (R Z5803 u38 38) u102 102),Z1519,Z1519⟩,⟨Z2764,(R (R Z7043 u82 82) u98 98),Z2764,Z2764⟩,⟨Z3604,Z7850,Z3604,Z3604⟩⟩,⟨⟨Z702,(R Z4990 u76 76),Z702,Z702⟩,⟨(R u104 Z2006 104),(R Z6255 u98 98),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3018,(R (R Z7197 u82 82) u108 108),Z3018,Z3018⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4174,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1058 86),(R Z5253 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6759 u82 82) u108 108),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R Z3229 u94 94),(R Z7358 u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z244,Z4686,Z244,Z244⟩,⟨Z1370,Z5576,Z1370,Z1370⟩,⟨(R u49 Z2595 49),(R Z6884 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3463,(R Z7673 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z550 79),(R Z4890 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5869 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7070,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3666⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2107 u42 42),(R Z6503 u94 94),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3071,(R Z7234 u82 82),Z3071,Z3071⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4234 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1265,(R Z5306 u84 84),Z1265,Z1265⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6782 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7441 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4738 u72 72) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1404,Z5648,Z1404,Z1404⟩,⟨Z2647,(R Z6913 u82 82),Z2647,Z2647⟩,⟨Z3517,(R (R Z7695 u94 94) u98 98),Z3517,Z3517⟩⟩,⟨⟨Z589,(R Z4919 u76 76),Z589,Z589⟩,⟨Z1796,Z6027,Z1796,Z1796⟩,⟨(R u113 Z2943 113),(R Z7120 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3729⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2189,Z6579,Z2189,Z2189⟩,⟨Z3112,(R (R (R Z7252 u82 82) u98 98) u108 108),Z3112,Z3112⟩,(R (R Z3982 u72 72) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4422,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1295,(R (R (R Z5473 u38 38) u87 87) u102 102),Z1295,Z1295⟩,⟨(R u49 Z2518 49),Z6823,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3323,(R Z7589 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4782 u72 72) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1465,(R (R (R Z5757 u36 36) u38 38) u102 102),Z1465,Z1465⟩,⟨(R u49 Z2705 49),(R (R Z6982 u94 94) u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3563,(R Z7737 u98 98),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4962 u76 76) u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1886,Z6147,Z1886,Z1886⟩,⟨(R Z2990 u42 42),(R Z7175 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3763⟩,⟨⟨(R Z885 u22 22),(R (R Z5129 u38 38) u102 102),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6675 u108 108),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z7285 u82 82) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4064 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4112 u76 76) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R Z5222 u84 84),Z984,Z984⟩,⟨Z2342,(R Z6738 u98 98),Z2342,Z2342⟩,⟨Z3208,Z7340,Z3208,Z3208⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4606 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5542 u36 36) u38 38) u102 102),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2545 49),Z6855,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R Z7642 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4840 u38 38) u72 72) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1525 u22 22),(R (R Z5809 u38 38) u102 102),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7048 u82 82) u108 108),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3633⟩,⟨⟨Z710,(R Z5001 u76 76),Z710,Z710⟩,⟨(R u104 Z2013 104),(R Z6311 u98 98),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3036 63),(R (R Z7217 u82 82) u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z3832⟩⟩,⟨⟨⟨Z35,Z4182,Z35,Z35⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5273 u36 36) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2381 106),(R Z6763 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3241 63),(R Z7389 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4702,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1377,(R Z5585 u120 120),Z1377,Z1377⟩,⟨(R u49 Z2608 49),(R Z6891 u98 98),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3488,(R Z7680 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z557 79),(R Z4899 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5955,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7098,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3682⟩,⟨⟨(R u79 Z742 79),(R Z5045 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z2113 106),(R Z6529 u94 94),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3087,(R (R (R Z7238 u82 82) u94 94) u98 98),Z3087,Z3087⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4244 u84 84) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1282,(R (R Z5311 u84 84) u120 120),Z1282,Z1282⟩,⟨(R Z2475 u40 40),Z6806,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3270 63),(R Z7567 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z364,(R (R Z4747 u72 72) u76 76),Z364,Z364⟩,⟨Z1414,(R (R Z5672 u38 38) u102 102),Z1414,Z1414⟩,⟨(R Z2670 u36 36),(R Z6922 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3525,(R Z7711 u94 94),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1800,(R Z6063 u98 98),Z1800,Z1800⟩,⟨(R u113 Z2953 113),(R Z7127 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3735⟩,⟨⟨(R u79 Z788 79),(R Z5072 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2204,Z6595,Z2204,Z2204⟩,⟨(R Z3120 u108 108),(R (R Z7256 u82 82) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R (R Z4014 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨Z141,Z4454,Z141,Z141⟩,⟨Z1299,(R (R (R (R Z5478 u38 38) u87 87) u102 102) u120 120),Z1299,Z1299⟩,⟨(R u113 Z2527 113),Z6827,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R Z7595 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z4804 u38 38) u72 72) u87 87) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,(R Z5763 u36 36),Z1490,Z1490⟩,⟨(R u113 Z2727 113),(R Z6995 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3578,(R (R Z7754 u98 98) u108 108),Z3578,Z3578⟩⟩,⟨⟨Z669,(R (R (R Z4970 u38 38) u76 76) u102 102),Z669,Z669⟩,⟨(R Z1896 u38 38),(R Z6185 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u106 Z2997 106),(R Z7180 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3769⟩,⟨⟨(R Z889 u22 22),(R Z5153 u36 36),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6703,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3165 127),(R Z7290 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4121 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z995 u24 24),(R Z5231 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2347,(R Z6748 u82 82),Z2347,Z2347⟩,⟨Z3215,(R Z7345 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4620 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5553 u38 38) u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2549 49),(R Z6869 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3437,(R (R Z7647 u98 98) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z512,(R (R (R Z4868 u38 38) u72 72) u102 102),Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5813 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7052 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3641⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5018 u36 36) u76 76) u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),Z6445,(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u127 Z3050 127),(R Z7224 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4199 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5280 u38 38) u84 84) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2390,(R Z6768 u94 94),Z2390,Z2390⟩,⟨(R u127 Z3249 127),Z7395,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4714,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1392 u95 95),(R (R Z5617 u38 38) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2623 113),(R Z6904 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3495,Z7684,Z3495,Z3495⟩⟩,⟨⟨Z579,(R Z4903 u72 72),Z579,Z579⟩,⟨Z1765,Z5983,Z1765,Z1765⟩,⟨Z2912,Z7106,Z2912,Z2912⟩,Z3703⟩,⟨⟨(R u79 Z748 79),(R (R Z5051 u76 76) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2169 106),(R Z6547 u98 98),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3093,(R (R (R Z7243 u82 82) u94 94) u108 108),Z3093,Z3093⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4356 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,(R (R (R Z5422 u38 38) u87 87) u102 102),Z1287,Z1287⟩,⟨(R Z2479 u40 40),Z6812,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7577,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4754 u72 72),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 Z1433 96),(R (R Z5678 u38 38) u102 102),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2694 u120 120),(R Z6960 u94 94),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3540,(R (R Z7726 u94 94) u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4935 u76 76) u84 84),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1817,Z6087,Z1817,Z1817⟩,⟨Z2961,(R Z7134 u98 98),Z2961,Z2961⟩,Z3746⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5106 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2237 u108 108),Z6615,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3124,(R Z7264 u82 82),Z3124,Z3124⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨Z153,Z4462,Z153,Z153⟩,⟨Z1303,(R Z5497 u87 87),Z1303,Z1303⟩,⟨(R u113 Z2531 113),(R Z6831 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z7626 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z459,(R (R Z4816 u36 36) u72 72),Z459,Z459⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5784 u36 36),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2738 113),(R Z7027 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,(R (R Z7761 u98 98) u108 108),Z3593,Z3593⟩⟩,⟨⟨Z682,(R (R Z4976 u76 76) u120 120),Z682,Z682⟩,⟨(R Z1919 u102 102),(R Z6199 u82 82),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3004,(R Z7185 u82 82),Z3004,Z3004⟩,Z3800⟩,⟨⟨Z963,(R (R Z5161 u38 38) u102 102),Z963,Z963⟩,⟨Z2312,(R Z6714 u82 82),Z2312,Z2312⟩,⟨Z3182,(R Z7296 u94 94),Z3182,Z3182⟩,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4154 u38 38) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R Z5243 u84 84),Z1038,Z1038⟩,⟨Z2358,(R (R Z6753 u82 82) u94 94),Z2358,Z2358⟩,⟨(R Z3225 u94 94),(R Z7352 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z233 65),Z4674,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1363,(R (R Z5557 u38 38) u102 102),Z1363,Z1363⟩,⟨(R u113 Z2569 113),Z6878,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3456,(R Z7651 u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z4873 u38 38) u72 72) u102 102) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5857 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2824 63),(R Z7058 u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3649⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2095,(R Z6455 u98 98),Z2095,Z2095⟩,⟨(R u127 Z3061 127),(R (R Z7228 u82 82) u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4218 u38 38) u84 84) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1256,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1256,Z1256⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6776,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7424 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4722 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1397,(R (R Z5623 u38 38) u102 102),Z1397,Z1397⟩,⟨(R u113 Z2634 113),(R Z6908 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,(R (R Z7688 u94 94) u98 98),Z3505,Z3505⟩⟩,⟨⟨Z585,(R Z4915 u76 76),Z585,Z585⟩,⟨(R Z1787 u36 36),(R Z6011 u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2927 49),Z7115,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3719⟩,⟨⟨Z758,(R (R Z5055 u76 76) u120 120),Z758,Z758⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z6559 u98 98),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3101,(R (R Z7247 u82 82) u94 94),Z3101,Z3101⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4388 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1291,(R (R (R Z5434 u38 38) u87 87) u102 102),Z1291,Z1291⟩,⟨(R u49 Z2510 49),Z6817,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3317,(R Z7585 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4772 u72 72) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1454,Z5704,Z1454,Z1454⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z6972 u98 98),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,⟨Z3557,(R Z7731 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4956 u36 36) u76 76) u87 87),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 Z1863 104),(R Z6103 u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2978,(R Z7166 u108 108),Z2978,Z2978⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5112 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2248,(R Z6655 u108 108),Z2248,Z2248⟩,⟨(R u63 Z3140 63),(R Z7280 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4498,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1307,Z5516,Z1307,Z1307⟩,⟨(R u113 Z2536 113),(R Z6836 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3392,(R (R Z7633 u94 94) u98 98),Z3392,Z3392⟩⟩,⟨⟨Z471,(R Z4822 u72 72),Z471,Z471⟩,⟨(R Z1499 u95 95),(R (R Z5792 u38 38) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2745 113),(R Z7038 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3598,(R Z7767 u98 98),Z3598,Z3598⟩⟩,⟨⟨Z690,(R Z4985 u76 76),Z690,Z690⟩,⟨Z1977,(R Z6223 u82 82),Z1977,Z1977⟩,⟨Z3009,(R (R Z7191 u82 82) u94 94),Z3009,Z3009⟩,Z3817⟩,⟨⟨(R Z967 u84 84),Z5189,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2326,(R Z6721 u98 98),Z2326,Z2326⟩,⟨Z3194,(R Z7322 u98 98),Z3194,Z3194⟩,(R Z4098 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4109 u76 76) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z978,(R (R (R (R Z5213 u38 38) u84 84) u87 87) u102 102),Z978,Z978⟩,⟨Z2339,Z6735,Z2339,Z2339⟩,⟨Z3199,(R Z7333 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4592 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1318,(R (R Z5523 u38 38) u102 102),Z1318,Z1318⟩,⟨(R u49 Z2542 49),(R Z6845 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3415,(R Z7639 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4835 u72 72) u120 120),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R (R Z5804 u38 38) u102 102) u120 120),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R Z2775 u22 22),(R Z7044 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3613,Z7852,Z3613,Z3613⟩⟩,⟨⟨Z704,(R (R (R Z4993 u38 38) u76 76) u102 102),Z704,Z704⟩,⟨(R u104 Z2007 104),Z6279,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),(R Z7199 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4175,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1075 u87 87),(R (R Z5255 u84 84) u120 120),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2375 106),(R Z6760 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3234 63),(R Z7359 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z247,Z4690,Z247,Z247⟩,⟨Z1371,Z5577,Z1371,Z1371⟩,⟨(R u49 Z2597 49),Z6888,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,Z7676,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4891 u72 72) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5870 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2860,Z7095,Z2860,Z2860⟩,Z3668⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2108 u42 42),(R Z6519 u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3079,(R Z7235 u82 82),Z3079,Z3079⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4238 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1267,(R (R Z5307 u84 84) u120 120),Z1267,Z1267⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6783 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7443 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4741 u36 36) u72 72) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1408,Z5649,Z1408,Z1408⟩,⟨Z2654,(R Z6914 u82 82),Z2654,Z2654⟩,⟨Z3521,(R (R Z7696 u94 94) u98 98),Z3521,Z3521⟩⟩,⟨⟨Z590,(R Z4920 u76 76),Z590,Z590⟩,⟨Z1797,Z6031,Z1797,Z1797⟩,⟨(R u113 Z2946 113),(R (R Z7123 u94 94) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3730⟩,⟨⟨(R u15 Z765 15),(R Z5068 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2191,(R Z6583 u108 108),Z2191,Z2191⟩,⟨Z3115,(R (R Z7253 u82 82) u98 98),Z3115,Z3115⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4434 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1296,(R (R (R Z5475 u38 38) u87 87) u102 102),Z1296,Z1296⟩,⟨(R u49 Z2524 49),(R Z6824 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7591 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4783 u72 72) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1469,(R (R (R (R Z5758 u36 36) u38 38) u102 102) u120 120),Z1469,Z1469⟩,⟨(R u49 Z2706 49),(R (R Z6987 u94 94) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3572,(R Z7742 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4964 u76 76) u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1892 u38 38),(R Z6151 u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2991 u42 42),(R Z7176 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3764⟩,⟨⟨(R Z886 u22 22),Z5134,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6683 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3162 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4066 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4114 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R Z5223 u84 84),Z985,Z985⟩,⟨Z2343,Z6744,Z2343,Z2343⟩,⟨Z3209,Z7341,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4608 u38 38) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5548 u36 36) u120 120),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2546 49),(R Z6858 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,(R Z7643 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4846 u72 72) u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z5810 u38 38) u102 102),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7049 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3635⟩,⟨⟨Z712,(R (R (R (R Z5012 u36 36) u38 38) u76 76) u102 102),Z712,Z712⟩,⟨Z2029,Z6347,Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R Z7218 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4188,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5276 u36 36) u84 84),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2384,Z6764,Z2384,Z2384⟩,⟨(R u63 Z3245 63),(R Z7391 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4704,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1388 u95 95),(R (R Z5589 u38 38) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u49 Z2610 49),(R Z6896 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R Z7681 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z562 u76 76),(R Z4900 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5959,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7102 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3686⟩,⟨⟨(R u79 Z743 79),(R Z5046 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z2115 106),(R Z6531 u94 94),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3088,(R (R Z7239 u82 82) u94 94),Z3088,Z3088⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4246 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1283,(R Z5312 u84 84),Z1283,Z1283⟩,⟨(R Z2476 u40 40),(R Z6807 u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3272 63),(R Z7568 u98 98),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4749 u72 72) u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u96 Z1421 96),(R (R Z5675 u38 38) u102 102),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2671 u36 36),Z6929,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3536,(R Z7720 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z4928 u38 38) u76 76) u84 84) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,Z6067,Z1808,Z1808⟩,⟨(R u113 Z2955 113),(R Z7131 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3739⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R (R Z5093 u38 38) u87 87) u102 102),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2212,Z6599,Z2212,Z2212⟩,⟨(R Z3121 u108 108),(R (R Z7260 u82 82) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R (R Z4016 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨Z146,Z4456,Z146,Z146⟩,⟨Z1300,(R (R (R Z5479 u38 38) u87 87) u102 102),Z1300,Z1300⟩,⟨(R u113 Z2528 113),Z6828,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3345,(R Z7596 u98 98),Z3345,Z3345⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4811 u72 72) u87 87),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,(R Z5775 u36 36),Z1491,Z1491⟩,⟨(R u113 Z2731 113),(R (R Z6996 u98 98) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3579,(R Z7757 u98 98),Z3579,Z3579⟩⟩,⟨⟨Z671,(R Z4973 u76 76),Z671,Z671⟩,⟨Z1897,(R Z6187 u82 82),Z1897,Z1897⟩,⟨(R u106 Z3001 106),(R Z7182 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3773⟩,⟨⟨Z922,(R (R Z5157 u38 38) u102 102),Z922,Z922⟩,⟨Z2295,Z6707,Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R Z7291 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4122 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z996 u24 24),(R (R Z5232 u84 84) u120 120),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2348,(R Z6749 u82 82),Z2348,Z2348⟩,⟨Z3217,(R (R Z7348 u94 94) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z226 65),Z4628,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R (R Z5554 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u49 Z2550 49),Z6873,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,(R Z7648 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4870 u38 38) u72 72) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R (R Z5814 u38 38) u102 102) u120 120),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2806,Z7055,Z2806,Z2806⟩,Z3642⟩,⟨⟨(R Z721 u94 94),(R (R Z5019 u36 36) u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),Z6447,(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u127 Z3051 127),(R Z7225 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4202 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5281 u38 38) u84 84) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2393 106),(R Z6769 u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3250 127),Z7396,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4716,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1393 u95 95),(R (R Z5619 u38 38) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2624 113),(R Z6905 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3496,Z7685,Z3496,Z3496⟩⟩,⟨⟨Z580,(R Z4907 u76 76),Z580,Z580⟩,⟨Z1782,(R Z5991 u98 98),Z1782,Z1782⟩,⟨(R u49 Z2914 49),(R Z7107 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3704⟩,⟨⟨(R u79 Z750 79),(R Z5052 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2172 106),(R (R Z6549 u98 98) u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3094,(R (R Z7244 u82 82) u94 94),Z3094,Z3094⟩,Z3883⟩⟩,⟨⟨⟨Z113,(R (R Z4360 u87 87) u120 120),Z113,Z113⟩,⟨Z1288,(R Z5423 u87 87),Z1288,Z1288⟩,⟨(R u104 Z2494 104),(R Z6813 u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3296 127),(R (R Z7578 u94 94) u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z406,(R (R (R Z4759 u38 38) u72 72) u102 102),Z406,Z406⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5679 u38 38) u102 102),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z6961 u98 98),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3542,(R Z7727 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4936 u76 76) u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u104 Z1850 104),Z6091,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2965,(R Z7135 u98 98),Z2965,Z2965⟩,Z3749⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5109,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2238 u108 108),Z6619,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3125 63),(R (R Z7267 u82 82) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨Z158,Z4464,Z158,Z158⟩,⟨Z1304,(R Z5504 u87 87),Z1304,Z1304⟩,⟨(R u113 Z2532 113),(R Z6833 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,Z7629,Z3375,Z3375⟩⟩,⟨⟨Z460,(R (R (R Z4817 u38 38) u72 72) u102 102),Z460,Z460⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5785 u36 36),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2739 113),(R Z7028 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3594,(R (R Z7762 u98 98) u108 108),Z3594,Z3594⟩⟩,⟨⟨Z683,(R Z4978 u76 76),Z683,Z683⟩,⟨(R Z1920 u102 102),(R Z6211 u82 82),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u106 Z3005 106),(R Z7186 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3810⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5162 u38 38) u102 102) u120 120),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2313,Z6715,Z2313,Z2313⟩,⟨Z3186,(R Z7297 u98 98),Z3186,Z3186⟩,(R (R (R Z4087 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4156 u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1046 u22 22),(R Z5245 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2364,(R (R Z6754 u82 82) u98 98),Z2364,Z2364⟩,⟨(R Z3226 u94 94),(R Z7354 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z237 65),Z4678,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,(R (R Z5558 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u113 Z2572 113),Z6881,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3458,(R Z7655 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5859,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),Z7065,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3651⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2096,(R Z6473 u108 108),Z2096,Z2096⟩,⟨(R u127 Z3062 127),(R Z7229 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4219 u38 38) u84 84) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,(R Z5299 u84 84),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6777,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7429 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4726 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1398,(R (R Z5624 u38 38) u102 102),Z1398,Z1398⟩,⟨(R u113 Z2635 113),(R Z6909 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3508,(R (R Z7691 u94 94) u98 98),Z3508,Z3508⟩⟩,⟨⟨Z586,(R Z4916 u76 76),Z586,Z586⟩,⟨(R Z1788 u36 36),Z6015,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2932 49),Z7116,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3722⟩,⟨⟨(R u15 Z759 15),(R Z5056 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6563 u98 98),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3106,(R (R Z7248 u82 82) u98 98),Z3106,Z3106⟩,(R (R Z3974 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4402,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1292,(R (R (R Z5445 u38 38) u87 87) u102 102),Z1292,Z1292⟩,⟨(R u49 Z2511 49),(R Z6818 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3318,(R Z7586 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4774 u36 36) u72 72) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1455,(R Z5705 u120 120),Z1455,Z1455⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z6977 u108 108),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,⟨Z3559,(R Z7732 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z4957 u38 38) u76 76) u87 87) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6131 u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2986 u42 42),Z7171,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5118 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2249,Z6659,Z2249,Z2249⟩,⟨(R u127 Z3151 127),(R Z7281 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4500,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1308,Z5517,Z1308,Z1308⟩,⟨(R u113 Z2537 113),(R Z6837 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,(R Z7634 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4823 u72 72) u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1506,(R (R (R Z5793 u38 38) u102 102) u120 120),Z1506,Z1506⟩,⟨Z2750,(R Z7040 u82 82),Z2750,Z2750⟩,⟨Z3601,(R Z7768 u98 98),Z3601,Z3601⟩⟩,⟨⟨Z691,(R Z4987 u76 76),Z691,Z691⟩,⟨(R Z2001 u40 40),(R Z6227 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3010 106),(R (R Z7192 u82 82) u98 98),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3823⟩,⟨⟨(R Z969 u87 87),(R Z5190 u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2327,Z6727,Z2327,Z2327⟩,⟨Z3195,Z7324,Z3195,Z3195⟩,(R Z4102 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4110 u76 76) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R (R Z5214 u84 84) u87 87),Z979,Z979⟩,⟨Z2340,Z6736,Z2340,Z2340⟩,⟨Z3200,(R Z7338 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4600 u38 38) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1324,Z5528,Z1324,Z1324⟩,⟨(R u49 Z2543 49),(R Z6846 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z7640 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u106 Z492 106),(R Z4836 u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1522 u22 22) u32 32),(R (R Z5805 u38 38) u102 102),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7045 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3620⟩,⟨⟨Z706,(R Z4998 u76 76),Z706,Z706⟩,⟨(R u104 Z2009 104),Z6291,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),(R Z7215 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4176,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R (R Z5268 u36 36) u38 38) u84 84) u102 102),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2378,(R Z6761 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3235 63),(R Z7360 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z249,Z4696,Z249,Z249⟩,⟨Z1375,(R Z5581 u120 120),Z1375,Z1375⟩,⟨(R u49 Z2598 49),Z6889,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z7678 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z555 79),(R Z4892 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5871,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2870,(R Z7096 u94 94),Z2870,Z2870⟩,Z3670⟩,⟨⟨(R u15 Z737 15),(R Z5043 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z2110 106),(R Z6521 u94 94),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3085,(R Z7236 u82 82),Z3085,Z3085⟩,Z3873⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4240 u84 84),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1268,(R Z5308 u84 84),Z1268,Z1268⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6790,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7448 u98 98) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (R (R Z4742 u38 38) u72 72) u76 76) u102 102),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1409,(R Z5650 u120 120),Z1409,Z1409⟩,⟨Z2665,(R Z6915 u82 82),Z2665,Z2665⟩,⟨Z3522,(R Z7702 u94 94),Z3522,Z3522⟩⟩,⟨⟨Z591,(R (R Z4923 u76 76) u84 84),Z591,Z591⟩,⟨Z1798,(R Z6035 u82 82),Z1798,Z1798⟩,⟨(R u113 Z2947 113),(R Z7125 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3732⟩,⟨⟨(R u15 Z767 15),(R Z5069 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2192,Z6587,Z2192,Z2192⟩,⟨(R Z3118 u108 108),(R (R Z7254 u82 82) u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4435 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1297,(R (R (R Z5476 u38 38) u87 87) u102 102),Z1297,Z1297⟩,⟨(R u113 Z2525 113),Z6825,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R Z7592 u98 98) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4799 u72 72) u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R (R (R Z5759 u36 36) u38 38) u102 102),Z1470,Z1470⟩,⟨(R u49 Z2707 49),(R Z6989 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3575,(R (R Z7743 u98 98) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z659 79),(R Z4966 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1893 u38 38),Z6155,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2992,(R (R Z7177 u82 82) u94 94),Z2992,Z2992⟩,Z3765⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5148 u36 36) u38 38) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2265 u42 42),Z6691,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u127 Z3163 127),(R Z7287 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4116 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R (R Z5225 u36 36) u84 84),Z986,Z986⟩,⟨Z2344,Z6745,Z2344,Z2344⟩,⟨Z3211,Z7342,Z3211,Z3211⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4612 u38 38) u102 102) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1337 u94 94),(R Z5550 u36 36),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2547 49),Z6860,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z7644 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R (R Z4859 u36 36) u38 38) u72 72) u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5811 u38 38) u102 102) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u86 Z2788 86),(R Z7050 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3637⟩,⟨⟨Z715,(R (R Z5015 u36 36) u76 76),Z715,Z715⟩,⟨(R u104 Z2061 104),(R Z6405 u94 94),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3045 127),(R (R Z7222 u82 82) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4197 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1141,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1141,Z1141⟩,⟨(R u106 Z2386 106),Z6766,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3247 63),Z7392,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4708,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1389 u95 95),(R (R (R Z5608 u36 36) u38 38) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2621 113),(R Z6901 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3491,Z7682,Z3491,Z3491⟩⟩,⟨⟨Z569,(R (R Z4901 u72 72) u120 120),Z569,Z569⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5963 u82 82),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7104,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3697⟩,⟨⟨(R u79 Z744 79),(R Z5047 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2135,(R Z6535 u98 98),Z2135,Z2135⟩,⟨Z3091,(R (R Z7240 u82 82) u94 94),Z3091,Z3091⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4334 u38 38) u87 87) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1285,(R Z5418 u87 87),Z1285,Z1285⟩,⟨Z2477,(R Z6808 u98 98),Z2477,Z2477⟩,⟨(R u127 Z3291 127),Z7574,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4750 u72 72) u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1424,(R (R Z5676 u38 38) u102 102),Z1424,Z1424⟩,⟨Z2681,Z6931,Z2681,Z2681⟩,⟨Z3538,(R (R Z7723 u94 94) u108 108),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4931 u76 76) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1812,Z6079,Z1812,Z1812⟩,⟨(R u113 Z2956 113),(R (R Z7132 u98 98) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3742⟩,⟨⟨Z811,Z5102,Z811,Z811⟩,⟨Z2214,Z6607,Z2214,Z2214⟩,⟨(R Z3122 u108 108),(R Z7261 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨Z147,(R Z4458 u120 120),Z147,Z147⟩,⟨Z1301,(R (R (R Z5480 u38 38) u87 87) u102 102),Z1301,Z1301⟩,⟨(R u113 Z2529 113),(R (R Z6829 u94 94) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,Z7604,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z452 65),(R Z4813 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,(R Z5777 u36 36),Z1492,Z1492⟩,⟨(R u113 Z2732 113),(R Z6997 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3589,(R (R Z7759 u98 98) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z676,(R Z4974 u76 76),Z676,Z676⟩,⟨Z1911,(R (R Z6191 u82 82) u94 94),Z1911,Z1911⟩,⟨Z3002,(R (R Z7183 u82 82) u108 108),Z3002,Z3002⟩,Z3774⟩,⟨⟨Z923,(R (R Z5159 u38 38) u102 102),Z923,Z923⟩,⟨Z2303,Z6711,Z2303,Z2303⟩,⟨Z3175,(R Z7292 u82 82),Z3175,Z3175⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4123 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z5234 u84 84),Z1023,Z1023⟩,⟨Z2351,(R Z6751 u82 82),Z2351,Z2351⟩,⟨Z3220,(R Z7349 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z227 65),Z4636,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,(R (R Z5555 u38 38) u102 102),Z1357,Z1357⟩,⟨(R u49 Z2551 49),(R Z6875 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,(R Z7649 u98 98),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4871 u38 38) u72 72) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R (R Z5815 u38 38) u102 102) u120 120),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u63 Z2814 63),Z7056,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3644⟩,⟨⟨(R Z722 u94 94),(R (R Z5020 u36 36) u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z6449 u94 94),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u127 Z3056 127),(R Z7226 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4206 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R (R (R (R Z5282 u38 38) u84 84) u102 102) u120 120),Z1235,Z1235⟩,⟨(R Z2398 u102 102),(R Z6774 u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3253 127),Z7422,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4718,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1394,(R (R Z5621 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u113 Z2632 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,Z7686,Z3498,Z3498⟩⟩,⟨⟨Z581,(R (R Z4911 u36 36) u76 76),Z581,Z581⟩,⟨Z1783,Z5999,Z1783,Z1783⟩,⟨(R u49 Z2920 49),(R Z7108 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3706⟩,⟨⟨(R u79 Z751 79),(R Z5053 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z2181 106),(R (R Z6551 u98 98) u108 108),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3096,(R (R Z7245 u82 82) u94 94),Z3096,Z3096⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4364 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1289,(R (R Z5428 u87 87) u120 120),Z1289,Z1289⟩,⟨(R u104 Z2495 104),Z6815,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7583 u94 94) u108 108),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4765 u72 72) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z5697,Z1447,Z1447⟩,⟨(R (R Z2696 u84 84) u120 120),Z6970,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,⟨Z3543,(R Z7729 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4952 u76 76) u87 87),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z1851 104),Z6095,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2972,(R Z7136 u98 98),Z2972,Z2972⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5110,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2240 u108 108),Z6623,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7269 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4466,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1305,Z5509,Z1305,Z1305⟩,⟨(R u113 Z2533 113),(R (R Z6834 u94 94) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,Z7631,Z3378,Z3378⟩⟩,⟨⟨Z465,(R Z4818 u72 72),Z465,Z465⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5790 u38 38) u102 102),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2743 113),Z7031,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R Z7763 u98 98),Z3595,Z3595⟩⟩,⟨⟨Z688,(R (R Z4981 u36 36) u76 76),Z688,Z688⟩,⟨(R Z1922 u102 102),(R (R Z6215 u82 82) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u106 Z3007 106),(R Z7187 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3813⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R (R Z5163 u38 38) u102 102),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2318,Z6719,Z2318,Z2318⟩,⟨Z3190,Z7304,Z3190,Z3190⟩,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4166,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),(R Z5246 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6756 u82 82),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3227 u94 94),(R Z7356 u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z238 65),Z4680,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,Z5573,Z1366,Z1366⟩,⟨(R (R Z2593 u82 82) u98 98),Z6882,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3460,Z7658,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z529 15),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5860 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2846 127),Z7067,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3661⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2104 u42 42),Z6491,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3063 127),(R Z7232 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4220 u38 38) u84 84) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1260,(R Z5301 u84 84),Z1260,Z1260⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6778,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7430,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4733 u72 72) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1402,Z5639,Z1402,Z1402⟩,⟨(R u113 Z2636 113),(R Z6911 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3510,(R (R (R Z7692 u94 94) u98 98) u108 108),Z3510,Z3510⟩⟩,⟨⟨Z587,(R Z4917 u76 76),Z587,Z587⟩,⟨(R Z1789 u36 36),Z6019,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2935,Z7117,Z2935,Z2935⟩,Z3725⟩,⟨⟨(R u15 Z760 15),(R (R Z5058 u84 84) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z6567 u98 98),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3108,(R (R Z7249 u82 82) u98 98),Z3108,Z3108⟩,(R (R Z3976 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4406,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1293,(R (R (R (R Z5464 u36 36) u38 38) u87 87) u102 102),Z1293,Z1293⟩,⟨(R u49 Z2514 49),(R Z6819 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3319,(R Z7587 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z4775 u38 38) u72 72) u84 84) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1456,(R (R (R Z5755 u36 36) u38 38) u102 102),Z1456,Z1456⟩,⟨Z2700,Z6978,Z2700,Z2700⟩,⟨Z3560,(R Z7735 u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4958 u76 76) u87 87),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1871,Z6135,Z1871,Z1871⟩,⟨(R Z2988 u42 42),Z7172,(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3761⟩,⟨⟨Z878,Z5123,Z878,Z878⟩,⟨Z2252,Z6663,Z2252,Z2252⟩,⟨(R u127 Z3152 127),(R (R Z7283 u82 82) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4502 u120 120),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1310,(R Z5518 u120 120),Z1310,Z1310⟩,⟨(R u113 Z2538 113),(R Z6838 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,(R Z7635 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z482 u42 42),(R Z4825 u72 72),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1507,(R (R Z5794 u38 38) u102 102),Z1507,Z1507⟩,⟨Z2753,(R Z7041 u82 82),Z2753,Z2753⟩,⟨Z3602,(R Z7809 u108 108),Z3602,Z3602⟩⟩,⟨⟨Z694,(R (R Z4988 u76 76) u120 120),Z694,Z694⟩,⟨(R Z2002 u40 40),(R Z6231 u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3011 106),(R Z7193 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3826⟩,⟨⟨Z972,(R (R Z5208 u84 84) u87 87),Z972,Z972⟩,⟨Z2328,Z6728,Z2328,Z2328⟩,⟨Z3196,Z7329,Z3196,Z3196⟩,(R Z4104 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24371 ok24371)
