import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s33906 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 1098987168514752560) (lf 90117)) (node (lf 352291) (lf 136349106503696) (lf 352291) (lf 352291)) (node (lf 132506252353681) (lf 91265840758792) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 990902975072010314) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033271307) (lf 3244397) (lf 1044949475376562256) (lf 5033271307)) (node (lf 61026049777679) (lf 95667980976156) (lf 61026049777679) (lf 61026049777679)) (node (lf 67626072629275) (lf 1098983321835044876) (lf 67626072629275) (lf 67626072629275)) (node (lf 16577880279) (lf 12348424200) (lf 16577880279) (lf 16577880279))) (node (node (lf 114359947894926) (lf 783712101566103580) (lf 114359947894926) (lf 114359947894926)) (node (lf 136351858475176) (lf 9298239969427482083368) (lf 136351858475176) (lf 136351858475176)) (node (lf 942183) (lf 122607895920682) (lf 942183) (lf 942183)) (node (lf 141304224653533) (lf 936852085981970444) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550627467) (lf 1117024662070427760) (lf 12550627467) (lf 12550627467)) (node (lf 57729796874311) (lf 117659958689846) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803303) (lf 115461540216914) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 936852087726800934) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3260747) (lf 1062977062656868400) (lf 1597587)) (node (lf 127005875314855) (lf 1008892084880637976) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430134419) (lf 107758515421192) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 1004423677276291154) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944059559947) (lf 3375481) (lf 8707908145663846449220) (lf 15944059559947)) (node (lf 3288670225) (lf 117658213859356) (lf 3288670225) (lf 3288670225)) (node (lf 9224371956382669815962) (lf 891794096455729172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554745) (lf 114361557975048) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 107214061076526) (lf 14161240211) (lf 14161240211)) (node (lf 9224227823600260169882) (lf 1080959575597318190) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1089999768121016514) (lf 1098971775352168490) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1007735) (lf 1044916484390125588) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186381) (lf 85771570872336) (lf 103914386186381) (lf 103914386186381)) (node (lf 99740291233317385788735498) (lf 9150666026733141884986) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 122609104027722) (lf 7315742795) (lf 7315742795)) (node (lf 3424537) (lf 103366442434602) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3293523) (lf 107764757495876) (lf 1006706695)) (node (lf 10920940892388331929608) (lf 138546787024920) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 2007261) (lf 127558314950664) (lf 2007261) (lf 2007261)) (node (lf 16443662515) (lf 1099005860212703327) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 3441023) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 7600842277067709333544) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980386013) (lf 860280998456541222) (lf 16980386013) (lf 16980386013)) (node (lf 8389615723) (lf 1044943972181000200) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910035) (lf 138551552344116) (lf 1677910035) (lf 1677910035)) (node (lf 614467) (lf 9150666020136072118318) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 122609640030256) (lf 2007269) (lf 2007269)) (node (lf 2023647) (lf 8560172037099036901396) (lf 2023647) (lf 2023647))) (node (node (lf 778263) (lf 6862972500923845558288) (lf 778263) (lf 778263)) (node (lf 100949364644900102929432590) (lf 117661569302606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314408036) (lf 909834883244310596) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227943) (lf 1062947375842476080) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133852209159) (lf 3375457) (lf 1044943977549987910) (lf 40133852209159)) (node (lf 102816082649227) (lf 16643981336) (lf 102816082649227) (lf 102816082649227)) (node (lf 16577650899) (lf 122607895674892) (lf 16577650899) (lf 16577650899)) (node (lf 16980549875) (lf 891794094777597960) (lf 16980549875) (lf 16980549875))) (node (node (lf 9346855575561) (lf 107213658325016) (lf 9346855575561) (lf 9346855575561)) (node (lf 1396180759362191382) (lf 963862685005971496) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332555735073) (lf 945847187588923430) (lf 53332555735073) (lf 53332555735073)) (node (lf 68727732084829) (lf 882782497342357516) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1261021641035644936) (lf 15033983072) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 98531217821735768226848834) (lf 16107044916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 1004423675128807474) (lf 16577781927) (lf 16577781927)) (node (lf 17249050865) (lf 103365233475622) (lf 17249050865) (lf 17249050865))) (node (node (lf 1318945) (lf 1134986279256490000) (lf 1318945) (lf 1318945)) (node (lf 53331750412361) (lf 136354475212896) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960527) (lf 1099000917779185732) (lf 7449960527) (lf 7449960527)) (node (lf 3359031) (lf 120958896275504) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 1062960569982206000) (lf 155659)) (node (lf 1876101) (lf 8043744265628499492880) (lf 1876101) (lf 1876101)) (node (lf 1080987069898670224) (lf 122606955347976) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991999184976) (lf 1044957722653294666) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5033517067) (lf 3211631) (lf 1044956072446328924) (lf 5033517067)) (node (lf 131403384971431) (lf 9150368772665060474908) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 747678908379611156) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 111055640854536) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 963877533110681628) (lf 1812111379) (lf 1812111379)) (node (lf 1414197357163462698) (lf 963865983540690990) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 876579) (lf 882798991828877354) (lf 876579) (lf 876579)) (node (lf 139104664395965) (lf 8560181039900245147660) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1286173) (lf 783705503086870544) (lf 1286173) (lf 1286173)) (node (lf 44535120437257) (lf 136351656640566) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388457) (lf 127558315606120) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326217) (lf 8707908129171172032550) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 882806693980307506) (lf 1409359877)) (node (lf 127005338427527) (lf 11274616856) (lf 127005338427527) (lf 127005338427527)) (node (lf 133605092909203) (lf 122608834625544) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011597586640) (lf 1062972121699680338) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1206980094371930122) (lf 3506553) (lf 8707908146763358076998) (lf 1206980094371930122)) (node (lf 1466419) (lf 136349911810076) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 936830092729516052) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283625) (lf 107764756545544) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15944596496403) (lf 963877534318641198) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980091037) (lf 123156980039726) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 12819333168) (lf 7047258181) (lf 7047258181)) (node (lf 974943) (lf 103366442254356) (lf 974943) (lf 974943))) (node (node (lf 121508719730829) (lf 9297861653864642740240) (lf 121508719730829) (lf 121508719730829)) (node (lf 1053962173398212802) (lf 15033172040) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040960235) (lf 120959098388572) (lf 16040960235) (lf 16040960235)) (node (lf 3375389) (lf 990893084500525098) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 120958897029212) (lf 2617368583)) (node (lf 15637881001) (lf 12482723864) (lf 15637881001) (lf 15637881001)) (node (lf 2007189) (lf 134148203995144) (lf 2007189) (lf 2007189)) (node (lf 16846315699) (lf 1099008066416705644) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 878287698908119056) (lf 5301985295) (lf 5301985295)) (node (lf 133053390676114) (lf 9150368779262130241576) (lf 133053390676114) (lf 133053390676114)) (node (lf 1135030266232520860) (lf 1004400584578973734) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599027) (lf 1062977062656868360) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 1080971125167358006) (lf 5838659603) (lf 5838659603)) (node (lf 1663171) (lf 1080963973643681844) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 129755190755376) (lf 7986815079) (lf 7986815079)) (node (lf 9445859000902036996286) (lf 9002920916466635718676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 8264925050528321617936) (lf 1319055) (lf 1319055)) (node (lf 114912858300559) (lf 136353267253326) (lf 114912858300559) (lf 114912858300559)) (node (lf 1639378441600868452) (lf 945863680263340100) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3162411) (lf 108863999754288) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 1062963873617641552) (lf 22541666230281)) (node (lf 1941675) (lf 1008926169741606936) (lf 1941675) (lf 1941675)) (node (lf 1843415) (lf 1004410478438940684) (lf 1843415) (lf 1843415)) (node (lf 16980549861) (lf 91262686642184) (lf 16980549861) (lf 16980549861))) (node (node (lf 26939175837705) (lf 107214866432024) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107859607) (lf 113260972589096) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095471648) (lf 1044940128051331110) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727329366109) (lf 1062926485121531916) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378251) (lf 1008919579315667022) (lf 1946378251) (lf 1946378251)) (node (lf 98531217821735768159698950) (lf 1008919572671742004) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500754985) (lf 1062972119552196658) (lf 66527500754985) (lf 66527500754985)) (node (lf 17248952545) (lf 945847186716229670) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830173) (lf 102264245534736) (lf 6509830173) (lf 6509830173)) (node (lf 53331750412305) (lf 138555109113976) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194343) (lf 1004418178912763974) (lf 16175194343) (lf 16175194343)) (node (lf 3522871) (lf 891820483057057840) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1062963868517138480) (lf 1138821)) (node (lf 56628003282983) (lf 8855446040869469945872) (lf 56628003282983) (lf 56628003282983)) (node (lf 50033618214931) (lf 105015306240008) (lf 50033618214931) (lf 50033618214931)) (node (lf 132507192107241) (lf 945870277333106768) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624254603) (lf 3457393) (lf 7674737355146901635140) (lf 13624254603)) (node (lf 1071961176664227982) (lf 100066027552796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855819) (lf 81370236190740) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926621122665) (lf 127550328537096) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 1116999920441557020) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648923) (lf 100067235512366) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 936842187357421610) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345000124) (lf 9002758786880050085908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129505521685) (lf 927820693310210064) (lf 51129505521685) (lf 51129505521685)) (node (lf 1663051) (lf 117660227125306) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 134153237889140) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3375377) (lf 909820588183650346) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 7674728338052042227762) (lf 4630683653)) (node (lf 1035923583082487942) (lf 95662343831576) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1728709) (lf 114355585286152) (lf 1728709) (lf 1728709)) (node (lf 7986896979) (lf 1044957723861254236) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940491) (lf 3375485) (lf 9731940491) (lf 9731940491)) (node (lf 63225878454323) (lf 9298086840443081441308) (lf 63225878454323) (lf 63225878454323)) (node (lf 12839492374438441861148) (lf 1004423673115541524) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 136905641238713) (lf 127555966140424) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 29138736029701) (lf 1597492) (lf 29138736029701) (lf 29138736029701)) (node (lf 1564847) (lf 8265069182209072152622) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 107758515421232) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 891816090245054484) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939724) (lf 756683907067609104) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8634058124478159274122) (lf 1008923970718318664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 129755191410796) (lf 16040943819) (lf 16040943819)) (node (lf 3490077) (lf 7305793452179133595690) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 891820490707484740) (lf 13355835527)) (node (lf 10994736874783047434250) (lf 123151745351704) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1761367) (lf 860278797688422412) (lf 1761367) (lf 1761367)) (node (lf 68727597867123) (lf 103363488350216) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 13892722831) (lf 13892722831)) (node (lf 169332575739954) (lf 981877083783725096) (lf 169332575739954) (lf 169332575739954)) (node (lf 778327) (lf 103365233860646) (lf 778327) (lf 778327)) (node (lf 16846315739) (lf 9002677717688710758412) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159239) (lf 589891) (lf 12282159239) (lf 12282159239)) (node (lf 1459205866317692932) (lf 119852807815220) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 6912794663) (lf 134155384815664) (lf 6912794663) (lf 6912794663)) (node (lf 1056893) (lf 8707908119275567382548) (lf 1056893) (lf 1056893))) (node (node (lf 1269903) (lf 819734300642934800) (lf 1269903) (lf 1269903)) (node (lf 113813078204559) (lf 131955757547606) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091621) (lf 1044942878508122180) (lf 139104396091621) (lf 139104396091621)) (node (lf 3359023) (lf 120958627840048) (lf 3359023) (lf 3359023)))) (node (node (node (lf 79791760533807327459983364) (lf 3195235) (lf 891820490975920196) (lf 79791760533807327459983364)) (node (lf 1548429) (lf 1135043453861691416) (lf 1548429) (lf 1548429)) (node (lf 16644833494) (lf 1004418175020449804) (lf 16644833494) (lf 16644833494)) (node (lf 8121147495) (lf 1044926379994693640) (lf 8121147495) (lf 8121147495))) (node (node (lf 82209907356971112272592904) (lf 113262784528408) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653869361651925142) (lf 131952670539816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345474257) (lf 1062940778773078054) (lf 141302345474257) (lf 141302345474257)) (node (lf 139105067245805) (lf 882806691430170636) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107127819) (lf 1117010368419266646) (lf 6107127819) (lf 6107127819)) (node (lf 1035945575865442498) (lf 1135024762163740724) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642281) (lf 107764958822468) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195139) (lf 1098969576328527910) (lf 3195139) (lf 3195139))) (node (node (lf 270353) (lf 1008885487811231760) (lf 270353) (lf 270353)) (node (lf 62127843385361) (lf 9298276029010826690656) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943791) (lf 1044943972181205062) (lf 16040943791) (lf 16040943791)) (node (lf 3506491) (lf 990899676335603760) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 1098993765584617520) (lf 1204359)) (node (lf 100617059377319) (lf 9298239956233342550032) (lf 100617059377319) (lf 100617059377319)) (node (lf 12470512453668770955282) (lf 12819333128) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 132507057856721) (lf 1044957723055947856) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13624369291) (lf 3178869) (lf 8707755023276515573828) (lf 13624369291)) (node (lf 62125695688745) (lf 981870486714122268) (lf 62125695688745) (lf 62125695688745)) (node (lf 9224371956933029675210) (lf 122607895740436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1693423836756623464) (lf 12617973768) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 14161191059) (lf 927848736896958504) (lf 14161191059) (lf 14161191059)) (node (lf 7010609527555859234970) (lf 8855274920576303972398) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 1044957720505810986) (lf 1892547) (lf 1892547)) (node (lf 1056891) (lf 103364025516052) (lf 1056891) (lf 1056891))) (node (node (lf 10478164982626875818004) (lf 1116971880478343184) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12175328519692063694914) (lf 138550948364346) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621449384) (lf 107764756766788) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3178773) (lf 1044928579018031146) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1220741) (lf 3162451) (lf 8560226096787239862322) (lf 1220741)) (node (lf 26940786663433) (lf 1080959575597105176) (lf 26940786663433) (lf 26940786663433)) (node (lf 16443400389) (lf 120952655151112) (lf 16443400389) (lf 16443400389)) (node (lf 7718199347) (lf 1099000919389798492) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537279629) (lf 3539325) (lf 10537279629) (lf 10537279629)) (node (lf 92487031319405306755432466) (lf 783718697629237288) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709890977949) (lf 1062972117538930708) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712016057) (lf 1044942872669356040) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537312403) (lf 117660831105076) (lf 10537312403) (lf 10537312403)) (node (lf 175930450772000) (lf 8265123225404600696878) (lf 175930450772000) (lf 175930450772000)) (node (lf 16443613413) (lf 122609103093808) (lf 16443613413) (lf 16443613413)) (node (lf 2056431) (lf 1044938477575929876) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 9150341744470226436112) (lf 778273) (lf 778273)) (node (lf 61028197556295) (lf 1117015860944044104) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 134155385405556) (lf 15772246187) (lf 15772246187)) (node (lf 3490079) (lf 103366038798384) (lf 3490079) (lf 3490079)))) (node (node (node (lf 891803995751956615) (lf 3277149) (lf 1062957276547874884) (lf 891803995751956615)) (node (lf 15772016811) (lf 14362001432) (lf 15772016811) (lf 15772016811)) (node (lf 12618104422856248672326) (lf 76972189679628) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724918087124272316468) (lf 81367081844744) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706439) (lf 1008913528579162128) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 8264961092519480180776) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 1004410480183771174) (lf 1827031) (lf 1827031)) (node (lf 16846119099) (lf 765688905688498188) (lf 16846119099) (lf 16846119099))) (node (node (lf 13745439023113) (lf 123158389325896) (lf 13745439023113) (lf 13745439023113)) (node (lf 125357547602052) (lf 13825065012) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 122608164421682) (lf 15638257831) (lf 15638257831)) (node (lf 8657969249) (lf 828755801064947750) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826967) (lf 927820693310439440) (lf 1826967) (lf 1826967)) (node (lf 8781650092566125297806) (lf 131956025983066) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399416036) (lf 1062957271447494724) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162419) (lf 107764756545584) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1138699) (lf 3211625) (lf 936857586761334854) (lf 1138699)) (node (lf 129754989936780) (lf 8264898035527627112476) (lf 129754989936780) (lf 129754989936780)) (node (lf 67626206978123) (lf 1044957718492545036) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130803) (lf 882798990016725000) (lf 16712130803) (lf 16712130803))) (node (node (lf 87970662170764) (lf 131954482479128) (lf 87970662170764) (lf 87970662170764)) (node (lf 12416630952) (lf 8855401018067335692328) (lf 12416630952) (lf 12416630952)) (node (lf 843877) (lf 1099000915765919782) (lf 843877) (lf 843877)) (node (lf 139105067049149) (lf 990893082487259148) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550643867) (lf 1135026965952036954) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 8264979114614571089974) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820840) (lf 108863999959110) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3285391) (lf 909828290939273254) (lf 3285391) (lf 3285391))) (node (node (lf 15100813469) (lf 117657408552976) (lf 15100813469) (lf 15100813469)) (node (lf 12396716473473078771728) (lf 122604941836296) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8855513644349823500462) (lf 1098987168514957382) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408193) (lf 936857579513495600) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 936859778536783920) (lf 155653)) (node (lf 417827) (lf 138548129792016) (lf 417827) (lf 417827)) (node (lf 131956429430990) (lf 122606686879752) (lf 131956429430990) (lf 131956429430990)) (node (lf 62129722695729) (lf 1004423676739420234) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885804043) (lf 3260781) (lf 1062963873886077008) (lf 2885804043)) (node (lf 11142328842871013457934) (lf 7600842270470639566876) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 104576584825608357357961242) (lf 1098955282677751820) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 12616859656) (lf 16577880247) (lf 16577880247))) (node (node (lf 114359947894924) (lf 878297595318222876) (lf 114359947894924) (lf 114359947894924)) (node (lf 16644513960) (lf 95662343880750) (lf 16644513960) (lf 16644513960)) (node (lf 843843) (lf 105015978311722) (lf 843843) (lf 843843)) (node (lf 141304224522429) (lf 1044938477039058956) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111115) (lf 1135043458626453624) (lf 14698111115) (lf 14698111115)) (node (lf 44535120453641) (lf 119858981978166) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404841) (lf 122609640865874) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178761) (lf 990895283255345190) (lf 3178761) (lf 3178761)))) (node (node (node (lf 873778601320824964) (lf 3293515) (lf 1099005860212703280) (lf 873778601320824964)) (node (lf 127004935774343) (lf 783718697226534936) (lf 127004935774343) (lf 127004935774343)) (node (lf 16309248211) (lf 122608700391432) (lf 16309248211) (lf 16309248211)) (node (lf 1085498367919587536) (lf 1044950569250971730) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9887580933094851559428) (lf 3408249) (lf 9003056050843736145988) (lf 9887580933094851559428)) (node (lf 7583703081) (lf 119857237147676) (lf 7583703081) (lf 7583703081)) (node (lf 1810525) (lf 1004411578487455764) (lf 1810525) (lf 1810525)) (node (lf 16712130793) (lf 120958627840008) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161436819) (lf 878301994572759086) (lf 14161436819) (lf 14161436819)) (node (lf 12685107357) (lf 113261375242286) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 1099000916034355242) (lf 1876069) (lf 1876069)) (node (lf 1007727) (lf 1062930883168043028) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 7600761199080276983824) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314800843) (lf 13825065032) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 114361826533456) (lf 7315742763) (lf 7315742763)) (node (lf 3473689) (lf 882806693443436586) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 108864269123654) (lf 1543577607)) (node (lf 12416524455) (lf 100060390408216) (lf 12416524455) (lf 12416524455)) (node (lf 1810581) (lf 129755190755336) (lf 1810581) (lf 1810581)) (node (lf 16577880275) (lf 1099005867393450088) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 102266796662930) (lf 7895990182247599030312) (lf 102266796662930) (lf 102266796662930)) (node (lf 15101304989) (lf 1004396186532397094) (lf 15101304989) (lf 15101304989)) (node (lf 8389615707) (lf 1062958370958917640) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910023) (lf 107214598111286) (lf 1677910023) (lf 1677910023)) (node (lf 680003) (lf 9298239972726016966702) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 122610311200816) (lf 1876165) (lf 1876165)) (node (lf 2023615) (lf 9002893894868871446548) (lf 2023615) (lf 2023615))) (node (node (lf 10551960966120767406094) (lf 783705504831881232) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 100949364644899552838074382) (lf 119860592590926) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1639371844329750628) (lf 1004413780731969604) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3309863) (lf 1098976173398310960) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 1062958376059502662) (lf 13745036271621)) (node (lf 1053944579064422538) (lf 16912449560) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16577650887) (lf 122608164110348) (lf 16577650887) (lf 16577650887)) (node (lf 139104933028069) (lf 1044916484389896200) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 26939175854093) (lf 107214061027352) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957927) (lf 1008898681950765096) (lf 101717107957927) (lf 101717107957927)) (node (lf 12987084341976450695248) (lf 1004418176765280294) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 68727732019293) (lf 936825693676109836) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1261025489527685128) (lf 16107724912) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 98530627489893313900199942) (lf 16643981364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 1044940128856637490) (lf 15503777959) (lf 15503777959)) (node (lf 17249050849) (lf 882796790993518630) (lf 17249050849) (lf 17249050849))) (node (node (lf 2214830105) (lf 100065222246416) (lf 2214830105) (lf 2214830105)) (node (lf 62127843434569) (lf 138553498501216) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449731119) (lf 1004413780866187334) (lf 7449731119) (lf 7449731119)) (node (lf 3408183) (lf 127555966140464) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 945870276460675120) (lf 286739)) (node (lf 15302197380) (lf 8855401004873196158992) (lf 15302197380) (lf 15302197380)) (node (lf 1080987069898670224) (lf 12818186248) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 111225898279995991999184944) (lf 1062960569982378058) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 9597722763) (lf 3285391) (lf 1062970470955843676) (lf 9597722763)) (node (lf 855780147877691534) (lf 9297942725255005323292) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139083) (lf 1004393986301149204) (lf 138003542139083) (lf 138003542139083)) (node (lf 9150697582724241866934) (lf 114354578391048) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 981870486713819164) (lf 3422724115) (lf 3422724115)) (node (lf 1414197357163462682) (lf 1008901980485484590) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 106994141370981130044981282) (lf 1004410480452206634) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104127525053) (lf 8707800028486463782924) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15944730714125) (lf 79168327057424) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259970569) (lf 138550679928886) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899561) (lf 129755191378028) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178765) (lf 101166478655530) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 1098979476094484530) (lf 4630585349)) (node (lf 127005875298439) (lf 1008898681950502936) (lf 127005875298439) (lf 127005875298439)) (node (lf 133605361344659) (lf 111063492804616) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 1098993765584724050) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094170578948) (lf 3539321) (lf 9003056051943247773766) (lf 1206980094170578948)) (node (lf 32439284441139) (lf 138548935098396) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057693) (lf 1004417076045676564) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249018101) (lf 108864268189704) (lf 17249018101) (lf 17249018101))) (node (node (lf 29138736029715) (lf 1008913530592428078) (lf 29138736029715) (lf 29138736029715)) (node (lf 138551150198940) (lf 131953073193006) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852630117) (lf 12617244720) (lf 7852630117) (lf 7852630117)) (node (lf 14093889000144529899614) (lf 936849887495585812) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 6936696433977169445004) (lf 6420223621556246741008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 981897982089117834) (lf 16107044936) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846266603) (lf 122610311987292) (lf 16846266603) (lf 16846266603)) (node (lf 3391773) (lf 1062950678538584106) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 127555966795880) (lf 4764917767)) (node (lf 127555698237606) (lf 1008908577555300376) (lf 127555698237606) (lf 127555698237606)) (node (lf 16443482261) (lf 134155384815624) (lf 16443482261) (lf 16443482261)) (node (lf 16309182643) (lf 747674506507681800) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 878294295977984016) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322962) (lf 819747494782468136) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1826911) (lf 105015709843494) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 1099005860212703240) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 1135014320695902262) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 12482723892) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 129749620613168) (lf 7047274567) (lf 7047274567)) (node (lf 8658067577) (lf 8560226080294565445652) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 8855220860888101011472) (lf 1564833) (lf 1564833)) (node (lf 131405666967751) (lf 138552290541646) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091627) (lf 1004418178778546244) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195179) (lf 111063023042608) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3514795) (lf 1044956072177893468) (lf 40133852274697)) (node (lf 12684976269) (lf 1117015860944044056) (lf 12684976269) (lf 12684976269)) (node (lf 2040023) (lf 1004411577950584844) (lf 2040023) (lf 2040023)) (node (lf 1135043461982863588) (lf 101166210138120) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44531361882121) (lf 13086818328) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 117659019165736) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450596896) (lf 1044926379995160614) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 14020102025499227619436) (lf 1098955282677366796) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959660571) (lf 1080977173353726030) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 1080977167783411764) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227497) (lf 1099000916571226162) (lf 62129454227497) (lf 62129454227497)) (node (lf 1157563659344281824) (lf 990883183661023270) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 2214797329) (lf 8855274904083629555728) (lf 2214797329) (lf 2214797329)) (node (lf 62127843434513) (lf 8265105228598277226574) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 990900776048754758) (lf 16175194319) (lf 16175194319)) (node (lf 3359035) (lf 909834881834975280) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1098992666072973360) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 9150593946049359642640) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12470512453668972421186) (lf 122607492284424) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 132507192107217) (lf 990906273606893648) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11476787339) (lf 3482023) (lf 7748524331441874059332) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 8264961085922410414108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410684874907) (lf 122605479002132) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515496) (lf 129749620228104) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10134659219) (lf 1135014318951071772) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 8855256906177794457646) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876163) (lf 1004418177033715754) (lf 1876163) (lf 1876163)) (node (lf 9445872513899808129212) (lf 765693303735009300) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129505521677) (lf 963849490866044944) (lf 51129505521677) (lf 51129505521677)) (node (lf 58829979639883) (lf 123157785346106) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080992019110461608) (lf 134152767570015) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3408145) (lf 936842186350526506) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3260753) (lf 9002893911361545863218) (lf 10000375941)) (node (lf 1035927981128999046) (lf 11677319192) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 2007251) (lf 122609505796104) (lf 2007251) (lf 2007251)) (node (lf 7986896947) (lf 1062970465587028060) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537246859) (lf 3391869) (lf 10537246859) (lf 10537246859)) (node (lf 63225610002451) (lf 8265105201110486532124) (lf 63225610002451) (lf 63225610002451)) (node (lf 1567320846489067548) (lf 1044916484390510612) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16712114361) (lf 891820483057057800) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182728842672787832836) (lf 113254932578339) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 21475229728) (lf 9150512897748741242926) (lf 21475229728) (lf 21475229728)) (node (lf 16443580645) (lf 122608700391472) (lf 16443580645) (lf 16443580645)) (node (lf 2105567) (lf 909830488754569236) (lf 2105567) (lf 2105567))) (node (node (lf 8117414155484147122316) (lf 92368640737296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1695823) (lf 1080981565829988424) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 129757338894444) (lf 16040943787) (lf 16040943787)) (node (lf 3522845) (lf 8560172049193664806954) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 936856486981271620) (lf 11208417415)) (node (lf 10994736881380117200906) (lf 131948912115736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 65426781003847) (lf 1004393985764278284) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329415221) (lf 882782497342062600) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222795) (lf 107212047974416) (lf 11745222795) (lf 11745222795)) (node (lf 1387172460461703188) (lf 1008898681950601256) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 778319) (lf 122608164323366) (lf 778319) (lf 778319)) (node (lf 16846315707) (lf 747674507178983436) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642887) (lf 1597512) (lf 14429642887) (lf 14429642887)) (node (lf 11953940559313576148996) (lf 123151745351732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 105015709941810) (lf 16040927463) (lf 16040927463)) (node (lf 8658034801) (lf 9003056024455457079316) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564827) (lf 837748699420852240) (lf 1564827) (lf 1564827)) (node (lf 131405532717199) (lf 136353804124246) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177957) (lf 1044942872669577284) (lf 16175177957) (lf 16175177957)) (node (lf 3506479) (lf 127555697705008) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79791760605864921497911300) (lf 3309923) (lf 936856487249707076) (lf 79791760605864921497911300)) (node (lf 1941693) (lf 6420223628153316507676) (lf 1941693) (lf 1941693)) (node (lf 1794139) (lf 990868890211549196) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 1062940778772611080) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907429036952849072136) (lf 117660831105048) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 136350717116456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821457) (lf 1062972118746890278) (lf 17248821457) (lf 17248821457)) (node (lf 139105067245789) (lf 891813890684928012) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 1135024766928781398) (lf 6107389979) (lf 6107389979)) (node (lf 963883583311200390) (lf 1080987063388209204) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129453998121) (lf 107764488331332) (lf 62129453998121) (lf 62129453998121)) (node (lf 3219847) (lf 9002812839971183280166) (lf 3219847) (lf 3219847))) (node (node (lf 6509830161) (lf 1080943082922901520) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192721) (lf 9298276037806919712880) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 1044957722384859206) (lf 16040911055) (lf 16040911055)) (node (lf 3522875) (lf 1044942872669356080) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3424585) (lf 1044956066809086000) (lf 1597575)) (node (lf 96218610196615) (lf 9298275985030361579536) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020456222074355730) (lf 12617244680) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303419347153) (lf 1062963868517261392) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624500363) (lf 3277173) (lf 9002902928456405270596) (lf 13624500363)) (node (lf 3288719377) (lf 1008892084880998428) (lf 3288719377) (lf 3288719377)) (node (lf 8191345281055680184474) (lf 122608164175892) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1693423836756607080) (lf 107764488110088) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12013723795) (lf 963877533915988008) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 11677532206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 1062954526829281322) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 882786895388868628) (lf 1056887) (lf 1056887))) (node (node (lf 10478164982626875817996) (lf 1134986279256260624) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12175256455500754599946) (lf 8265069188806141919290) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 122608701374532) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 1062942977795948586) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 9002947954557074407474) (lf 13221666949)) (node (lf 57727649128487) (lf 1116988373152940056) (lf 57727649128487) (lf 57727649128487)) (node (lf 14161584277) (lf 122610311200776) (lf 14161584277) (lf 14161584277)) (node (lf 16577896691) (lf 1062977068226936936) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246853) (lf 3359103) (lf 10537246853) (lf 10537246853)) (node (lf 102816619585683) (lf 6715398561528040243240) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353243) (lf 1098983322371915796) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360888) (lf 1062957271447273480) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312389) (lf 119859854393396) (lf 10537312389) (lf 10537312389)) (node (lf 1597507) (lf 8855446057362144362542) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 114355585286192) (lf 15906676933) (lf 15906676933)) (node (lf 2056415) (lf 1062952876085444628) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 9297915697060171284496) (lf 221207) (lf 221207)) (node (lf 43435743043599) (lf 1135030259721961544) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 891820484734795844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522847) (lf 882803388063301680) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271623) (lf 3293533) (lf 1098986073566904388) (lf 13745036271623)) (node (lf 12550758539) (lf 14630469656) (lf 12550758539) (lf 12550758539)) (node (lf 12618104422856248672278) (lf 122604942131212) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724936101522781798452) (lf 101165002031112) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892968591) (lf 1080971122617221136) (lf 13892968591) (lf 13892968591)) (node (lf 1396146124410372118) (lf 102265856147496) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1827023) (lf 1004411579695415334) (lf 1827023) (lf 1827023)) (node (lf 9298289549712696230074) (lf 828755799320117260) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143619751945) (lf 131954482479176) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 14362001460) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047)) (node (lf 1056881) (lf 8560054953404329705510) (lf 1056881) (lf 1056881))) (node (node (lf 1564815) (lf 963849490866274320) (lf 1564815) (lf 1564815)) (node (lf 8781650092566125265038) (lf 136354072559706) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1062972120760156228) (lf 1957999) (lf 1957999)) (node (lf 3375413) (lf 108864268189744) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1006739467) (lf 3309929) (lf 1044943977818423366) (lf 1006739467)) (node (lf 1433647) (lf 8855193845887406506012) (lf 1433647) (lf 1433647)) (node (lf 51133398212635) (lf 1062954524816015372) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130791) (lf 891806189405683720) (lf 16712130791) (lf 16712130791))) (node (node (lf 936836693155233932) (lf 136352529055768) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 136351858475176) (lf 8855446054063609479208) (lf 136351858475176) (lf 136351858475176)) (node (lf 876645) (lf 122606955397162) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 1044936278015803404) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698127515) (lf 1080987068958376032) (lf 14698127515) (lf 14698127515)) (node (lf 44535120453701) (lf 12214403126) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807456308923179341512744) (lf 122608835559494) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293443) (lf 936849888703545382) (lf 3293443) (lf 3293443))) (node (node (lf 15100813457) (lf 119856431841296) (lf 15100813457) (lf 15100813457)) (node (lf 132506252353743) (lf 81370235961352) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 1099000917913403462) (lf 1974385) (lf 1974385)) (node (lf 3440961) (lf 990900775847247920) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 990902974870536240) (lf 90119)) (node (lf 1384581) (lf 7896134284241535614992) (lf 1384581) (lf 1384581)) (node (lf 123159329751184) (lf 105014769303560) (lf 123159329751184) (lf 123159329751184)) (node (lf 62129722499121) (lf 1044946177043005514) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033287691) (lf 3309933) (lf 1098992670905106512) (lf 5033287691)) (node (lf 11142328842871013425166) (lf 8264925057125391384604) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 104576584825608357357895706) (lf 1099000914021089292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 107756703318024) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 107212853116956) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 11677368366) (lf 1531963) (lf 1531963)) (node (lf 843811) (lf 122608164356138) (lf 843811) (lf 843811)) (node (lf 139104664527069) (lf 7305793435686459179020) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698373275) (lf 702640708586242064) (lf 14698373275) (lf 14698373275)) (node (lf 57729259986953) (lf 123157516910646) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 122610311954524) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211529) (lf 1044938478783889446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3359055) (lf 1099008059235991600) (lf 1089541)) (node (lf 100617059360903) (lf 92362466721816) (lf 100617059360903) (lf 100617059360903)) (node (lf 14698569875) (lf 108864469516296) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731837136) (lf 1044957723190165586) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9887580933094851559428) (lf 3424633) (lf 9003074065242245660740) (lf 9887580933094851559428)) (node (lf 7583703057) (lf 123155772080156) (lf 7583703057) (lf 7583703057)) (node (lf 68725987057755) (lf 909808494965243924) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775456441) (lf 127555697704968) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 107214061240366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091067) (lf 117659421818926) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 12819300400) (lf 7315726437) (lf 7315726437)) (node (lf 1007711) (lf 1098959680723877908) (lf 1007711) (lf 1007711))) (node (node (lf 121506572181645) (lf 8264843985735028801552) (lf 121506572181645) (lf 121506572181645)) (node (lf 120410416439435) (lf 14362001480) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960523) (lf 122609506680912) (lf 7449960523) (lf 7449960523)) (node (lf 3490073) (lf 909828291207708714) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 111063292379210) (lf 2617319431)) (node (lf 15637749927) (lf 12214255640) (lf 15637749927) (lf 15637749927)) (node (lf 2007237) (lf 129749620613128) (lf 2007237) (lf 2007237)) (node (lf 16577880243) (lf 1099008064269221996) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 3539327) (lf 5301723147) (lf 5301723147)) (node (lf 133053390700723) (lf 8264925063722461151272) (lf 133053390700723) (lf 133053390700723)) (node (lf 139103322218653) (lf 105014500917286) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 1098987168514752520) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 13087719478) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 9298276001523035996206) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 127556167467056) (lf 1892455) (lf 1892455)) (node (lf 1958111) (lf 8560181044298291658772) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 95667175669776) (lf 1319067) (lf 1319067)) (node (lf 114912858300615) (lf 123159127523406) (lf 114912858300615) (lf 114912858300615)) (node (lf 1639378441600868458) (lf 936856481008582724) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3326247) (lf 12617973808) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133315338245) (lf 3440993) (lf 936859785516154954) (lf 40133315338245)) (node (lf 1548459) (lf 1008919572671741976) (lf 1548459) (lf 1548459)) (node (lf 14430036119) (lf 882810539720867852) (lf 14430036119) (lf 14430036119)) (node (lf 16980582645) (lf 1098959680723648520) (lf 16980582645) (lf 16980582645))) (node (node (lf 26939175854089) (lf 13086654488) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107957911) (lf 1080956277062434856) (lf 101717107957911) (lf 101717107957911)) (node (lf 12986944728738600452128) (lf 990896932522786854) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 70926889558125) (lf 990868890009862156) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1261025489527668744) (lf 16644595832) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 98531217785703672605851654) (lf 16912449588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 1044957721042681906) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018097) (lf 891803990382477350) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830097) (lf 7896026197850478526480) (lf 2214830097) (lf 2214830097)) (node (lf 44535523123217) (lf 136355548954736) (lf 44535523123217) (lf 44535523123217)) (node (lf 110620845065368920025317422) (lf 1004417079401119814) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424567) (lf 129754989428784) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 990906273405468720) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 9150548910053085855760) (lf 1368103) (lf 1368103)) (node (lf 131956429430928) (lf 6375735304) (lf 131956429430928) (lf 131956429430928)) (node (lf 111225898279995991998988336) (lf 1062972121162809418) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10403029131) (lf 3375473) (lf 1098999267974873180) (lf 10403029131)) (node (lf 1071961176664260774) (lf 85766739230748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733373595) (lf 765693306889125908) (lf 121510733373595) (lf 121510733373595)) (node (lf 2039929) (lf 115454224236552) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 981891931620196380) (lf 5570207763) (lf 5570207763)) (node (lf 1414197357163397146) (lf 1080959575597154350) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1892581) (lf 1004411579963850794) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131228) (lf 747678905225494548) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237069845) (lf 79169669234704) (lf 51129237069845) (lf 51129237069845)) (node (lf 57729796874249) (lf 12482838586) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803241) (lf 129754720993375) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293453) (lf 103365501911082) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 936852088532107314) (lf 1409392645)) (node (lf 819750800968704134) (lf 1080956277062172696) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8929206034056095482002) (lf 111057050353672) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 1099000918718709842) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206980094371930116) (lf 3187075) (lf 9003074085033454960744) (lf 1206980094371930116)) (node (lf 30240126951443) (lf 7896134290838605381660) (lf 30240126951443) (lf 30240126951443)) (node (lf 1567320846489067610) (lf 1004418175557320724) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141303956283577) (lf 114361826410504) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29139004465171) (lf 1080971124630487086) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564859) (lf 136351119769646) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 14966816816) (lf 7315693637) (lf 7315693637)) (node (lf 2105595) (lf 1098979474081218580) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 756683905725431824) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1053955576127045770) (lf 16643981384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726091) (lf 127556168155240) (lf 15906726091) (lf 15906726091)) (node (lf 3440925) (lf 1098979475557613610) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 129754990051436) (lf 4765048839)) (node (lf 1400875) (lf 589848) (lf 1400875) (lf 1400875)) (node (lf 16443285653) (lf 666609717040283660) (lf 16443285653) (lf 16443285653)) (node (lf 9224480056519836713138) (lf 76969035268104) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 878297594512916496) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412501) (lf 92363808997416) (lf 64324987412501) (lf 64324987412501)) (node (lf 794719) (lf 122607895887910) (lf 794719) (lf 794719)) (node (lf 16980599003) (lf 666609713886167052) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159251) (lf 1008913531397734458) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 589876) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 129757338239024) (lf 7047274535) (lf 7047274535)) (node (lf 8658067569) (lf 8707800032884510294036) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826977) (lf 9150368766067990708240) (lf 1826977) (lf 1826977)) (node (lf 114912858267791) (lf 119861129461846) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177963) (lf 990899676537126980) (lf 16175177963) (lf 16175177963)) (node (lf 3309867) (lf 114361557975088) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3539297) (lf 1062970470687408220) (lf 40134926016521)) (node (lf 15906349227) (lf 1117024657037197336) (lf 15906349227) (lf 15906349227)) (node (lf 16711950551) (lf 1004417075508805644) (lf 16711950551) (lf 16711950551)) (node (lf 2023543) (lf 103365233393672) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398541) (lf 548888) (lf 44533509398541) (lf 44533509398541)) (node (lf 7010591510958326464662) (lf 119858042454056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305041) (lf 1044957720237375526) (lf 15101305041) (lf 15101305041)) (node (lf 14020102025499227619420) (lf 9002812825677532119052) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107144219) (lf 1008923977362178134) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 1135020364117164084) (lf 118211393151111) (lf 118211393151111)) (node (lf 66527500738633) (lf 12819333304) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162371) (lf 1044926379994775590) (lf 3162371) (lf 3162371))) (node (node (lf 270361) (lf 9664266256) (lf 270361) (lf 270361)) (node (lf 62128917192777) (lf 8265123242996786741326) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 1004423676470984774) (lf 16175194287) (lf 16175194287)) (node (lf 3391803) (lf 936856480001851440) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1044950569250865200) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 9298167898639304491024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12470404365078690807826) (lf 12819300360) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 132507192074449) (lf 1004423677142073424) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13624270987) (lf 3506545) (lf 8117459212916736180292) (lf 13624270987)) (node (lf 3288719401) (lf 102265050841116) (lf 3288719401) (lf 3288719401)) (node (lf 138003407855771) (lf 1004400583371014164) (lf 138003407855771) (lf 138003407855771)) (node (lf 1693423836756623476) (lf 134148203610120) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10403094675) (lf 878297596123529256) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 102266258800686) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 1004423674591936554) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 9002776801278559600660) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51129237020685) (lf 1008885487810838544) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081278475) (lf 131953878499386) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117020816129425576) (lf 134155385372788) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457297) (lf 945849385739485226) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1155205) (lf 3293521) (lf 7674737345251296985138) (lf 1155205)) (node (lf 1035927981531652230) (lf 927837185984806936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728661) (lf 115455096930312) (lf 1728661) (lf 1728661)) (node (lf 8255332435) (lf 1062972122370768988) (lf 8255332435) (lf 8255332435))) (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878437907) (lf 9298167905236374257692) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101305051) (lf 1044957719029415956) (lf 15101305051) (lf 15101305051)) (node (lf 17249018089) (lf 936856480001851400) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182836929063844724740) (lf 113262784528436) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 21475885088) (lf 8265105211006091182126) (lf 21475885088) (lf 21475885088)) (node (lf 15638241477) (lf 108858027065392) (lf 15638241477) (lf 15638241477)) (node (lf 2105535) (lf 936852086518841364) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615890572) (lf 8264898028930557345808) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535523139655) (lf 1008926169741606984) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 134153237921908) (lf 16846250187) (lf 16846250187)) (node (lf 3359007) (lf 8560181056392919564330) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3178845) (lf 990899682509815876) (lf 13355901063)) (node (lf 12550791339) (lf 138546787188760) (lf 12550791339) (lf 12550791339)) (node (lf 47834326425623) (lf 860280996711710732) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867061) (lf 891789696731021320) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706443) (lf 927848735286345744) (lf 13892706443) (lf 13892706443)) (node (lf 169332575739924) (lf 1080956277062271016) (lf 169332575739924) (lf 169332575739924)) (node (lf 1843423) (lf 882810541465698342) (lf 1843423) (lf 1843423)) (node (lf 16846250203) (lf 828753600296828940) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429905047) (lf 113262784528456) (lf 14429905047) (lf 14429905047)) (node (lf 11953940559313576148996) (lf 131948912115764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 122607895986226) (lf 16577798375) (lf 16577798375)) (node (lf 8658034785) (lf 9003074038853966594068) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826971) (lf 79169669464080) (lf 1826971) (lf 1826971)) (node (lf 8781650092566125297862) (lf 138552827412566) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517101) (lf 1044957722250641476) (lf 16980517101) (lf 16980517101)) (node (lf 3211569) (lf 129754720993328) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869319544422404) (lf 3342691) (lf 990899682778251332) (lf 79791760605869319544422404)) (node (lf 1941645) (lf 756690504137375772) (lf 1941645) (lf 1941645)) (node (lf 51133398278219) (lf 1004423672578670604) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147447) (lf 93461709930504) (lf 8121147447) (lf 8121147447))) (node (node (lf 114908697059469) (lf 119859854393368) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653868811560468630) (lf 138549740404776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206689) (lf 1098983323579875366) (lf 15101206689) (lf 15101206689)) (node (lf 139105067245757) (lf 909828289194442764) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361555) (lf 1008926176385433690) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177349128326) (lf 1135039055815114804) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500509225) (lf 122608701341764) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227907) (lf 103366442401830) (lf 3227907) (lf 3227907))) (node (node (lf 794657) (lf 1116971880478736400) (lf 794657) (lf 794657)) (node (lf 12396716473473078771784) (lf 134153237332063) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16040911023) (lf 1062958370959122502) (lf 16040911023) (lf 16040911023)) (node (lf 3350935) (lf 1062957271447273520) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 1062970465587003440) (lf 1204363)) (node (lf 127005338443943) (lf 10469212184) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698602707) (lf 14966816776) (lf 14698602707) (lf 14698602707)) (node (lf 141303419314385) (lf 1062972121565462608) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 8560226106682844512324) (lf 7453250302387237781643)) (node (lf 7583703087) (lf 1080949679992668188) (lf 7583703087) (lf 7583703087)) (node (lf 9224371956933029675162) (lf 882786897200971796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554793) (lf 108863999754248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161207443) (lf 1008913530189774888) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 963865983540854830) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 1062942977796333610) (lf 1925315) (lf 1925315)) (node (lf 1056879) (lf 936830091722620948) (lf 1056879) (lf 1056879))) (node (node (lf 10478164982626875768844) (lf 6420169578360718196752) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12175328513094792527882) (lf 8265105217603160948794) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449976939) (lf 108864268394566) (lf 7449976939) (lf 7449976939)) (node (lf 3375385) (lf 1098971775351783466) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1613957) (lf 3227987) (lf 9003056040948131495986) (lf 1613957)) (node (lf 57727112241161) (lf 426008) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443400341) (lf 127556167467016) (lf 16443400341) (lf 16443400341)) (node (lf 16846332147) (lf 1062977062656868447) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 3383707) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133603213631667) (lf 783718698971414568) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832853149) (lf 1098959680724262932) (lf 14832853149) (lf 14832853149)) (node (lf 2056315) (lf 1098986069003108360) (lf 2056315) (lf 2056315))) (node (node (lf 85771907383428) (lf 123158389325876) (lf 85771907383428) (lf 85771907383428)) (node (lf 565315) (lf 9150593962542034059310) (lf 565315) (lf 565315)) (node (lf 1941733) (lf 122609505796144) (lf 1941733) (lf 1941733)) (node (lf 2056383) (lf 1098981673104474132) (lf 2056383) (lf 2056383))) (node (node (lf 221199) (lf 783705503489703952) (lf 221199) (lf 221199)) (node (lf 61028197523471) (lf 1135039055815114824) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 1004411581708681284) (lf 1941613) (lf 1941613)) (node (lf 3162407) (lf 936846584397054000) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541129293831) (lf 3342685) (lf 909835988728627270) (lf 22541129293831)) (node (lf 15772115115) (lf 15033171992) (lf 15772115115) (lf 15772115115)) (node (lf 12618104422856248573974) (lf 1004400582834143244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028083) (lf 103364025286664) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 1116999919636250640) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1396180759362289702) (lf 8264979106917989695528) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1843297) (lf 1004413778718703654) (lf 1843297) (lf 1843297)) (node (lf 2072701) (lf 101164465389580) (lf 2072701) (lf 2072701))) (node (node (lf 10330320810210796666888) (lf 13826023502) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 47834058006599) (lf 14630469684) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 1004410480989077554) (lf 16040911015) (lf 16040911015)) (node (lf 1056865) (lf 801731996492890150) (lf 1056865) (lf 1056865))) (node (node (lf 1826959) (lf 1008885487811067920) (lf 1826959) (lf 1826959)) (node (lf 8781650092016033906830) (lf 138553095848026) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 1098986074036666436) (lf 7584211023) (lf 7584211023)) (node (lf 3391797) (lf 111063291478064) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1812045835) (lf 3178861) (lf 990902981313134666) (lf 1812045835)) (node (lf 26941189349415) (lf 783712100559470620) (lf 26941189349415) (lf 26941189349415)) (node (lf 50033349713947) (lf 1062926485121916940) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130775) (lf 1044928579017981960) (lf 16712130775) (lf 16712130775))) (node (node (lf 114358941237388) (lf 138551552344088) (lf 114358941237388) (lf 114358941237388)) (node (lf 16644513974) (lf 9150593959243499175976) (lf 16644513974) (lf 16644513974)) (node (lf 942181) (lf 860285396771553322) (lf 942181) (lf 942181)) (node (lf 141304224719069) (lf 1062950676525318156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 1117015865977405536) (lf 12550627475) (lf 12550627475)) (node (lf 57729259987013) (lf 963870381587365942) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 111063493705802) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3318163) (lf 1044936279760633894) (lf 3318163) (lf 3318163))) (node (node (lf 123156108116112) (lf 123154966773776) (lf 123156108116112) (lf 123156108116112)) (node (lf 123709085573265) (lf 122605478772744) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946281) (lf 945866978798223434) (lf 62129856946281) (lf 62129856946281)) (node (lf 3473729) (lf 1044943972181000240) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155655) (lf 3195205) (lf 1044946171204288560) (lf 155655)) (node (lf 1876137) (lf 9150512881256066826256) (lf 1876137) (lf 1876137)) (node (lf 131955422773392) (lf 93464864047112) (lf 131955422773392) (lf 131955422773392)) (node (lf 62129454063665) (lf 1044946171204460618) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2885902347) (lf 3342701) (lf 990907379359645778) (lf 2885902347)) (node (lf 96218744414351) (lf 8855220867485170778140) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 860278798225293332) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 108856349163528) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 107212853280796) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 927837185984856110) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 942187) (lf 882810541734133802) (lf 942187) (lf 942187)) (node (lf 139104664527037) (lf 8560172032700990390284) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8043618171440365453450) (lf 756683904919994384) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729796874309) (lf 131953610063926) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803301) (lf 127556168122472) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293449) (lf 8560172046994641551398) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3440975) (lf 103366442500146) (lf 872488965)) (node (lf 127005875364007) (lf 92363808899096) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410953375891) (lf 108858027065352) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731804368) (lf 1062964968028889170) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1206973497100812292) (lf 3449251) (lf 8560226107782356140102) (lf 1206973497100812292)) (node (lf 11216124826914795094032) (lf 131951865233436) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332555816989) (lf 1004413777510744084) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130745) (lf 129754720993288) (lf 16712130745) (lf 16712130745))) (node (node (lf 1220629) (lf 927848737299611694) (lf 1220629) (lf 1220629)) (node (lf 139100906021021) (lf 119858445107246) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852597349) (lf 14966784048) (lf 7852597349) (lf 7852597349)) (node (lf 974959) (lf 9002812830075578630164) (lf 974959) (lf 974959))) (node (node (lf 121508719730837) (lf 8855139796094808195088) (lf 121508719730837) (lf 121508719730837)) (node (lf 129207314768011) (lf 14630469704) (lf 129207314768011) (lf 129207314768011)) (node (lf 7181262891) (lf 122609640898642) (lf 7181262891) (lf 7181262891)) (node (lf 3522841) (lf 936849888971980842) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 114361827262544) (lf 4764803079)) (node (lf 128105521160359) (lf 1008906378532012056) (lf 128105521160359) (lf 128105521160359)) (node (lf 1613973) (lf 129757338238984) (lf 1613973) (lf 1613973)) (node (lf 16846315731) (lf 1099008059235991647) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723143) (lf 107212047581200) (lf 5301723143) (lf 5301723143)) (node (lf 133053122240658) (lf 8855220874082240544808) (lf 133053122240658) (lf 133053122240658)) (node (lf 16980353181) (lf 122606686961702) (lf 16980353181) (lf 16980353181)) (node (lf 8255135803) (lf 1044949469739221000) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 1008913531129298998) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 12214255668) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 127550328922160) (lf 7449944167) (lf 7449944167)) (node (lf 1958079) (lf 9002902902068126203924) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 7895990169053459496976) (lf 1319063) (lf 1319063)) (node (lf 131405666967755) (lf 131955220676686) (lf 131405666967755) (lf 131405666967755)) (node (lf 1639378441399517284) (lf 1004417079266902084) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424553) (lf 107764488110128) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 1044949475108126800) (lf 40133852209157)) (node (lf 1400973) (lf 1008923970718318616) (lf 1400973) (lf 1400973)) (node (lf 9076798001593970114710) (lf 882782499154460684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114405) (lf 765703198936973320) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143082815497) (lf 107214597963800) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669491) (lf 1134999473396187176) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695200) (lf 1004423674323501094) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889558109) (lf 1044912086343614476) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1269787) (lf 16912449571) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 963883575726948404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1062954527366152242) (lf 1908841) (lf 1908841)) (node (lf 17249018081) (lf 936839987327270950) (lf 17249018081) (lf 17249018081))) (node (node (lf 270365) (lf 8855256889685120040976) (lf 270365) (lf 270365)) (node (lf 62128917192783) (lf 138554572243056) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 945864779774967878) (lf 16175194347) (lf 16175194347)) (node (lf 3506487) (lf 134153036005424) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1044949469739221040) (lf 1106053)) (node (lf 30239724216359) (lf 9298122862643030704144) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 14965669896) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 1099000918181838922) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11476770955) (lf 3441009) (lf 1062977068025610344) (lf 11476770955)) (node (lf 1071961176664260750) (lf 10469408796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003542139035) (lf 1004396185324437524) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528440393833) (lf 120952453464072) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422773267) (lf 1008913529384468508) (lf 3422773267) (lf 3422773267)) (node (lf 103916399648939) (lf 1135002771930906670) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 1004413778987139114) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131196) (lf 846767999343181844) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 18143888187405) (lf 9663873040) (lf 18143888187405) (lf 18143888187405)) (node (lf 12101532530700077023240) (lf 1008908577555415098) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1117024664621465828) (lf 129757338861676) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326221) (lf 882798990016774186) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 1098981675117740082) (lf 4630618117)) (node (lf 1035927981531660455) (lf 95661001654296) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1810643) (lf 122609103093768) (lf 1810643) (lf 1810643)) (node (lf 7852679219) (lf 1044956066809110620) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720907) (lf 3219847) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225610018867) (lf 8265069172313467502620) (lf 63225610018867) (lf 63225610018867)) (node (lf 1567305453124927516) (lf 990873288258060308) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16712114409) (lf 120958896275464) (lf 16712114409) (lf 16712114409))) (node (node (lf 29139004497941) (lf 13086818356) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564855) (lf 138550143057966) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 107764957872176) (lf 7852564549) (lf 7852564549)) (node (lf 2105591) (lf 882808890990297108) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939732) (lf 6715371526736136437776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1053962173196812426) (lf 16912449608) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726059) (lf 127558315638888) (lf 15906726059) (lf 15906726059)) (node (lf 3473693) (lf 909830490230964266) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 134153036562548) (lf 11208351879)) (node (lf 58827831894059) (lf 117653516124184) (lf 58827831894059) (lf 58827831894059)) (node (lf 1098999269451923604) (lf 1004384090159480844) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2007157) (lf 101164465094664) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 107212047810576) (lf 11745239183) (lf 11745239183)) (node (lf 169328347856916) (lf 11274715176) (lf 169328347856916) (lf 169328347856916)) (node (lf 778331) (lf 105015978278950) (lf 778331) (lf 778331)) (node (lf 16980598971) (lf 846758103201513484) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642899) (lf 589859) (lf 14429642899) (lf 14429642899)) (node (lf 1459221259681833026) (lf 113254932742196) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7986798631) (lf 134148203995184) (lf 7986798631) (lf 7986798631)) (node (lf 8658067553) (lf 9002947938064399990804) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269911) (lf 9297942718657935556624) (lf 1269911) (lf 1269911)) (node (lf 131405532717255) (lf 123159664394326) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484331) (lf 1004423676336767044) (lf 16980484331) (lf 16980484331)) (node (lf 3326251) (lf 115461069619248) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926082057) (lf 3162467) (lf 1062977067757174888) (lf 40134926082057)) (node (lf 15906201741) (lf 1135039055815114776) (lf 15906201741) (lf 15906201741)) (node (lf 2040033) (lf 945832893937762316) (lf 2040033) (lf 2040033)) (node (lf 8121147507) (lf 882796790993436680) (lf 8121147507) (lf 8121147507))) (node (node (lf 44533509398537) (lf 1597464) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653869361651925158) (lf 123156577386536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821469) (lf 1062954526560845862) (lf 17248821469) (lf 17248821469)) (node (lf 14020102025499227553884) (lf 103366442188812) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959644171) (lf 1080981571400237142) (lf 3959644171) (lf 3959644171)) (node (lf 127007486173319) (lf 1080981565829988404) (lf 127007486173319) (lf 127007486173319)) (node (lf 66528037642313) (lf 14966816952) (lf 66528037642313) (lf 66528037642313)) (node (lf 3187075) (lf 1062940778772693030) (lf 3187075) (lf 3187075))) (node (node (lf 6509830169) (lf 963849490866438160) (lf 6509830169) (lf 6509830169)) (node (lf 53331750363153) (lf 8265123247394833252438) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943823) (lf 1044943978019749958) (lf 16040943823) (lf 16040943823)) (node (lf 3440955) (lf 945863679390810160) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 1062964968028782640) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 9150666003643397701648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12470512451469747699730) (lf 14966784008) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 141303419347177) (lf 1044949469739343952) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476885643) (lf 3539313) (lf 8560181070686570725444) (lf 11476885643)) (node (lf 26941189333009) (lf 10469572636) (lf 26941189333009) (lf 26941189333009)) (node (lf 138003407790235) (lf 105015709696020) (lf 138003407790235) (lf 138003407790235)) (node (lf 1693419988264583272) (lf 1098976173398310920) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013707411) (lf 107213658587176) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109979) (lf 8264979110216524578862) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 1044940128319766570) (lf 1990887) (lf 1990887)) (node (lf 9445872510601273245884) (lf 101165002260500) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10477894764999764770828) (lf 1080943082922508304) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 58829979607051) (lf 136351925076026) (lf 58829979607051) (lf 58829979607051)) (node (lf 1117024664621465768) (lf 107764958855236) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3490065) (lf 990885382684278826) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 9002902918560800620594) (lf 13221601413)) (node (lf 1384489) (lf 1008901980485435416) (lf 1384489) (lf 1384489)) (node (lf 14832787605) (lf 122609640030216) (lf 14832787605) (lf 14832787605)) (node (lf 8255332403) (lf 1098999263142862940) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940485) (lf 3506557) (lf 9731940485) (lf 9731940485)) (node (lf 92487031301390908245950482) (lf 9150666010240467468316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 139103322218715) (lf 1062930883168428052) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018041) (lf 990899676335603720) (lf 17249018041) (lf 17249018041))) (node (node (lf 10182836931262867980292) (lf 117653515960355) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 175930450772000) (lf 8855401021365870575662) (lf 175930450772000) (lf 175930450772000)) (node (lf 1908965) (lf 122608834625584) (lf 1908965) (lf 1908965)) (node (lf 2056439) (lf 990895282047385620) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 8855193839290336739344) (lf 270359) (lf 270359)) (node (lf 44535523139599) (lf 1080987063388209224) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846250155) (lf 134153036005471) (lf 16846250155) (lf 16846250155)) (node (lf 3440927) (lf 101167015542832) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 1044942878038360132) (lf 13356032135)) (node (lf 11745452171) (lf 13825064984) (lf 11745452171) (lf 11745452171)) (node (lf 65426780905495) (lf 105012756086796) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936103172250681444) (lf 1044912086343319560) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 100066832859176) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 882796792805621798) (lf 1827035) (lf 1827035)) (node (lf 16846250171) (lf 8560036924712169029644) (lf 16846250171) (lf 16846250171))) (node (node (lf 963870385950048390) (lf 119859854393416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1459221259480481796) (lf 138546787188788) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257863) (lf 103366039167026) (lf 15638257863) (lf 15638257863)) (node (lf 1056889) (lf 765703199339659302) (lf 1056889) (lf 1056889))) (node (node (lf 1237135) (lf 9664102416) (lf 1237135) (lf 1237135)) (node (lf 8191291231262545068174) (lf 123159932829786) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484325) (lf 1062957277017636932) (lf 16980484325) (lf 16980484325)) (node (lf 3244337) (lf 134152767569968) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869320014209028) (lf 3178857) (lf 1044942878306795588) (lf 79791760605869320014209028)) (node (lf 15906349197) (lf 92369446043676) (lf 15906349197) (lf 15906349197)) (node (lf 51133398278171) (lf 1044940126306500620) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986667575) (lf 101166478606344) (lf 7986667575) (lf 7986667575))) (node (node (lf 114909770817677) (lf 123158389325848) (lf 114909770817677) (lf 114909770817677)) (node (lf 136901614297257) (lf 8855364989270316662824) (lf 136901614297257) (lf 136901614297257)) (node (lf 9445746397716005126304) (lf 1098969576328912934) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 139105067180253) (lf 936849886958714892) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361547) (lf 1117012567442522202) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575395639430) (lf 102266795671606) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820872) (lf 108864470450246) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260675) (lf 882806693175001126) (lf 3260675) (lf 3260675))) (node (node (lf 10805813393) (lf 113259361976336) (lf 10805813393) (lf 10805813393)) (node (lf 12396644407632502259728) (lf 105012755791880) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040714415) (lf 1062972120894373958) (lf 16040714415) (lf 16040714415)) (node (lf 3375425) (lf 1098986069003108400) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597579) (lf 3244363) (lf 1098999263142838320) (lf 1597579)) (node (lf 100616656707719) (lf 963856087935844376) (lf 100616656707719) (lf 100616656707719)) (node (lf 16309215443) (lf 107764957872136) (lf 16309215443) (lf 16309215443)) (node (lf 9445818464107210014928) (lf 990907373118521426) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1155085) (lf 3252619) (lf 8560280149878373056580) (lf 1155085)) (node (lf 62125695688721) (lf 113260167282716) (lf 62125695688721) (lf 62125695688721)) (node (lf 9224371956933029609626) (lf 1004410478975811604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130805) (lf 111063023042568) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013756563) (lf 1080971124227833896) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 1008901980485648430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 1062972119015325738) (lf 1990851) (lf 1990851)) (node (lf 1056863) (lf 990873288056373268) (lf 1056863) (lf 1056863))) (node (node (lf 86322065875085) (lf 702640711539064848) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328519691862294538) (lf 9150566947541339553850) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255283307) (lf 122608835592262) (lf 8255283307) (lf 8255283307)) (node (lf 3408153) (lf 9002812842170206535722) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3277139) (lf 9003074055346641010738) (lf 1105927)) (node (lf 57727649128457) (lf 131948911951896) (lf 57727649128457) (lf 57727649128457)) (node (lf 1810629) (lf 127550328922120) (lf 1810629) (lf 1810629)) (node (lf 16443662547) (lf 1062977070374420584) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 95668786282536) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053766813) (lf 1099000914557960212) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615731) (lf 936857579513495560) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 131954482479156) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 9298167915131978907694) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 115455096930352) (lf 16443547845) (lf 16443547845)) (node (lf 2023663) (lf 7305793440084505690132) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 6715398548333900709904) (lf 188431) (lf 188431)) (node (lf 100949364644900102929465358) (lf 1135043453861691464) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 909834889686761540) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211559) (lf 1044932977064558640) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666164743) (lf 3318163) (lf 936857586492899398) (lf 22541666164743)) (node (lf 15771984011) (lf 16107044888) (lf 15771984011) (lf 15771984011)) (node (lf 14430134471) (lf 105015709630476) (lf 14430134471) (lf 14430134471)) (node (lf 16712114419) (lf 882786895388639240) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187857) (lf 107212852920344) (lf 1187857) (lf 1187857)) (node (lf 1396180759362289686) (lf 11274879016) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 70925010313297) (lf 1004417077253636134) (lf 70925010313297) (lf 70925010313297)) (node (lf 68727732084845) (lf 103363488645132) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1261025489527685140) (lf 14362894422) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 47834057990151) (lf 15033172020) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 1004411580500721714) (lf 16577781959) (lf 16577781959)) (node (lf 17249050873) (lf 101166210220070) (lf 17249050873) (lf 17249050873))) (node (node (lf 8191210140627507527822) (lf 1080943082922737680) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1712209) (lf 131956428636256) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 1098986069003329604) (lf 7584210991) (lf 7584210991)) (node (lf 3424565) (lf 114361826410544) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2885787659) (lf 3195245) (lf 990906279848018000) (lf 2885787659)) (node (lf 61026049810471) (lf 783712101901647900) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626072694811) (lf 1062972117002059788) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130743) (lf 97859890708488) (lf 16712130743) (lf 16712130743))) (node (node (lf 936836693155233932) (lf 783712100156727324) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 136351858475176) (lf 9298167911833444024360) (lf 136351858475176) (lf 136351858475176)) (node (lf 876647) (lf 105015709876266) (lf 876647) (lf 876647)) (node (lf 141304224719037) (lf 882808890453426188) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111123) (lf 1135030264486920288) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 1008906378532159542) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751488355205353373736) (lf 114361558098000) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326211) (lf 1062950678270148646) (lf 3326211) (lf 3326211))) (node (node (lf 319523) (lf 131951059927056) (lf 319523) (lf 319523)) (node (lf 132505178595473) (lf 105014500835336) (lf 132505178595473) (lf 132505178595473)) (node (lf 70926084186217) (lf 1004418179181199434) (lf 70926084186217) (lf 70926084186217)) (node (lf 3506497) (lf 1062958370958917680) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p33906 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd248a851538692454a8adc64b22b544e61a49138a2070cf4881514186924502891c33f224500ee1a2803aa26f135c89b50f5866243d2867c03721b912fe25f90ce851b0cc4146429386620a4a1eec4db07b9126626b849887630d241d843ab86920eaa1d4c34907510f5e26d83d687ab136c1ea43db89b60f6a177c32f05dd0bce19782f285eb0cbc17a4321865a0c8218dc32d06350c661968318885b0d2c2164377868e0dda233c4d908cd0bb619782ec85e30cbc1784379868e0de21bac34706e90dc61a3837086e70d1c1b943ad86920eb21d7c349075d128626b84a0893b135c24e449b89ae126a24fc4d7093d13de26a84f6a3970d1c8e551ef8a82457a884c32f221147b601b8822a3d717b431351e9809e08c28f3c15f23cb21943d0c8a70f41478e0188354a3c3145c33547c7914e1f1a8efc7e7108f21ac42347e5914e1f928eec04f03bd476e2f68620a3b305e40d551d7845a08bc007850d0415475632c835523a7203444e51d1821646ba8e7c5610ab21aea8e6c18321e1472e02b856306f1472606b80d300450d5619e8354a38f146400d8230a38b13343ae84e6a3870cc406790f4a38305ac0cc51bf8a6216523d9c8030f6513ae26684eaa37b15642ca51bb8bd2179c29051b990ca229645388a4a36f02e40d951b58ab216428d9ce5d1ca2065475751b18e5e1cdc38651af867a00c409a916f06a946b60bb80b3035546ae3b085d50e1d0c76196831c8f9f168c03f850b04a221d43fa87cea35315842ae8748a34f095418d42b784060ada8d2c6cf063944a63b09128a347152c023857d00ea468643d878790be1e1a8cfc3470aae0dd28cec559045d153e060828485b3153c31982d90a16085c3c08874863f0cb418f519b865a1b3c18f51998e961954376519783ee02e407f429186620a428c4d18904a54656294857ca32703a44d5829d136d4646146918f8bea17c42904351867a0d42129c20100fe094a8c6c38b0a520d528c5c24305e208d28c4d0e70f15461e8c38e8101d63b728c3c0ed01de393a8c2c0390279460e5ec8be7094a2f7a76bc23f04723b5a739ce731d2608ec76451818e9a1bb28bfcf63047a3fca8bec32d0c7a190419050e58682169c8729178a2f700bc8bb51798402022412951778a5a0d5a3e4c52d0b460cf4100807f005e094c3e48356901b217c40651758a8600f410551738a8219aa8b8c33d032a440c892916f901e1e6e3fa879aa2db145428b86daa193158c864516b8a6215648a351698e7a1ce439b822705ea075c14951678ea20cd238bc0b901661c5c027802286a70cf42968352a2cb3b841388fd8a23301fc88c5163a28e1d7c3a45161868e136c26c8378a28b07ec8a247d981120942081c8ad0fb103f608181c901f9457e01c820aa2bb034407d515b824610b23c2c785100d45660158352a2af0b8c86451558046434c15f82f0a2a702441d5515182f605dc1d5514f89b24354011817503bd45361f983e713ed452e3fb87d1917a1f428a4c8b50f55451e36586c90a4145160678100a28716c42fc514181220eb289fc5b507521b44290513d8d9a12fc389513b82da121214cc5df0532183a1ecc4db01b60f6289cc091075d44de3688423093944d625f913386521c52898c7ff10d321ac434512f83ea0ce2896c6c702e60c2a895c32d0dae44a62f3874886b3135c19686d90e9100ee01d8358a24f199438841b58c96048c16341b3836607140da51138a16444c2e35125859a042c09b51238aa201341b34785915e1e12890c5ed0c49447e3b0870ca23b210c45e879ca2371ba42e35119804e03ac05351178ede201288ac50b222721f4456886ea22316842e1510f8b46170a886c3532217171c883c8091103227c44047c9a20e1f223bcc7791136196a884c68902aa0bc240ec81d220f22b44025105832a02aa881c52f00620d5a880c6170c221d2287fc6490db20b2287ec10d026d1e4e07988b3116a1e4a354c69d0d521d2287dc1630d3243e63d2886b115143de2f58624a1eb17b414850f18d9a12722e4c6a30d6a1d222e2c34921e113ee2e484fb0b8918a6877813c8c47188c3988628a1e716842e350f18b72026c1d650ef822a044c0ef50e98afa1ef687487bc87b317dc1ec428f86620a3a858c4db0bee0f7238bc19f034602cc0ef811321611c5638a872d0e2d42c605e8023033e068c85847c589b60f623c0c7810f8943b63e1881790be205a446c72b0c1e22ec45e888c902322b440e476f8ede2042875c81121d322b443b50e7915a1f2241fc779107d21e62a583648ee71dcc43c48138ee6204a872c39d21c71df43e647bf915e1efa870cedf04e63ba2411c3450a6a0d62145c33105151df63be8822a1bf22b43de50dd868a0d6286dc54d0af94366433879591261e5286bc1f7016a06b286ac14f02a6008a869c151029a008a868c4d701a203340118425093a126c2da83aca19f1b340bd849ca19b030414d80f2a19718942988626a193015c11950c78fd622f445850c5822e0b1a837c6070c0a41ba861c1170c820b1a860c1c7039e06c285fc01b0a3208d285ec1c903a206c285dc2e305f9270615289c0a11f423c30286011fc5423e7f28607211d42d685a90b721732ea41f989eca16f0fb41f18bc4a16b2f7c4ff83ef175542ce02790b180a6077a4e6c29d054a2732857c1f50669) (ReplayFast.packedGroup 6 0x16660bc91a48b2f165c28685988533177c06087a90f5e1f443ca8891053108960a5867703861f9c16f40e581ae089414840e382d60794072819701c603a43da87a102b903963d687a90f421dfc072815ca5b34b640bf82c2a5d714e433552e9808a085a963c5f7258d4b9e0eb82f4a5cb01ac0b152d9836a4b6416252e384de47da970c1bb02b94b7e36186eea5bb0a7c306479f82be0c2c3f6879ea5b72f842558aa8a5b3192424e52d78e6e43fc17848678e7e0a42414c82910cd4b560ba813903594b4e155912ca5a3045c16151a389ce468c37651a78e9e469a967c2910436089417f52cda3920a42965c34b0692126a964c5db03794b1e06d8290a58b19dc16f524f803204f2413d24f104d4b0e24f92c183a21f1245cc16b0d8a22e40cd52bf84620bca3d5c4ab0f554af612b828ea577074424f52b98ee6142a95bc219051a0a2c39f81d705e547de06d91f6a56b029c959c78f101d4ac63bd87cca55f15f4956c773100d4aae106856704954aa62f6828f254f09bc89052a583f2496a951c6d704ba0c7a938c32d24e14a868d184e6a53f0744080529d8f421fec19c529b8baa189294cc17b097206c2903c1f5240d4a5e0c2831ca517096c9455295908a2192949c3372523066c947c7b10ffd488e3b19222a51b1ce4917528b8576008a944c5370b29453e05a914ea50f05d40bb8022a50b05140b1528382f2466a940c175027206ba93fc72f0e6e1c4a93ec5c724f71e3c44352798ec61b3c3895277848a46f293ac24523dd49ce3408748a4e31b4c18e926f8c8a1d22936c5e3050549ae01780aaa4d316dc13152678d9a12dc389526584aa48bc0e8919aa4c71d4419b526189561d3c27442998532153c11e80f2a4bf48bc39c831ea4bb05ac362830ca4b71da427b525983ea1d74275525791361fe292ac56723b5494e10c82f303ae43d2928c873249f211422e521780d603ca0dec0bf037a485a926c1f300d6479627591e502c5492e3b9887ea49309642dd5247816e03f2922c33523fe058a921d0d305e5490606483c0a47f1b64250523d8ba6148291dc0b70162008a91cc35d246f19dc0a5845ca46b030c1e083850c1d48ce369817d05820c82916c5df053a48b2918c0cf245f0954147522da42a225c30648b98dde1ece3d988b8a45707ec0688100a45305cc363830ca34f469c27452278ab208c2912c14702c5488e0fc84c509ed48862ee83bea43f01b4079521d8ac60dda90dc1d101f548660c286d9093d485e186824d051d48560f39210a417482c909c7ff10d213aa908c75b066d483e3cb87fea41b033c147520b8eba0cda904c0cf23f1481e3ae8337240b44c427452038a661652900c8910c1d42be3ae90ae912f200444b51ff8f4a1ffa1c7c35d071d47f64348894a3f7033c12a91f98bda0a3a8fbc5f7051d0a162f18284a3eb155c2ca51f3907e202a8f8c6c30905469e37791a39136218a8c8c7ff10d247128c6c80d0f71462e01c91778a6e082a8b8cfd51f163f1c3e48edca2b31dec3dc5155838621d289fc5eb07b544ee29791d4a253030c07951278956139a892c0d30515446e2f6828ca21b048c32582c8a1cb027c07e471780661c5a868c0cb21a11f3e10087cea19b462c11848c5865e4552461c33d22190b660ff82d891830cc48c848bf870a468a45ec52b223522ee015918c916b1b2c89448b381124392457c331234d22b619e9176914f0cf48ac489f806245c23ecc5a70fb1224e267913a90f30cfc43c486b869244fa42fc031224921463af912684a3080412843a186820e82401c1f1219913a626684e886c30cfc1b04367867e0d9a10bc1ff042d084e0ff8212842b07fc10a439d86820e7215cc20305710d3e19e834e86af0cf41ab44178686105a1b1c33f06c50d9619f836486d30cfc1b444138686104a20dc343083510561a18414890b133c24243bf89a60efa3dbc8030f6d200640188008fe7200c3f947e990061fa23d3c8030f4d070e43581c28f6321ac3d8482b90d620aa3fac86b10a11e5e43587968f4b21ac3d2400d8fea00323c7c7f50f1d1e263fa87888ef7217c3bd485b90be216a41ac85f10691e3642f878c9083217c420489191262242414c89310511f7e45387de908b229c422481b914e206a44dc8b51165213645a884c8fdb22d43f647dd916a1f72438c8bd10e11dfe45e877e909722f44254843917a210a412c8bd10491fae45e87ea8fc322f43f0488b9116226a42cc88b10b1215e44f88569063227c418481f913e207a3ebc89f0fad179645785e4905f22bc41747d5915e1f52437c8ad10dd1db6456876c907322b441c472b918a1caa444c8bf0e5521d6461872a90e72304395487191761caa2f2c8890bc9142e438850a90df21bc28547bb90ea142a3dcc8730a15070e3dc81c28f6f1eec0e147b58f6e070a3bfc7b5038500363bf800c8ef71dec00647778eee00323bac77500191dc63b8800c8edb1db400647ab83d213342748863116a1eac0b5819911661b143768861117a1fac166830a8907133c241445989a2116222dc4d108b51176268845c8787134c1e143c189a60f021cdc34107350e7e1a0839e87330d041cc441986861062273c4cd09cd138e26684e289cb133427251cd89ae47328e2c1f5238943c626b90f0a34b0cb48d251578ac6455a897c75d225d45e62d39178a2a3)) (q (ReplayFast.packedGroup 6 0x365a62acc5504e2352262ac33d034e07fc62f8c550492168c5fb8c7b18ed352619e81a703fe35b468182490b4630646d68c7b917615348c64c579ab6315c63d8d8b067a069c196832f058a4ce428d82370492361c6218e3b1a92391468d4c57867a069c134827518aa317c99c823704922fdc63b8c571c8b011445d854d04fa201486f821499033204297852b1ab7319413a8dd699030cb41978d5b0a5a339464082751c894da6009801d017945e61ab91070b8537be31582c49ba30cbc180c6b9060136fe1c482ca9ab70aa46ad4d91865a0cbc9684d87865a0cc49b848bd8b4622f26c0c475073d35f61c6854b008e15ec03983eb06c935de05584a921e533562a58cd49ae301cc8d0857a99ab0e04303857a987b30f4015802718c930f660f802f17ed0ad62a5857a856722143c6936e834f069c1978331056a0aca612c07f0102341c9b48dbe859700ac16542b5848a4672159d361034e33546c382b31bde08dc1218d71182a35dc9b9833d184a152c6a98203187a0ad42cd886f0c5e18e46c884331b010ad666a8d77182a011c1018d7100560cf46e88d91056a01e43b681111b0210f40858c96856b35dc3b783650766439c101832d0662098c9b583ad19fe21bc6be808922f20ad43b64dd199aa35dc60a80470ede080c6b8802b067a18bc9bb8c9710de4dac1018c1519aa35dc0238d7100560cf403c876d022210d46c04c3d80561e0c43b8dd104ea30f29bbc62f04060cf40858355100a1dbc437876d00f24dae196833104c635dc67f83650b4e0ecc1d68d7c93d70cb419789df13d60aac4f34e05804e4dda6f7c32f0662475a6e8cd771a4a317c0239376984b0df41c58c24987b362c6bb854b26d50ace1598e3b04e636b2165d38700e50ace6c38dd12706345c66a8def187a0dfc023802b065e0cc49c59385046e08b411782cb002e14542a28d63056638141d683b306ca1dbc9b6538b9b0e374466a8def187a0dfc9c4c02b270f1e244078354a70b33546f78c3d008e00ac1bf8073270a31dc1388daca70b30f40748d44a70733546f78c3d06fe011c01593691c0a09a471d85a106aa203c40487891102099c2e18c771a8a0a8c9bb4d879b0e0cbc198824323ad361e6c3832f066214a48eb82431ae14e063f287b4a6ff14542ec537d828e4be49bdd0f902bd4de60238074a6ef03a403953758a3619aa165c32d065e0cc4116822f00320b2a9b9c32d065e0cc416282c30a2e377600c82349ab70cb41978ddd19ca356a9b8c08f04c54dbe03f80a6a6db20141aa536b9aee34941be93648567168c19e8203065a0cbc0448355100a21bc3b682b505662dda9b4c32d06624d9e2dc809b04c54d96301857aa6c7211c43a53618a8633ba95cd2b90af94d7e2d1886ea6bb003c86e535b8b4e0e729acc24322bd4d0e4e2829d13fd4cf628a83ac99df00f486e42cb8a2e0b2a674c4d30192070a66ac32f0662333e2b180570469332e2d6913899830f142e243618a960d82643c4872271314604485a7073d2ffe0088262910f16b42ec41a7834e2ffc015802919aa111c64341a7999e069c443827118a20ca46604cc585362c32628d359199631446628cef267a1d1c0ed8735039609245ff80f919d21884074860313bd33066288cc526b233bc643933d0e8e076c39a81cb199609245ff80f919d218840748603134e04bc4cb4887a6b233bc99e832d0656062413282711982331462885a326aa1e3c4438ccb049233a42928cf58c06170a672c6410589069e6728ccf268633d429581a7065a0cac36e935b04e233046628c510b4601fc2e3887d110a439c3c682510536029a0d3c1a719cb4d6467741a7a6864d6c660818919ea168c6678271034e3144672807f117a49ec055535b84ca333a9aac07f01554d0e9ac8cef26aa113466a852d115a20244408ccf04e209946288cc100fe168c9a1535984e6333a9aad355199d4d5e2d18252a6ab09cc677878f101e11344568cd4a6a71ae417e53518d660bf29a7c68d05f94d361c2854b2697011c1b3534986fa152c8ca53478c72044420b534596060a745aa5343865a171c05593418dba0624195533fa3be117299ec32f05f2332a99dc54104154ce6196832f058a0b0c288801304154b762ef92dca27f0ffc89f53378d8a21c299ac14b0cee0aac16f916726671f843fb53318a2e0dd4214c42908cd4cbe3b2858d0c4149be324926ea65b19d415582dca6571b1437752bd8046472495e53298ed207ec20084f6a64f1984334918ea64b0a3c1488259043a1482991c5df07e20a7c30753218e5e1cfc310531f8ce6051c22e4785808a00ac03a878506a14c760c286d90939468e3a791a2a637032c0668022a41f483c19c531982d61b141855317864a466a98ac68705e94c4e3ae931183e60fbc27542e18cee052c170530f828e19cc22d530d8fda22227fecffd06fe3fca985c4a517b54c2608e8022a60f13ac98187e910d94c162198466a607051433a82e0a6031b142ee8870a5ff055423352fd8d86469a97dc1ef02c54be63398694a5df0514977411d824204740ef52f7883a11c297aca6309562872979c3dd08054bc60a2814717014bbe3aa91e583de4792976c1ed22cd4b16196817903bd4abe0bc831ea5071cb436986d7219614828d2c06b25091f9e0a592c48f5f1fb43fc47ada55e0d523d4c3272505) (ReplayFast.packedGroup 6 0x2024408878f11021dd41cf48538b4201846c0881110fa1684292884b99ea324a3f9c6410eef045c1644775810235da32cd355256622b2030c06109aa136423886b31b11115623a84548c6f135c26d915288ab135c5d340c7809a15441b2406188aa3754030843f1c6210c471284851c32135c26d91531c1211d406344858e8a1ccc26a84db080a4f6420140c789ae136c5e184d517ae0f845d3406188aa37540308e09087e38c463c81cd03aa111c65a81ad032a136426d8a9f15424fb454b835d1be5018663c8c41004e11546ea8e43018e07340ea84d7068202042428e310862111c7128cb5035a18b423a810d032a242c54c841900c220fc3bb448588aa4fd2241c775103e4e4222ac4550056310222ace430a5e031c1ab880b11162fbc241862d08aa043431b86570cb204bc6d787f30ea212123f9ce431c621ba41398e3e890b0d5c4028839082e203c19e84a31b5e1b0c36e80c7028e1e3c26a84cb09ae13240d48c790fe612140b880aa8fe7135426d8bc517520d746f993ed27fa0204704448583de139c43288610f42212c3bf8163090a021407080a48c6f031c72184830c5a14bc1ab8805107211540868417024e103c1a684d50ce6113c25186370caa04bc3f981ef0eaa139c427d1b90d311fce5f184c7154918de26a862d0a5e0d5c405888b101e1e6c26b90fd0cb6062422944559c86120c3168bef0a5e0d5c405888b196a18dc32d8455280518de31b8cb51c86120c5f78655088638c423a91611c1118de72184830c5a2fbc29783571016222c32b940108ab11d437484551c11120e5f78e430a5e0d5c405888b100a040c40780c709b2132c26b8e250696456c6b28049086a32d2024c62f0f3614bc19e82cd10be042c32d865903c605b431b82b9056e12a42418145109e214c3f287f30f6e4c0c024925c97df390c29783571016222c407879b100a040c19e80c709b2135c9ff8e250696456c6b282030c5e10bc7188435196a0b3442f810b0cb2078c0c682b717da12ac32d4bed89aa136426584d709b62fbc5f6814b261e0314a02c8450f694ffe721852f06ae201441c862d0832043465a93ff2807110c71854019c62110c65a53ff9c8631042978357100a20e43168419021a04140638413028e202c42c93ff196a031c26a84d909ae136ca0084af176a06241bf813d1be6003c1b9540183de057c3d087fb25d94ffe445852f09aa13649e08656a7fb136426d91cb06e633b401f81ff00191de63bc880aa7f714ec86753f789b2135c26d83ab075200749f3c51b08594e1e9c3880ea7c3045c9edc3210655452626b84db1a33026c2dc83b089cb19041644455a77a38fa229c6dd09910eee22a845307760ee48aa40c7818e1b749f084d509ae13240c48443087e10bc2208cb51baa38947218031220604349ed40c7a7ee4f8439d873314c6031c0cdc4410e1d031e26a8a5d27c2298c2638a1d03d2135c52d816d27ee031c71f84a30e12390c221843f09ca32d46ea886110c600c49f388ad0fd6452416688050336359489690e714924d5c1878d18818f1d1439984d507be187c0638a5d07ce297a063c4db14ad031606280c70ed94fe64528698a7ef298c9f0870b1b5d4f9e72193e127ce4fd621f8dd4a7cf136426b80310a5e440c407880b0f36222c09a865b020a0434315842d1c494f869f393e0a7e7495c37553f184e61c329f7c4d909ae4f129f6c4d909ae136c1b883730a2a005c1d853e7a7ce38c426a84d7143a29742538a5aa7d71cec0ec87330e8209cc8c2870d022e1504332935927d30bd417e53e7865236ba9f2c4d509b211c29f0ce3109aa4f8452e93e3894a298a9f0c4d714b54f7e0d882750e25458626b84db22a60ea41d593bd18f2166c28a80171c7e45846f9833f0a5a442c8bd526d819249b29eec4d909ae2f342528bd489d347f427453dba2de04ca9ecc62103ba073429d90cf01f14f5e1948712a7ab480419c51fda3fa183a9e9d2b327354c36363930d25a5480690087fca7a3037c20553cfa4ae1bb29e6c37306e2003c28690dca79714f48af4c5d89b2135c082810d021631c462e864b08594f261398c62a78f045c8c253c58696456a6adc57b1ab601ca9e1c4d509b24f063468470a77f31ac8e58c52a77b135c26d93bb8b5a0ea29dcc673028e1d5c19c87fb0f4221144528163276f11741c28698a76b1b640c2831ea76716848bcc52d22f14ec6166912c8c6f18dc36282b8a43b015c90e53afa55a15ea9b2c23f26c9486e0e2921aa75b013410a4d81810236029d5c7ed06154ea62838418a74f0c141955397a22a4e5a9d2c6cd09314e8e2d683aca74316e41d7539f89da100a051c05b01454e76074939b8102029a03ec07d0ed94e6607480a6a72f18042e153958dd212b29c9c54b070a011c1b25391810216841ce538f85c608ca974c54d25d11efe1c686010af51dc63df8770a71b0b8c163538b810245662d09158a70f1e6c09a53858d124bfa9c1c50f0a1a0f141ba87d7802e0eb23e0c215054e1f5c3e05377a3e60d5a9b9c757066a4dc663d8694a6d721c4949c8a10d3139160f392929b0f044431c84189ab70a7c10a4d498b46171a640c7570d2a0ce463dc8011155315e3ab8338809307fc041804900191e063c0880e98ab0cb419782c3058a146c198801d04c618ac99c8c5719023154632cc6504e2))) (q (q (ReplayFast.packedGroup 6 0x357a565c54d0a96359456586e10a8a32e46afccdb19eb090c8ba4acb9aca152c2a68acb18f22b4635993e49597152c2a68acb0716300a565ccf50062152c2a68d650a92151c27c85010a8a136426d91d50d2215a4565837119b52b2e01883551016222c32d91d509b2132c26d91cb04862b4443987e51b12357c16e82e3159536260188355100a040c08582b7260646ba568c24309ae1b0c5684d779b3e472c6694d6b9abe472c6644d658a9a152c65a4d0f89b2136c67191cb1bd133d62b3870a997f150c8674cb989b2136c1b84c0389b2136c61491cb180532d626c84db1af6472c6664cb189b2136c9df4783a1be1e0a656c20104fa1f6240cc789103132ae17182c48e17094c38582711935094e2218252994f1c3c2644ca38e8a1ccc26a84db0c42100a385c2530016110c6274577840214949af425380161cec39982530aee1c2c389827106524fac63048bf8a5200ac45f4c95858e0c82385c253001601843a287330c421c2c63a884b84e236aa385c84b0e16180c63f82711b65316e0af8befa3fe0cd2425cc5b04e234b2385c4d509ae460a2bbccb104a632e40058c4f00c21d1439d873309aa135c138871319261884301918284a7002c139827518c5002e00593bd0016452403082530a4a15dc3738c8f0402168c385842f088210fc6568cbf193e0d0c5f7470b8aee002c8a48c8f04a6018465885a30dce14943858cbf086611146568c9f068645ec404888110951c2e2d182010d1e1ba464f8431195a0d0c385457784a6002c221857698834ab48ca4577888e01842929149278615dc68a8d0b067a10d4689917b1016201c4458773188218b44b34c41a292018469191ef046e4d249f68d0c955b34348e58cc292cf1ba432b45a5860a1f222bbc201088e01842929149086a259c6208aad1b960d0c2d2887d0aee34ca556c061088e10d44b38c410a4a2ab431584491c5a18e43e48d6b060a1dda620c0610a9a152c2248c78955b0cf42d182011559259e2d182010a4a259c19e868f153238845f7c62d155b46348bd49678b4608042928dcb0dc2373c1a186e90e1718b4889468f867a22f4883917a84a7018465c82530a521a3a129c061001632e49fb8e292292347c385877d09ae136c1d4859b088e376c017936d0402094a429c27d0f811df626c84db0a9a152c1cf42538686439c43782530c7218b41828d690fe63922385d3ed1bee0df4347c4471bb516962d190e710de4d5c31c862d060a35743f98de08aef376c68585a319e9012e08b813c8017002c221804a88f71c2c2644479a56602aa22cc38b114d10e62a68045047a08521cfcdf7239633ca1c9c38b070e30ca1b2c1f50eba464419c404b8016329c02583650726327c01780610a520df41aa88070ee6202c445880f0f1e020437384d509ae136c220842f197e32b431693c30aee195c2fd86dd0812132406f818901490e4e242836580c232ac1da838109b62e8a025c04b26c2327a0c9c4d909b64d741b9404b80c2328c025802f0a52136c26c91cb19161b9c1ab88070ee6064c5fe8045059631040758caa832708ec649404b87162ff2005c0610872002c6588ca7032632fc6588c9f0a4e00bc1ab88051022020404f81cd03aa06b4025839f0b42214a025c6e70a4e00bc1ab880b1116203c3c788050ede02041a084d90996135c23a8479195a0d2c8ad8c95040618bc23d868f0d2221bc2d2839310ea211c3be845908b60df402583648efb135426c84db17d6129c55646e789b2136c2a6854b1916472c651447b8c5e195c25480aa88232aa42538be08327136426b84db086232b423a819319462f345e1835d174d064e26c84db2799002e2238bef0872018439d8733086a002c19e8529005e10440c98dff1c1e18b41ab8805077221bc1008d0f04d21c3470686e912cd0ee626c84db0a9a152c66e91cb1bc5064e01780610a520cf421a84d90996136c0408d651c5a1df41c588bb0dce201440788070ede437c40887890f1e1dcc1cf839d032611e46bb83b91bd2472c671854d008a4ba410a87850afa15ec33a85df028a1a4423d43b98a96011c1dc8cb506cd35de11f8d409acb00bc6c0881d06ad1df621a8c36882310d42088dff0b4238a421a877c996b15f403a868f0d224d8c987477d84e6369a373c02f0a520d5c407878f01c2029a0c9c02f0326039c052441188721b9c7078bef00160184283877c86bf10441af876c8efb00bc29483571016222c26a84d92782195c3748e0d04e63682373c43917de002c03084750b4e168426b86e707162e9a373cc0904d2311a005c4d509b2370c9e0800a8dc3136426d854d0a96052666c91cb1b79002e6f084351b960184040852708ea18b41a084cb1aca104c20c800b029232d46c088210efa222c3dc86570a8e15242a586e10dce49426b2c83d103e0e7c65ac5a11bb609cc6cd447b88f611e48aa4c7989b2136c67c91cb1bf52fbe21c80611c722fbc2238dcf0a4e0d5c4038773101e1e3c9f2868d1c06373c0408a9909aa136c63c8e15080a037c0534c7989aa136c1c3857717460f9c5d44c4189aa136c165857b01be17ec2044bef805e111c6e74a9989b2136c2a6854b19ce472c6f6490b807e136426d8372887311246588ca70872214e65c827319351dd623a8d868873020403085250b42214c6568439193e00bc1ab8805101e) (ReplayFast.packedGroup 6 0x463c992422589a208926f1c73925050a6606b92ce852f0a5c14c48c58a3e2312461c52d118523ce0f888f292cf14ac4b34dd580620d5a3dfc5250f7d370e29293649b5f129497e4dab83d646926c0c75b245935f61f7924c97db154c5f6439f8a520e7a6bbc02f06ad35ae29690f294f3054453c457f8d1215fa6b2c23d25d110a634084289abf079c9314d0f83f24a62679c1e924c133b619e917a8fb308043ec4253824e094a673c0d1227d12fe26b84be810b021467644598a521162671cae907d22bba66fc07f0b46094266ec487075d028e1a0808101461db266dc5530aaa1d22663c4bd198d336633a82de99a714dc1254cc984aa4ed2663c41d198705ec24e4cb98e7e1ce432691ba996b1464289858e996301541b94c79839e071c0d64c538032053c9984c038b620ec25f6c5a90a62148257bc55b06e92b2e02881de955b2ab44fe83e517892ab61f783e113ed2a6654c83ef07da27fa54cc9fd07e22f7a53cc21f05e523ce14d83332296153a45dc1f7019a077a439ca7910e623cc1c288ba90e729e44398eb507023ae253cca9911e629e445d4a9990e63aca53cc8f3071a424245dc8bb213923ce1c488f2930b153410a48f387160dfc85348bb871a0e0c84b487390e63b1c1be8ebe90e70e1c1bd8ec08efb49bc164477589b603440ef46e783da057a370c14b0cee0aac22d91df0fcd18e61a38563228d15fe21992fe8ad323cc290450583ce07c40f689848a07215c41e44858bba030c3ff87fd0f2e20ac448923501e511fe2f7852088fb1cc439c870c88ef07ec20080fe88ab07a40cc43b58eaa4be215bc62f056d0e7e1be91e286cf136426b84a71799052626c8aa082571904335400b888a159c095800b010a35d4611874503ba1ccc0e68191048600d46348d9b04e6099469980f90c420a3c8c9412b801604ac611823f1a6504ae11b9174801704ac359800b046e0c0a095c149001704ac024837d0a5202142b3800b18c21c2c121803117f20d54402880f100e1dbc3c4877306cd002e024837d00be14a42b3800b005a0d544038773278615f21b3c05f0afa15ec3a981270c9e13540e681d5008e4de46be836702b64be4454844110d206b42758a79025e2b4a095c12b010a00d40c882751b1d06462a081908327150401a81918486082a095cad102560526693823f182d04ae024837d0a52017c2b3870b00620d5440387730af6180c69340858ace1c2c0428cf304e6334a042c12b19c601240a48cd906fa159c042852906aa20140c88ce7088233e4316819319ba0cfc02f82ff8b42253c437419380920cfc02f9149277a330c2bb8cf2832301240a48cd906fa159c042852906aa203c3c7812b19c6135c26d845519ba0eac8a98079220a314a0c6c475275236020a4c567090a04ac671844519f218b4293843f19ce012419f805f09ae136c66f814919ba4524661820107524ef42cd939719e5052626b84db076a11d45e1412b8092159c2188cd90a5202141be843119b2136426b834b22b6332426a843319f20b3431793c123a90216018870a80f7144410540498092149c63c852908fd01260248543196a064c6af404988ee0124139839e8093136c26c80492396052419e8c031176201c3b9838b00be4d94663404982920cf460188bb1016222c40788050716159c385812b0052140c63c80491bda10bc687807b010a336c19e8c031176201c3b9838b00be32d412182e30a0a0bfa03dc33d1176201441c810307160b348d7815908f9012663c879b0206052419e812b024e136426584d70946113c1a5840f22b601ec0428203059a217c8ea91af0cb60adc0c68191009212ac5f6450399b6052419e8c031176201402f85410866343c22085031bda32d4121820b002215a417f82e3010915a641c84d709b6080c31c877510de378c2cd83b08a0b1a348ca823f1a6d140e3598cb4873f136426d839e88ff11140a4c4d909b6052223ec639056e105c1708677267d04ae086810b0256343c325808488ef136426d8d768773135426d84048257136426b8105021a10b4687407b89b2135c316862f1a1e456c042407795f60f8457b405f8a9a152c60185670e16152c2a6847718f232e4370838b00562b2c2a484f90a02135426584d7059a0d54402880f101620e43cd8789111602149f78d0f00be043420b8133083206240b680770ad2195c36e84a909922a6202fc54d0a9611dc63c8acb059a02149f78d0f19721b841c5802b09f20d5440288390a0204ac20c815b0a96153465c86e108ee31e4565812b00f6056426585490a020e2c01584f906aa201441c82cd010a4fbc687841708ba21243db8845100e1dcc2a385030a0a05c423e847f0eda0ee443993bd00be1a443be85ff0afd021626c84db1ad501ee1c5802b09f20d54402854b0a9a140c28280410eda020c042807b077232c48a482711a0911de2a5854d19721b841c5802b0a9213e428085030a0a136426584db08921b9c220843306aa2a646878805021a20e420b841908ea11dc1dc91491aca056c0ac845d10921edc020876d01062ab26b2c54d0a9610cc6878441153214046b284490dce043465c86e1071600ac27c8355100a20e420c8477082e203c3c4879b0d66152426a84cb0266129c03b856914d501de03b807503ca010c020940508b932e62a5854d196a151465c854b0a9a)) (q (ReplayFast.packedGroup 6 0x1cc466d94330a1e17e25f8c75117e1524e8d0890e973f05b40b58b9ea9230f844a9548f8cd211f2a46cea120d2414c82f804706fe522e29682ca832f079ca27928f032d4a460f39291289d4c263a387450e7e0164233834b261150f628c943ca9131ce4398939f0e2151e63a387390e8a1cc4a3c54878b620eb25a4cb6b16de209c5a4548581a2100aa41c64122e5520639c873128ff46ac046c4410e25022e046808b03bd338e67189b2a8fb01441ba53e58ce60d749f2845c88b7103c22d547b85561f9aa3cd1a9046951de2a9855d049551d616482f4a53f071494f5473a60a11c2a38c2fd049551be0fb921b035951b6220842f197151ae2609328a883071ca205469a18e4caaa33c38b059551962348b1ca8c704bc0f1874b0caa4c323d9c6c3095205b43d95461894a2d72273c6550eaa139aa2fc8470ffd4dee9bd8698a8bb12d4211931ca8b7134c99b5459883e119a983c3e1178d1e0e0f7940b10ca22943aa8145260e1e0c977542f897a50baa2bc4a3089d515639f8a792212055457b869b08cd514e40092eca8a320ac3ff52638ab6498a414c3e106ba13ac4149240a5071ce439886132505513e0f38334a89b07cc1f484eaa8971cfc0aa938524c60bd29dbc5170a3617e238dc7570e3546660979198a48b051c33981ed0eae459c92287fb108a22949db519983c6466419a5379838e13da8ccc7fb0ffe1e843d893788f6706643d99198a61b051433a930ca89304bc16a5447828a50aaa22c2f105de0544118536da6da1ed2a21c1d7020151060eb80fea6e34bb432a937090c71d2c431543f846a092a431c1e910c550f628e85f8a87719843865439806604f29bcd37902bd218e255865509cf218c2735437a66e1b1445886eca86b0dd49c254338aa6163a23fc5f308fd120624083bea80f07aca03543187ca209aa17c42319854fe69938eca8e371c6c9fc542b83da50aa33bc8a50cee193c97c542d8ade02a2a15c12f18b54a4e1a5834708cd1e0e3c180a88d370d2c32585208cef19dc0a587390e7e21143f2869a8e3719cc42192928d37116c3f3840f0552193234bc69b0e361a5aa14c6730d31509e58a862290c7219443188a511361a54a12c7212331508e25081cf08cd508606488278296209aa0fc655159d2c262348b08a83b1b1418452a1a5424caaa0dc8a511361bae32a86ea904f0d7433b8826a82b50542385419a0ce417c1be9052a82f10c42335415883a4e12a09c6691d95501e03594069bff27dc4f18a0313d2134c6ff5411825e4c369bd8694962b17ac2024b1196462cbc58a8b11164e134c3a586752619503e59483e9164550362028622a8171d542754dff8cea1d2c32a93371bfd502600e801901b94d360aa82f4a14f10bc2504ce389ba338a3c1c78323cd2066023934d103201ca375c6eb0e421a5284ec56f214d1826304909d0d35209e41383c0a15f42bc5ef5407828e4fe488ed11d02c550162559192a7f3051c9fc5403839e0bd2a00c14519b14ffe3ae9205a40a42ba9fed1ff0dcd4fe61ae867308b94fde0f79306a7eb1d6427553eb896e127a9f2c1bf07814f661f091a0a7a71d4492251e58eba47925f7c1ed025e2fbc0b053c3823e077a9e0c55106d14efe0b190f90d294ebe0aa82f2a1533b24850837f21514eb60f984eb21b203c29d4c55127594e5e10c82fc8623047c188539183ce459a998c0f9266203f2426c84d0ff10596097815c82c305940db8160a6f306ec0cc536d8fca336279ec655025e3cf23d5c74f0f554d961ba80d705154d8e57280570bee2bda9afc471085e119a9aec757248941be83790690c06419a7becf7d1d4a08ec7354f7d847e08e47be524583da49129abd10d05e92b365668a27025e29d29a4c18506412b9602b823080ef01dc572533f808a0b2a909c0d324251ef62a684390f7a15ea930c75703da4982999c1ed24a1456e8d08b729d971ce4398915a9d8b195497c4ebd9d8a3b2c1be8ebc9ea30154232837686230c441644f4d83de19d40a2875509d621943d087e5114a3d323c1c0290f053d3666c815f059a1a527a5cf4b0c0e18147a84f4b9e9a180c7a5533183f6100a992c74b0caa1a5297fc675028a455297ec1ed07c24642974c75503de13aa967c781073d4ab688388ac902f1f0c40b9122a53309f43e7528389da1c32931c3cb00ae0dd2930d30326660cd26dfc0ef1b7d213e3aa884ea4a30cd4926d3f90ff548d60f69190a45b07d44275213811e0a2a8f3d1e709d5477e1ae845ca3ab057c8e5c1bb032d46e60fa91a587be46428d0c1f5232102b6056919583ae03e284cc385071642628c9d1c5226242ba8c8c75d22f7484c8575161a34201ca8adc4c10e19452e237840aa27f3a9c0748efca22717dc2045105823a10b2739c23f1ce5213e42784eaa1e70f1c2e240ad8a1e14343a38e4301f21dd406785f8815319d434c4001815a000405450d1805e4f4c67650a78ea619d43048699213b229444750978986102a848c0cf05153b1e35c85969d8319545f24eb58caa413a759c2890bf1390e0e281d101f138fe015838b0f07011421c878300e538c60fb81aa9c5b0f1c8a04e258c5e042c15c4e19a75e0d52707c02f276538362d088c29c1307dc07c42b782160ada6ffc8a10d29356e0228805101e201c86f87890ee6356a6f9c1d121a112161f884849bd3) (q (ReplayFast.packedGroup 6 0x501c49453c1809a4f029ebc5530b12179c2f5945493cf285c50549bf937e279a916c7572459279626192a491bb1d5c4518c7b13c91c6e46b88d511ba234c38d88c6a75b071427b4b3785362492589c29b162526fe14e89be937b2cdc4de51d586da0162662c2a519892cde14e89de9643078c09791d4942f1d5403583ef1afa06fc9d64a1185362caa4e7c9cf053a2862505c2a5164126764e5899d137a1d6c4f9c12f285606ec0cb49cd939a27ca4e3ca111416271a4e4ca171391284614d8a10942f0a9450b4a11854a2cda4e4c9c91421282e14e8a0a96830a6c51b4b3d85362cf251dc29b1475285e14d8b3a939b0a744e14997932e273414d8b40932f273450b4989932e0a9414e8988a787513c4d349e58d3202a433989e4932f265c14d8a3893930a744e4537d8cea49429a2c73f26120bc4a2891ba96430a6c59052db8e721cc4a1d4b6d8362110c0d5495d92c252444ae4b678e721cfca114ab18eae2d9c5f78eb515612d9e5b3924516d94a861be82b4a51f16242e986228f8301343e051b389564a825a4c5390bb12c763a3874502364f0a55bc7390e6213149eb4a3f84b60272517d04d0c06412a50fc75b0669228e3ab83348c134b6c5f440ad943e16a42de80df046e176c39f947301fa390c53683df0c265264a2581fb07fa13b405685f90bb2156c2ae9477040a09cca448b4905fa43740d8864f08920aa42bf88a3147e18243a9928f268a28bc0f1812f26fa2c72451c8a317c9182651f856f0ea6182251fcab7147e46cc14e8f391e1e38fc797544b943e51cc07e8613293229b472185a90e721cfc238820704e609a4a25831f276e17e4a4e855d08ce44345a4547384ea287a16dc14505b5514601082c8a107420c3019080a87b0a745964a3f96c628fc0978ab6a7d3109425053e181a20f5a928c75724a14cce066805884d71ce4135831d17e14a469e383230eed46563ab9332a19b014ca3c4f4b97ce12ac5534bf18b66098a5dec53328652e7e0fb80b901f12ad62ad837094db071c8ca4a53819a054402c4a3f947e29b2525c017001e087c8698058943f292c3a38731156a07ec50f80fd217e4a7c08084f701721dd4066949515ee2e7c21f88730946110c947934514a63d2c0978a2e94a72ef45f88a52973f2ad40fd8a1f0e622dbe26084f696934fa41254a1f943e292c55a83fd292a50f49db84ed07be07ec3a387390e8a1cc439f8b6f016203d41388267086a521c08e8713247645cc5cf842d093e4ed40e7949d221a0164949821f16922e868278f29059a409a5cfc46915692dbe55a8205143e292c1fe9495287a07ec39f80f903ae033498d812325261d1c39f9477219a092a51fc29d147528be14e8a30943f2ad4102820721ba292c1fe93b709da07ec50f87470e721d14398871322e6113c51780b901ea18a2517c7391c8603e413c90bd019616cc9e3949a943f11a41fe943d276e13b40fd873904e2099472180f9093a075c98d92d5147e193c2249173024a0c9415488a316c62adc5cf82d10fb61f7c3f587fb289e1c643ad830b1741228e3ab88a303da0cd43fd87df114a0b4497c8697268a15bc5b748a3945e1d5c16887df0fba1fec451944f25f2287a51fc739089e11f49f04a2f947e0a745174ab5a8a202c405b847114961cfc103943328e617cc2f78ab5217e510c1a3836d08fe4a44125930928f14a46103929105f92ad606880f707962ad4125944302a60554a3c54438e7e510aa39d451040e09c48678a4b2866099c05880b708e2037c11b87390e7e4edca1e840321aa4a7c18f949d28e6119c88692931b7e5232a4ec73f15ee015c00c824b05924a4aa2cca5f053a28caa28c0fd08e2292c1038403289703f439f80d1079603e40e3944388ce51641a5847e96fb051c0a28b7ca61329e4462529194d64a4a5f8c751233129ae29082bf2475292e5258a6b0c2a42fc5f8858923da037c11b824904e252349489329088236fe74c904d2082410c82780470a5636fa948d04508e142fe0e39442a08b1cfc2339459069646ea5f8ca4b14d617ac05b80b915ee00642f585e7228247b42fd824904e204f474c90451e5241345f890409e5741a4750905320ca3cac5f8c029276529ae05880b70172188c20080f701ea29ac23885e70bd217ac1038ab528aa092c85f90d529392ad617e824302aa4c22535c4710c460f7c04f85e90bd61d1c3a285db0e7e0d6c57b8f5108be015c00c81df0496081c1389293027a059c86794810256113c25191a114d607b455a92910eae2fc255acab5155e2a148b39451248129ae5358a210eae4a429d8c14728554a4e17e8a6984860bd2525c0fd0802390c39f8471293e03e40f081c703ee4a4c23886150bce17a42f58739293a0d6c57b845f00ae003c00b80190496081ca4382fd0a424374250944b057a0aa43208a4b027a113a525c3df0bd6176c251919114961d5c5f04a4ba3220cd43fd87ff0fee1f7c41587eb14d2292c5579241150929a65b492411615292e8cc82d1059e292c9d88a68a93b11c439f94592939527e23885e90bd61cfc0eb947d28b2119c1a5949d840e46ea947ca9d053a29fa5d9cbab053a2c6a58ecbb3053a2c720ced44f251e0672a4dc279063a098a5a4c5db07fa525c5aa8b0d16d603245a454998a6250ca55bca89053a2adaa4bc29d160952563a387390e8a) (ReplayFast.packedGroup 6 0x27444514391956205820a0c1610e3617ac1c88141053628dc9ec8a3087231c6c0b085eb07220a6c5428a8327b229fa1c8c71b02c20e44103866f161617ac14d8b0725fa2c0a1c8c1610e3617ac0569413166e46820b0c0f10e36175405681610722231c96d439182c202b4078871b0baa275c596839111924b6a1c8c1ed0baa04bc39c87310eae228c8cc87fb09461f7c386864f05a90586056871b0bd605844ca899127b226320b0c0ad0e3617ac0b089a513464bf44cf4161815a1c6c2f5839102c2081c337c71b01e2175439c87310eae50ac8cc813f094611c43868661208a0d1c8dd439193ba275497e89d882c3504c50392fd13e904c663d932481e304c414d80f11465050614d8a34826302b4078899b0a0a26643a583911316459c32a87fb114a4be4234899281e319dc056871b13422a242f585db03d60a6c3ab8a8b11fe24045418a7d14fe030c32a92ed00d60f943fd87ff0ff24dc49ae87a1114a1e5c415889b0cde19c40a0814302c21a5c07883bf0dd604c42b6938a939f3bdc0748ea08cef273c4e9867707220a6c3a589db0e964ec49228b0293b751940358bef1611274e4e7867705361d5c587944f13a31fec3ff87a10f622fbc0748b20919f11a45924677939e0e4438d80ad13c2081c3a589d1065619dc46793b108d2235a33bc1e322ce1fec3a585e90bce19dc290812f27621ecc234945d141127464e880150042147c467813d0cd63cf24e8c5eb0e96281426981e322ce1fdc3fd87df13a2274c32a944893a71d2c2ed89d308d24cdc33989da93a3078c8b387fb0fbe1d2c39c86770caa04bc9d882d30f6611a41549297141119de2f485e70a422294422846913b619dca2882bd13a128164ec93b108d228124f0c0ad139e0e444f08757276211a450749cf956202b44e7875107222d8c9d884691419281e503829b1665273e51d8a1a934f44349c24391815a273c5098b41015a1c6c2f589cf14262cf43ab8b0b134e07aca1d829b166a4bb45428b310ff61ffc09787a110561ecc59c841d072203b407792e1032d0e462ed83c1077e0d6c1c88b66942b013410b4a13815a1c6c2f589cf23ba46424e7c9cf1426265450a89dd134a14144518655025e1fec3ef82d4939f07d43ae83350ffe21a45008a03168a26824d3c29b167d1c6e38d89a7139e0ca439c8731098e1c4422481b29d6b01ac0b049a7a24e02b44c489971d6a33143ab829b150e2fbc07489a6a24f0a9475a4b458e96449a392c12f028a0aac0b580e328021c949d587e2962751a492e49f389821c424dfcb13137d1c6e056871b133b50944c7471b84e250344ce89f303f22c4438d8b45040e4b148e580b301761cfc14d8b2f160a195497687fb0fbe0b4416a82a9024e130c0d781cf25264d12962cab1239702b44ce89f3281a2c445008dff8eae280c4eb93710ce611a44fc4b458e72099c9574b118baa2ada38dc9f3133a17ac6ff871b281a07e4138873904ce4abc55885e90bb651c45a2817b219a0a6c58850cd85362c126ffc71b28e202b44f9940d133a07e42f587450bb60834a3c90cd009e4b145008dff24c2274259ac29b167e472c59a545391b20a6c495540d84ea02b44ce85eb0e365032585c29b1615514698792f9081e193c65c543b818603045985413967a284a0cec12f033927cea098ab10536509404f8a810eae27cc5825425853628caa09cb2d015a263c04f81ed13ae228c3fd87ff0f421ec459089a0a5b71304a0992db2375508e13a8622a81700d405e51cb8caa1d2c0f8916713cf31ec97c49c9a84a4c924cec9e7015a26744e489cf04ea2ada4e7c9cf14220a944e7c0ad131227fc4cb89cf137a472c6dfc6550d2e514c455499d815a265c4ce8cc51312027c4d3c7571b7d26760568997013e1d5c4c489bd134e26729ebc8a126492d0e14d8b42934f14144d353c38b5217629bcc1f3281547761f4829b164546460f99190979307d427549e793ce17ac26e871b015a2f228e5c56f13993cae39c873104ea09c43874ecb8bae14824f3c0ad13122ef404f89e71d6b02b49a14dbf854a0a6c4f98a8696270a9458949a7853a4f0c4d387ff025e50ac3d891ca979309d4a064b1d963a008a5decab116592d163a38745219a477411a4b3787d22f22544c29b15112cb60568a0095630a6c5964a3b85362d1246ed36928711c6ea1d873f0492237453c858928a2185411b80ad0aa61c6c30893d70bd60dd451d8b370bce17ac8a090cf237617ec4f2937926d2190415e94391d960cac6df8f2a947728ec4f285eb0bce17ec14d942323764de432082bd057e433c8a08ecb065650e479580ef07ca2ac45194a3b8bd6179c2fd8a3b16c62794867914126d250e479580ef155204bc72d471ba8a2092446e8567015a2ef430885890c2a4f5c2f5871b237628044f28eb526f31cfc39882f128da4de275ac641057a3b2c1958eb4977b02b4a4c8bbd28a226f42349454a8e712dc3865455932e26243ab89c70ce63b2c9b889ce91bb09c446e943b0c22520246ec249287623741388615208e03bc74c52a5a8fa119a46ec0ad28761854a288a010492159c13888dd254a110475aca031d6a275a46ec50508d22372a28d43b0bd61854124945528a2503e14d940ea8ab50ec2f58615049202b4a25945184e2411aa25caad13d950ee2a982070b1d508e14d88e3124e))))) (q (q (q (ReplayFast.packedGroup 6 0x3902277c4d309a20d8c0238c488913133c26584d1099a2e9c5d48ba5091213bc2368a0aa96b2fd426784cb09a213345d38ba9174a122425b84ef08c24f0c3a4439b81020e6aa59cbdb197a0fe4a588e2b00622fd41a983551c8e14a472084cf099613442668ba717522e9424484ef08da11848808a0aa96300c41a894a3a3e652aa1fcc3f92946377a1fccbdb197a31241c683831c8237e429a855721ba003c01b83771906117c0758e2b295614d426984cd107620bc1fc85fb08d6163aa57c1952956140c25754ad832a12baa55c4cf09a2043420a54a98736529e4088854a94b0fd43038d4ea7eb18146a74bdb97b64fd29ffc04706c5348611f8d4e97b7528c9ff8c831a9e134c266826704ea348472385a30c0a14b42e18bdb07e9528e1c48c48a7ff312401784d3099a4ffc07583f7106e20bc3c7880706a6391c134936f1a4152860778d4ea7ff0e249fac4471bbd4a569fa929508b94db60fa93fe82130424083810b26d9512ea258ba907d22e8aa4fc32f0cfe1d2291ec5cd247952762f69142a743026c9d0549980ae5262859c5870b0214827d9c67d0d753ec685982349cf33ec47d983851cf152662b18374a92b14542878594a92349bc16246478c8e190c3a4548d8d021d243238466a91314ec86e548181a60a3aa3cc559046551de52689ed00d22b7aa38c6b923e951a64188808a8cb18f431d8748a8bb091c8de49e78eae279c19c521f854207c41f2921ea8ab04e409d91c8a54f1d94890428581920a1223bd2090ed210049538476a8a31fec3ff884510d24c7ca2682b521d621e2a24c5310b1d50ee2ea8622a85f19ec33c8520a84b0ce40df87fb0f424b92a0cc1f1253a36aaa0bc5ed282717549974ecb8b9e3b2a907c1f1241e03caa07c2a5242150361fd85eb27d71da431351ff80d20a8497d91ff225d4b960f592e4a7d347fc9084ac78eb22b1a9f2c3a507b94f663af870ca7571c9c3074ac783e60fcc275442b8856128223bc0cf08ed26de9d58ac7053626da9e7c371156a4ee62af87489417336c2c749cd941627329d7c37f1fed33167e88fd50dd23f5a4deccc513794eae152829d13554e2e90e82910bee2ad29b1c1f10c1926663a98998a6bb17743a9856f0c1e223c44a884510564f929adc56f0d314d1628b947ca60f3fc41c58e8ea49b493419c52e18ea24f3c97652c5854617741f1860e82c31fec3fb87e50fd6058416f52978cca4a4e2638714a4fb1ce43968620a4831ce439691910c41268e3a983ed1345482e8478fdea4031d5c0fa920aa3fb1ce43968624a3bb161c2c09146a39720ac3e951918b0616248a3400b801601828a1c58d227b1d943134b438aae164a53dc0470c06149411f854b070a35c2274c75903d213a2539ca73053a29ea59dc1951e3129fe59d8a7e870350641c0905706f641822d9c5b316852dbe3b18b6ea2771b349f551278c22526285bc5e32481314e3408c52a1571b44a1750818d124eba572c56315c938b62d88e2c8853053c2144599864e1662051c02701450eee26983ba86bf0cfc1af50458aba4d8a7fec3cb15ed3e96151829d157d3d96883834e97b720bc43f44f783f613da208c41117b53cf612087c70ff53c262d883a89d673acc85b93069d6742dc5ef4e87852a2caa72ac16323fe0cca256c4ad1c7f215c4044b378132124c0c349d593aa2a5a03bcb3700ed37fe30a80fc98f7184c07e4bef83f60ff48ae4bbd819e03e25b3c55d045d2cee14a82a3167528b6516829d14452d0e2ae8eb296833a047e9823d1ebd2cfe2a985370b252cf62d085a31f492ce69038aee966f2bbc1f38ae8966b156c1e585f881f7033c07d460d8c1a4842599ce4f07163bc2598cfd31f8e0e2c7404b2d80de058a588ce5506fa395a585c38b06fe42aa4c6c1ed2771225e4c68baa8c1b225c3064b0981124d6a583c27d15152c0e01593b2956315741184a8b847a38fa544c6011d252a0e316865a93bb27747f68a831d0927764ee8a8306f63a1a4eec9dd1d152a0e1c183891fd129fe57d829d158929f69c28470947728ec745900f07163fb251dca3b070e0e347424a3b9d220e247f94a35a17e4a7c080877528f928c65188e911d0e0df47424a319ffa0e141c58fe89443419c7bd823d1d41284e8298ea10716419a507c5750ae62f92504ca091d623aa41c38eac941328241c6838b20e5282683b83892101281e1e79142940b00c489d49f5808e01147b249e18b4601fc93e80a693bb0dfc7fc49db9f8e3f241bf8e8093b31d6c900921493ab2a9c1f18a9e93a7079c9be49d1a82e11c21c0d419070e0e0482849a58ce649424d1d3f50ade47f24ccc56f0c1d11560b684a708a926462338470931b0f9c5d1460d8eb618324c5c37f1e11240e0fa875d2415182e3ad860b112e4842480c19502bd23fe0fa81ed03ce2882467c42108e1232612a817906460c7a3e0c1190c991c6e0bf93e88dd715443e0467795622802338c329227904c609891668cdf33640b0c1bb061505061528b4281e312ec38640ad81e2509405640f1977a050438d80ad053617ac58d8b23280e233a056c0ad131e03c40a0871b165a02b45888dfe828305040b0839185362ca20b0c1410e3617aca07919102831c6c2f580ad289646844fe40f182c250940a0816101e21c6c2ea839125b60a6c481439182c20e4486681eb0eae) (ReplayFast.packedGroup 6 0xd44407827518ea30ec3c78cef1b2536166db8e0326c2373c61d8cdd0a6e14b42d088a7101222046c2820b006a31d4040852d0056135426d85c30bf64f446b04d85849236126dbd3611b9e30ec0158cdd229218dc9de8d1518ea38d403f852d19de358253dc0e914f5366626c84db0381364e053936f010234548a48e029ac34ad44534cef81d2350a66ec4d909b60e2c1bf8061038237b265ece15071230ea641cd7723a62a0a5fac10d02162fd2624c62f0c5a2fd66b093ef1c412b1e3a891670ff6506c3fc4a0d821a264e31684188cdf0aac33a86c527ae1f843f5866e906f2b9406d949890672b1c898940e897305ec0fc84b9035d20b6333865f0a41150e0fb80b9036112268dd86268383155c1b84073838211a40398bf4879f12dc8784183830633720e0c4d3099a2f14039c4cd0a861c7c0e081b90e5201cc1e7872d09121aac2688bcf0c9e331c4164543879e1da43b384d107be11a42a18db717a615bc5e844898912133c268846917991bb63769257114520b65528a5d16be50445f0463d87aa0f443e243d3990e0f6a1e7c073088213341e7899319790f3e41b83df079e312422f8c82879f20dc4c983cf03a20f4c416873708c212721e7c3a3106e264c03983df0be60f3c31e834900e61334290853f0a6620cc5d443cf906e132c1ef841d093a073c0e983cf0e92118c1ed49ef87ee14841d1849e906f20dc4c9c073088211a41ef84f700e6193c39481b903821c7c26889931b6e2964035846f277e2f4a4c9c0730c9e1ca40dc81c10e3e13444c9846f13de33bc5064d358c7a18fc6614185830a1b6418e4bdb8a7214cc30f483397b620cc6e9482d81a2076c0eb84cb07be1d2469a834706d601cc26683df07ee14e4299861f105934d6233849107a933de43e910e97b70e1c5ed4cefa77e0e348ca45f38be60dac1ed4cdd82fe008a1e8c1d107a2128265ec4cf17ad0f5e1ea83d70e7e321e0eb846699070f541eb87392575312624c849b0e724b02556c185247d1b563b184b7275a44ea1fbc6d10daa1482039cc4908d201ca1a7d43d17c901ce1fb8cef189201cc1a78aad099a133c5eb841d18912ab6266846b089e29745f081271559312626684d1179e0f7c1a78bf50a8713446db846f17a629642a1806b245627e25fac4d309a22f02556c7290372070438f937a90ff03441ed407380e6133c2688837096a2f3241bc4d1099a2f3a41ac099075d150e39481b903821c7c87d43cf8e7e0f3c233407380e6150a419c389187d20be0689196905b2a645d4407388d212ec23580728d0315543404073899a2f840398be30caa2d7a340c6810a41150e2348489899e13345eb43f5955a512a1a7c82d00e60d3c2a186010a4e134c266848907ea20bc41a887f10f630845fa8dc31a6120b621f882d069e180403984d3099a20cc2188e1f106220ec41783f5071a30e2419c073069e180437487bf10b2220c27d482d80e60d3c2a18dcd17b601cc419834e902b1ba427d45438a4e0e1c641434f869e0fdc677434f891220542a180730a4e0d3a2a1c0730a4e134c2668543005e09d462c86071b25150e039852709a6133465e8355100a201c3b7882f06c20fd430384d11a6a150c69f43a189a6133c04485a7074120566ec82731b31150e22f8ba489130e1c1fb838d19de30821fbc54307ed106e27794a70f7d0fde29e8ddf19ee01cc62484d3099a37641fb841b105a12241fa441b8a1e204441c84ef1b82321c4188dc887ef33dc6338cf71bb201cc62484cd09a620541fb882d102213bc6e088370f1e20e46ef850f099e13446109119004e342404d8cdd1b9218b420d8009014d205667b88149bbf33dc6ef85371ba5377e67b807318923734419853d1bb120ce26984cd0c020fd441988590f7d33de0398c490a4633dc29e834f869e20146ef88391061320e6418df89bbf2014403876f105e0d846fc8e271bbe37d26fcc4d3099a18041fa4ddf88be36de2688ba49b27320c1fa439b89a6133c1cd4d2198de10d46264cf79892148c67b853709a613341a78807105e0fd43028d4699ef14dc29e8e3c997b0d548f98830990751a41a74c498a6e31241c48387187d312629b8dd317b70e3461048318c5a133c2688412902b03b46984503899e134431687bf0a06104a3dfc4cf099a4e52244c6051a610fe626784d10c5a22b48f9841280e7364c1fc8c49102a390424480731a422b7a277c4d3099e16841cc4489902a13bc7204073846e01cc1218cf680e70fe440a8e41106a21ec41b878917b632f462480290912377c022854d00e61efc0758e4727f6320a40acbdb197a312401483f909a6133440a8237048e353c67b80ef008a0fdc0398789106d205662483f909a613346db8815106252841fb4db78912377c29a83f909a21ae4a2e859519ee155c8918df897eb13fc2e1436189a613441b044ef87f2133426994a489132f6c65e803107f2134c26684890a460d54403882f07ea13bc720853127ea391a277c3f9099a134c5ed8cbd006212242918355100e20bca52448997b632f41fc94b11c5600c426984cf099a122471b8351100a202c403876f10b220bc25783f5032a17ec6418db709de390430082771c8d13be26884cd09de37e42ab845f0b1e11bc5d8448997b632f41fc94b11c562fd426984cd2966201c41783f50bf652d472386010912)) (q (ReplayFast.packedGroup 6 0x25c4472851f0a2619ac97687fb0f4225dc49d891092ef4bb43fd88a50ea2195497c94de92e3239428f85130cd61d44a2b48e98d8623a2482c8e50a3e144c335890511f61d44a63493ba12a25c44bb897d094a464a482c8e50a3e144c335874b0caa24eca5089050ce64be49b888a9115623c4423880122ce06dc8ef8a4c920b147c289851d0a32537c2b48469120a23daa6fc6550e960d141a3834b26e207b433687210dda128c227812718b604fc233895e92771d2c47193710ce619d4a6f490592ba4682472c8e503da24ec49e890510da20048b3493b96c611a44979245127124168e284a5280a24ec84a8904a98f4bb43fd87ff0f4221a4a2b891112e242544be8977094a4712a2bc021068a00541a58189233204f4a2b4971868a0d2ca63844f08d2049c4b894e5828e1b9aa71c51f0a26147428c8347069619cc33a8569270a239aa0ec24d05525072414c5e31051425625e9094a9670d1c1a586730cea52caa64c0c301825322474c349069623a2a70c7690802189215cc67528020ae434a494b868e0d2c0a38145129525264a4856f1285537e1a3834b12464e1449443d587aa23c2a6ec34706920f7c1f393e112a9536e3ae875112fd5366495829d12f5535e1a3834929ab100c20680d107b9534e23984c8a9a31d4490754cf86ba42daa66c75b053a183aa65c5dd0bbe53264b494a11255531e2618910a98b2ab426454c38042006c00f801511dd53060f3816d033152fe0ea8748a97b19fc17754bb92360d7448c5389848a08ca50ad38900e925ce2a88a149297252c9c28972864f131c19381790a85321e64383dca94b0d1c1a485eb07f60f524bcd4a512f2244aa5cc73f051923a647a8aad11d152de0c484c8a96b0d1c1a58145028e52ce4a3938512d9139e0f784e6a963234c1a28347081621ca4c0d4b112fa1d644c054b18ea61d544bd497992fe129c4bc54a786920d2c9d254a5a94a12a42558974a94b243c252890ca94317dc1a3834901b60f72a34c1cf038e06baa2ed06b07163a8aa28c347069217ac1ee509f8bd60f5284ac17b25953ade1a28347213e3adc1c290949b5f07d46d750b181b642c2a25c4e5221a047c87852838ebe188c9418620a87b143428b858118494efe9df8aee906f20dc1475421854227f23d7c7af2721506e355876aa7334e645784701a58e2bdc14846f78e021bdc3a45411891e061a9fac3c527454fae14d8abca7574eac4d953d78c4a189c2ab91bea7a30a6c56251d9864647629dfca77280a2bd29dec3ff0c4528fe0c08a3ea75b10049f551a7895607a48d34b738ebe199435d44918922113a56ac3e116e52ae656a829d157116a62d485ab0e914bee0a292faa7570a6c55f537f8a1a4dfa9ccc2a513654e561508a18a7031cb432645af8b5216bc906537b894e464a9a6d2c7290e4d329bac2a3054227fa9adc50f26e94d362e2828ca67b19743318520a11f4b1c2e25083a11e420a508ca1113fd4b06017835484a309f42d18985000a094295dc71b09911f2e28d87ca93970a8c14a89caa53b0a8414a89c493970a844e542b98c5e0ae2939c02f24af14a42a68e18a47f17b40564b498e0a2d2288ec147223a4c7a915c0cf0521480e06885eb07fe1f128ffc689269931061c58c4108b147d612e87d58dae0c823e5c25911810a9e3e587d5054d47ce0138a7aa3a716d424583aea2630f14a4c5123a74247dc1d550fb812a0f241d550ad8a2e14442c74fa584664674027828e9d0f4e0c1e290dd001e004499e83748ee309f43b84e478ede4e4a722c3b32725390610c82909c7319cc9ad4e37828a4e04a004e358bd60db41ed49a7934e44224ddc2a3054a26ea715c27d19bd388629886190bb1385613e84389c0713649394df98a2e14442ca468b88c21a2a6f6c5110bb10c2612683089bbf0554344910905ea08641814dd782fe109424d4dcf8ea61fec3fe88a511224eac34c47b7828a1eda6dbc75102da12a47224d978e420c2a6c9c23d0d31350e29494669a5f0c0c17948ef91de008a68ac1ed2539341e2d683ae92170a544854cef8b1a188a66ec5850b16148265ecfa51d0e2bc2632c52d0a5214bc8564c4986621da42f6874885a719541694c3d8cfe0bc261dc53523e930968dd86208ee31dc410a4c1f98ca32f46838c491bae34bc61d8cdf0f9a1e34612809f183e30f49cc4cbd84ca365a63ac01d002204f2624c2731b2d30ee0d3827d1a0d2fd63579202932b07b40f88994876b1ffc43493130ff6229442287a103ea20cc3aa931f028e50a41da91ff25f6149c02394509677178ca10490b841e3d7a425cb3b1dbd0bfe425890b05fe0f7c0ee84d5039a136c07f944a92170bfc1ef8cbd26c2373a17fd3611b9e0bfc66e8c3a85ff38549b08dcf19de0184294870b00620d544048881101e1e3c4028d431c060bfc63a82671a2a02246c942ffa6c2373c67780610a521c2c0188355100a203c3c788091102350c701805f067a02046c98d151216002c71c8c4904d20bfc71a490ba6c2373c677870b00622fd419e81ff0eda242c0268dec9b274d846e78cef0e1600c45fa806100be14a419e82010b4e1db4437890b189237b471c804d0015350e87393611b9e33bc385803100c214a48a48637277a345463a8e3519be4dbc887829f1a853616100807f0ed933be9b08dcf187633740158d851c6a) (q (ReplayFast.packedGroup 6 0x163400d87650bda476c121838184d20a3200dc8e5002a16343b28953068a0d1c1c0801b2942476c134920908de101200dc01511ca1634010801b0a3250fa1a4c76523b50c9e00a8345068e21cc35c8e9b0b323a72010c01500420bdc4724021864e008448f88f90a260d1428c834712b6164c03786c11d3500861938015068e0d2c9c280210a3a0cec8e394a1069114760eb9451068e0d2c9c28349868e147c28e88e11196245ca5d83488a3b0d1c15088d7118e235428e88d28a3f0d141a389db1d02234c48b806911d500861938569002a0cec8e380cf241217b461e87650cfe0cbc28f80210ada03e40e68749062a0b222b6c015067615b48e34569868e339c1a59385027e42fc53683df080215a42b6c267241115a62b488e11236246448b8915123a07b43ae88288ad315a48d089588ad30d141a389db0ada0a5403791e512551476037851c87c30d141a390510712417a1a4c06b1d390c9e19386bf06920f844b543498ad225ec1a3834923724f821f0c32711f2256c1a3834b270a25bc0a386bf0ad225ec1f080670eba07b41a2834906ba20a4828905d125a4ecc95b826920c50f861a3834907c2479235fc32711b60c9c47c834706964e144b781470ad225ec3ae8d7d12b515a623780148a3b0d7474e4327802a19fc929850b0b1a08dc1a383270a3a15a446686bf124a01ac36046bf868a0d1c82890571d360e144924569802a16341a383450ad2414482b8e9b1f8e0e1414d88d28ad300542c68237068e15a414d88d30d7e1b0674e837d1d491afe1a3865b86fe0e2c8304569802a1a341a38e811fa63f242a58c408a3b00543468345068e238c463829b1d023f4c7e488bf1f8d0c9e00a867f068e0d2c9c2851f0a26147428c8ce716e611bca6d83270ad223ac47188f711e207d44144327802a11bc0f6832704e203f48d28960864f00541a3834b270a19fc5b98449088211bc8db8327028e252ca5a940512110c9e00a834706964e1433f8b73088200841a483270cb64b5c24c465b83da005423784410892536c27191b7285625e4483945d1d6d0c9e0f6864f002a19fc1a3834b270a073c0eb90bf173e10045b994db09c61104a1592cb064d16661bd8ea087c30f7c9f083e08adb238414a88e28a171d942c686ba89c70d1c497893f127a24e44908ce7105224d2240c34706920f7c1f183ed27c225a222ac7390e210f5e1c58fb487ab4364401433b8cfe0bca193c90d12261b0c4bc91a3121d0ae60158a1483e71b0435f850a82df1b3c19291aa817f06249d34015802a259200fc12f08a90056271832711be0f5436e834706920d2c2cc9385002a07cc1ef94c307ae02fc06f9203003e25149748865114a1f943aa8345068e0d2c33a8f4d0152500434a856d070a0e2c317865b2126226441c9346817f0f7c9748865114a1f9443681ef0ec20d1c1a593850eaa133436e8481028a4fdc7a688fb03fe01140148405280202a426c833b28a217ac49d80bf03b61d2433687b70d2a042431785270cb62264081876d02de0ae2240c94300d623421ebc4e3064e0d1c1a58599270a07cca6183df25de25120f9c3470b320d241a583d7270a138c193875512ba07cc2b394c325d2219445280a9128907ce1ea943b0029007e475848125d100561a3834b0b324e14271832711be0f5447a8349196a1fa41eb81f3120a037c010801b003e00543c192e911dd1e0e1a2834710e61206430882510ca22943aa88eb128625540a2867527ee02a497788fb1b2600a43c18819216d07ce3aa84cd068a0d1c85a88e7296221cc43081f311d6256c4ab894312aa20940a286750bba030c3bf848110e124ee1a3834906961cdc39c8c8691cf4ba49bc88c68fd31fa41ef859909c60c9c1a3834b270a1d541a28bc910ca229449d864f089e049c4a088e711f250b4475494183ea0d1c1a593850eaa479c09f814508ce2524336922c92771a5434b8675129123ee0f791e68fd30d1c2cc84e307aa144c9cf8441081a535ca218f2b14d91e96294839f0a9646322ccc47109c7237c234895e864f237c1ea8347069652cc4b69385128e23dc47d8327130225eca6584e3121e16643d288a90d3215bc4ac459991ee078c1a3834b270a251c0a2893b02bd138e4a388f512ea133ca59851f004224f41638599129a1b1c155872b0fd25002193c1ed0692480c4b4814511ea25d426784e30fc24c0c10691c3125603243bf816d02e6243c193894c89c752cc3ce815f09c624ee097893c91f723dc1a3834b270a251c0a288f512ea23640f588fb0f3a36ac4ac48fb91b2532426787e10efe23ec66c8173055216644a649118bd61882482c3e129ba256a1f0c3e107da25aa47ed23f0c4123ee48788d902da53243bf48f58976529a46fc8df126123a60fb80b91779237e46f94c291cb144c00a820a91bf0f543ab93b10ce6051c271c1ed0eae0d141a5833518b61fec3ff8127114a21a434a864f089e128c26384c1238a243a1eac3d51282260c47e894b0a3e144c335834506961d5ca2b81ed1226138c227812718b5138e25184c3232625fa1eac90511ca147c289851d0a32244447d94e30e964c9445083d511ee11a42b484d109c621c499b88e889c7177c2f188f9294a23c21ead4e3264a22a443488a10e960d1c1a484cd10c6237c84a88f50d86129443884e30bb6178c1ef83d49223) (ReplayFast.packedGroup 6 0x38e626a832917c6135c5eb81730d8e093418687eb1c6b29743fb92ec9c3713544648b9309461cec3998dab154a079c4288be10cca386c386485189b213545e786730eae228c42887f69c3709cc26a81bd09ae2f5c251873b0e66136c6d3871308ea384e9dd8da0919313540de84d717ae07544648dab064a4c5c8a48da71a7311d46d048c989aa232459481bd09ae2f5c25181cd03aa136c1918543036227f48a9829b1a723502464c73b03aa232412a93171b5506f626a93ef1c262e4c26c8bcf037a2f84339875710a21fdc19a8e1783da2972428c4d509ae2f5c0b986c709b62f140ee84cb0fd621c418685dd0bc609345ef91f9165106f69f784d51c262e4c251873b037a2f8c42884d527de384c5c981bd17c6128c39d87330cca4fc20dec4d509ae2f5c0b986c709b62f1426c8bcf0e8a132c52e814703da4bb43ff87f7038633a43f581bd1651384e39d81d5063a0c941918daa9a7311d469c4e118a6e18826f9c10113f537a650184a513f5378e9858be89b972bd42528aec91f7051c47d4dc5a7c6296a6d5c4d509ae368e5ee8be317ae12a45524bdd97ba2aac2528aa29ad335a41668e4897bb129c2558bdc9997135426b8ccb16c9365e1f38aa7094e2f626c9c4d509ae136c5e18bc5094e2a7a6bfc4d509b6100a6aec045008e01221b3cdcb27de35720a4c367029119e633d86790e7e255499744918916124269dd28f12561224312858312a934463b0929a99bb24c44b84a158a6e285266ac10d082d332ea308b5e9973177c3054cb586ee21ca654d0df0ee6359416b8c24990f051c62d4c49a3fe0bf2426c4a9109930c68ff8378984b4d3c2be4acb8bbe0d1202ac05515952fb60f882a506892f2666583af0b6a1c4a5b9c0d900452d160df8162850f0c840ef828723d12c7605d80b3123d21360b691f1109a4e42535cae507b25262525c04701de458466a4a158492457a153c2a719bd27be0868418939715642ab8059004526de2c3851f07ee061a4d3c6cd0e1d26564d394992101260e39f87310d75260629088b50b1d25fe9fe833292fb1634240497b865206ca40bc81712e525e62ad93b88aa31544026827d06d243b49d44015802a4cf24bbc0151d9525d600a943c92e3005496647cb802a1f2a4b7c01519b920b600a882c92db00544f743f7802a0fda340c0150d0125ae00a8c24830700540c14489802a12224b4c0152481259600a945492c700548a74961802a4a1a4afc0152321257600a91dc92b70054a174959802a490a4abc0152165255600a923c92a7005458e494d802a4b6a4a5c0152515252600a8a4a928f0054535447f802a11fa4a2c01527f1250e00a946c9283005465c493f802a2fb249ec015264d24ee00a92bc9273005498d4935802a37a2498c015231d24be00a8de2925b005491d492b802a46ea460c01511811c5e00a8716925300548b54927802a458a492c015228d248e00a90d2924300546f9491f802a4352011c0150045148600a852090531fec3fb87e50fd620a248ec5c522463c24a40491b8d6619aa48cd0f10655245e0f68e54922b1ce4313474f83a652fa0f4c1e90e9d244e2ef94cc921f0c94932490d8ea638e2078c6cd01e120ce0fa88329213030c90f426b8eae4ec2047c08f04d5234620f88d0920f036471a49058bda390247cc52f1aed23de0fa899491eb07c4a07442b89aa31220bfc17f085501ce0398ca891e301cc69d48ef80e63712475c0731861239e0398e1691cb01cc70948e380e635fa470c0731a21237e0398e1a91b701cc70848d9802a47223a7c74f236506760f6819c91af1a0c98448d58eae50b2469c75126e1234628b9434918b1a0c46248cd83c62d12465c76324cd13ae8ff8470849f0c2c127830c88af01cc6d143c389a6209499b877f08ae0f0a16cc74f09d5093e12782d8918f030c90748bf83da0d1240cc0c310312186237830290971b3438848299b2e0b7a40cc757241d1fa619491b68f4707e426181ac8f2b0d74412884307821c9c8ef43d587aa4c4a3c1d08f21211afe2fb94868d57117c90e46678d3e1aac3a4459997762a6c2548bb48adb19ec2b245698eca1ae4313451f802a1b4c36b90b28a3b168c289c02b1185138e4258fe0890317ac89e43e1939626da1a5c1550d124d7a1a3d37527310d163ad93d4864f14c42ec429f853e3aa41c29076853f0dfc1be8eb081e7005432f86671bd1005600a8930803714bc1aa401592a603cc193801b002a11bc14f83f109022362193c95301e6006c1f6829f864e00541a2834710e61ae41f0837f20a503ce00a846f2372256447b94b501e60d2c06784e281e752d44ac83df003617ec46c840b299201ac0f592e529421e8c4958795053e03ca271c01b0bf600541a2834729b228c435c89da8697006c5cf875b2856243a010c38520a1006e4b188e5002a16344a98345068e21cc51883df0a26006c2ed85eb004210048d089608043254c01080150696234446a88cd167611ac46b434ba986254c0108015053601ac4918927028a030c8f2943128a611b4494401b91ca00542c6851312a60d141a38a3100361acc353932f282609cc13a834b068e0054472858d068a254c43983df234211bca29434b868e0054472858d068a254c43983df298607b41a5840114da390ca6d846709c6515ca49851983ee2db2289c8e5002a)))) (q (q (ReplayFast.packedGroup 6 0x22dc4588871073a01241de81c283ab002c17f84d7039a07540d584d50e661cec65341a985ee11c207fc5a704e61dec07f835b044903fe07f85370a461dec2d3800b05fe0d9c0d4874503ba1ccc26a81cd09b6188407c8409039a077407c806109aa136c85a83c308ea21446e38d5d072d03fe2d3800b05fe0d9c0d48c4f04a61d140ee81d90e6607343a080f901fe1ae412491d904160bec00983b90c4a46d42c8851728e903fe2d3877b00160bfc1b381a91b2e018407f8e491bee353463f8c471bb6149c023839781d208fca3340ff8e66169c3a2862100160bfc1b381a900c2002c17f81dd09aa073426d80f9212e42d407f8de486cf0d9c23d85a686cf0e5c00582ff087e089630f80610092017c39987450c42313c1298d97193e08947248c471a9a376c2938636844b313c1298c9f0092169c132827113562ff41128c231a660d9c6348d0b068604346454225809207340ee85a704e203e41e1833d0a4a017c2d3826504e2365c5fe8637189608945fc8c090c5a4a6231bc23b0c6d187e2d3826504e2313c1298d990ef630a46fb8d3718d634346de8c9f00fe03a495a8cec872f313c1cb88c900c10e5e2d382730f76149c1cb8c4f0b4e094c4d5861f188e353470e8029070a08fc525461f872e169c13887450e66159c30f80ff83ba073407f8851078647cc23a47bb8b4e365c7248d5104e232148f98c4a872f169c23d85671945089626c84d718264f1461b404d809a07fc086805f067e135c26d839f0f4a20146ad859b10721db44f78079072e0ec4617417182e208923dcd2cf12e51dee005843f05fd18de1c58d5b08b1169e636877b18c6099c682820109ae136463093c517961c2c3bd8c631b4e0434316834300c2149c02f85a70f7630740148d5d001a022431b8da08ef7135c26c8c61278a2f2c3858da7021a18b41a180610a4e017c0168c251a0a080403f85a70f721dec6ae8c1c8b4f135c26d85a30b4e384c6d94c2589ae13646278c61278a2f2c385802d1b4e0434316834300c2149c02f91491b4202046128d9b19ea09a40428db3183a07fc0229158984b135c26c8c61278a2f2c38591491b42020401680610a4e375460e84d709b231849e28bcb00c20e2c6ae88070ee6201426b84d9189e31849e28bcb0e16369c086834300c2149c02f876d03fe02141718d2d047e3092630cbfd1ab12f2e29b8c4f0492082c0078d13006a094c8ba8c9f18c2369c60e8d9b18c6367c5e58343021a14bc0238355100a203c3c78d851a0a45246d0939d1a59318664d8c4f9ade09946278c1717fa35546c98c990052135c26c93c51b06043429b827118c20d0c3a281dd1a0209cc6c78d27051e322c66682450ab236941054c8b80fe08040228df2989f01841388c6104ca340462782731b1d313e6cb8d9500be135c26c8bfd1aaa4f146c1862d0686002c17f8577100a33b421f8d7497fb2ff41668c4f18db35bc5688db8989f2ff462782cd1b2e3652627cbfd00160bfc2208c4f00c20b341548c4b18da08dc1218cf91aa209c464280e904ca09cc6918d6904fa180c1534c6d989e018402f82cd055245d41398de11ad20e2c22c88070ee631b2627c2cd055214dc124826504e245d41058273001e344c6cb8c85024e327c6b48d231aa237846258dab0a5a01fc0748d6097fb37146c98c9913571c2c3a281dd039a09241328bfd04e2322c1478c8f189e324c07c827d047203a44d54df3a56238aa6f1c00f249d11ee00582ff09aa135c23d4dc59ade326e64d8a150e1536ae6258de106fe37ea645c5370e8a07746458c9b048a1564132820b051e369600782309b2f002c22082fe9b27002c22182fe9a7b0b348e8418d902220e40c64c9f993e00c40158bfc993f327c0148c229a27136426d8d129a7315649c44d138aae0de21e1c4d509b6102c1e14ccb8ab2164a129ca1504a5321e9f383b098db370c6a84c33870a0df46114bcb983a0dfc6cf4bc39bb6180c6994b2781d63582464c4d509b21ae4238485183ba13540e684db18da03fc85a447583ba13540e684db020242d461944118a5237521e1d0b51a7907be8818031270d06f60f68c8682bf07d4339813082931ae4181400b82be1cec0a4873309461c4c2ea84d709b6002c26a81bd1b26365c2018da4837b128c0e681d502921cec39993df02bf052400584a3039a075426b84db17ba4f742a181af024e37140f7814702be1e843fd886525da49645e583e91405052600581dd039a135c26d81f50eba05245e183350ffe21a48d0944d07be37ca0a4c00b094a052419484d709b62f2c6e292fd175d05260a4800b09461d1439d81dd0e66135c6c98dab0cca1c340fa85bd0baa09b46cb828f037a129c5538a810bba0a7430641bd97b22a8c6c08b268293135426b81bd0822002c0fa81491b56364c3a2873309ae19cc92891a10ace0f7c6cb85d50c3d06f600581dd09ae136c19493dd1996378c0fa8673026246845e583df07d2465c501400b89aa23245c981bd078621440058be08787135470b41bd9c3613540de84d717ae128c0e681d509b606c46d391531a71002e70d84d509ae2f5c4648b9302e606f45af84db178a13645e7874503ba0ca45f18751266a2e1471c828f165203242f1800b08ea0f0c71a400b89aa1d140ee828f16521d046a08d13053a0a5413e8bdf15de0bdc2c6800b0a15) (ReplayFast.packedGroup 6 0xe0c1c4907098db08fc5934c6ba58e10125e1cf0317863bfa634d10908e1318e4af871298c33a64820837f208531767278ef106fe3bca627d0471d320e248204c4b8396076c0804c47a10211c261bc7350e8e1882619cc1f18320e2c6d64b079832340c5838dac985f42a484c8ebb06fa3b0a1ebce79185e0f5c73d4c2f86fa0dfc73e4991919e26425e5c95b0d750a7e14f8bcb20e12cce5998efa985315944924c2398463c02612c983265d308e07680e91d59307610681a707260bac26c8520982f13241fb90a6877708340d3813512460eea609c75f0e1d303e0e881c9035d302639b872d0d752ff6346830297f339142e24bcba0f60e2c7554bc3871639425b5c2c10a412da683c8ead06fe41ca5aac95b04492d3e37d83c288cb11941b94b278a52386256ac01312f12b46022854d1ae124be497831e9507045c0114a4ba3124dba505c4e5058a05344c949ef924a1c324efc1830939270e1fb8498936f1cbc39f862493571454131499386760bcc2aa858e8f3307fc3cc45078d72165c994847088e711ac233872f0e6e1cfc3a1862508e910667e881951db90ec6283859b083211cc1d84985a6de36143c5498193860a544d8497987260b1a49bc019002e16044db48bb917624dc1f18ad4926f22ec5b583ed16d124ce24a874e924f0fdc24f47998b420d04295862d222a444228fc32d0a3e05a209bc10d032a00b40c68799026d2326196832a91772d545a783e716a5206e0c0817d00451ed640d87b4916b22d431191ed01f922d69fd80fc916328d44ee485f87fe43da428c3ed24b120de1f789028f7712f4490477d8cda1cbc92a884e8ef71d942c691da8ee30354065840a8eab155c7a8426184c2060492f47498a622d0a3a2c30f22191d060b480551ff9014e029804f0269192e091864b27191cee3168cd48e6700ac59347178a4e436a385d315029a10b237bc52f23c50ade16682b68d53217c8b7801a8ccf411441b8ae48c8f1d5405490f925f505960f381648c530eb41d585b50939187e09a896103b1172681085a99fea0e2c74942879dce3b841c58e4c8017002c1434055801601522d3c00b12f115ee00589808a13002c33344db8016524226cc00b0b51135e00586f689ab002c2e444cb8016523223dc00b0ef911d60058a0a8117002c04544538016191a1e1c00b28c90ef600593ce8777002c7d843b98016527a1cec00b11750e5e0058cda8727002c937411d801604721b3c00b24e10bfe00588b485f7002c8d4425380161c5a112c00b124d07be00586a883bf002c88041dd801644aa0ecc00b0c51073600590ee82d3002c3a441358016077a084c00b0c8e441207fc00b033e18a2042c00b00aa0dd2030c0090006029a02fc601221d01362888590809314bc69e400b9b2e012460b8d9501fe002c17f873309aa13643a0842f088611c46c18c99087e1a3435d862d1aea3664502837f1af5012600582ff0882012411b82490e16090c042813502120184294803100be18dc62581350092092403085290486021411b870b021200c402f8637069a1d1400582ff0e66136426d842f186e04340268c33072630a46bf837327da188401f8c2f04d20734604404d8c5a0434294803100be18dc07f8355009a46bc5028805101e20e43cd8cd521fa078c88e410980c214a4018833d03fe017c07f800b05fe132c6078d5d07162b446a8801b05962014407880b100e437c41c879b0f12222c3b989851aca01d42be857b0bbe030433a815b02b21a44084876d026e10bc0b48d4122aa2a0c3618992826b1dec09a41cd868207fc0448770826b012469981dd0e8a090c1488249010a018407f8733026a09d43108bc3161a09f41338d0a826b34cc61181dd01fe073407c8c6901d2275a024c149026a01240ec9175184631a403080ff0e8a077439981cd01f234cc3108bc301d2277a09ac04900160bfc21f82711b3501260a480610e160764024800b05fe10bc294803100be0d5c4038773026a043461b8e29071607ba09ac0610a521c2c01887330e7600d499d82710e1e0d5c407879b01fe002c17f84d509ae52dc09b404982920184385803101fe002c17f8441085e01245fc8c5d190a31c422c880f0f3604dc0c482fa8093002c17f842f088205243858031067a07640308135100a203c3cd80492292094c6ae82251a3e38a40868d84844b052403081d9067a002c17f8441085e04d440282530716357440387730e1600c402f8dc3044a04346c28cfa84a7017c6258c37188e30240eac62d0aed04d622c8ced188d01260a4870b04a601840ec800b05fe11040ea8225021a14a4018833d00be03fc26c84db026e04d40f1818b06ce312c6238c2f0c5a33b42d08c83100a21bc37286df03fe24dc024893286cf00c4086833d1aba11644028d8506ce099468f436788b2201c3b98031021a0e2c07f81370312002c17f844100be370c6a882fb88b2202c445852901fe002c17f84d509ae114c541422580160bfc21781d90292018402f8c371c520e2c22c88070ee607be6e18d4080930eec02441d982921c2c030825301fe002c17f84cb09ae136c2de93bb04e609d421f8c9f2792366c19e8529088210bc60e8d5d07161164402880f102220e43cd8da11b72369c040862d021a320c87e899319aa07bc502876d0e961b0c0f1818b25be0564339850903fe)) (q (ReplayFast.packedGroup 6 0x50ec8ed83df05fa11ac542408f946e02dc4138401265207ec23b8769146a0cb417c928f1526160c94f90bf02022b74a7085e71b36023c69d82c1127128d641393290ed207ec2008a3705f222d454986b90b064a7c62590bf020228d456e94e1247e27743374add816e184469d89390726114c221812495271004a11466f969a2eb45c68baf0cde2dea413d35305f228dc549862301ea03dc1ef8c37277a02dc05c895304ce4d8490482fd03b2209c9974ab395b22bfc5698afd0cde2b72557c29f17512a4e13a8a37946e100407e4a3792a628dc5f18b8514ba2a945af8751288d28de7a0827301fa0ffc1ef8e4305f2254c54982fd0656163499791fb24fa4d847da882788d6176c55a8a37155e2d7c7828826955f2eec5be8a9b16a61d44a154a9384e603f41ff83df05f2254c0fb832311d20bf43b2858d18a62a4a153c27d054d2a4e51b8b1703da2f145dd8b7f17624cd45a94a85978a2ea2413ca93155e2a144138ab2891f305c247874e962f2e3c5cd8b79162e2cec5ce4a37946e2942821cbe3170a2974552946316bd3ec65dd8a9b0f5e3ec27e4c3ff12f92a1654280c9155d3ed613293c706413ece3a893f322cd1eee1918b9f0db61eec25e813b21ad3ec654d925d171d3d9614a8b289e130fdc3264cef92be3b2a4a9c9530baa0be417e91b919dd2dae12e8b6b0639254e17c8f091eca02dc05880b91f620ffc07a80f705fa1d942c686b3265e25d493e8c371c5a090c10389531f66073c999846b07793ece26e8c17093e328a7d8c2f91eca33bc17e4f6584ea3c22247c48f0991254e3a389529e8b4f1c2274f419c86146272fc4dd0946397c5ee4f3f84d24822638c183004613246384f2ba33e117c04284630032113ca08874e9b3f24ac6cf4c5381fa0ffc07c8205040e24e4629896a9e1346e407e4f07975e2e343d58a96812f025c1314bf186562fc413c4f05825e323a781d0a709913c0648f845f00b1394e7298ca69dff257c0b44ef38432470a765c76128fd30963b08c37264225d461282ff00293b0ea4c855721020dc2375c27d0dd53aeea2e905499b7336c0b44eb78eca25d2756c313058929f68868a7c816b02bc05a80229d57299c311479582f61e524b1c15312c53aa64ae84d49ad305149e9479d8e721c4a3cac1d30e9e05e46b44163828e058c3ca879c85670acc8874d938e6e364a73dc52d1eca170a73cc3a3240508be106822f05f7069c17d4d418b4e3502731cf77047a3a6a573cf8f071639d253acae715c612ac53a4e61839e02744914e5fa5ee126a4bcc31f02fa25e418d4e55865e248c0118135023e0bd20bfc023274605fa0abc1570269394e23784c8906b060c41a41a1a8fa02140d080f89c8b391480d420f841e0a12724c4a71751391674783851ff51a1634285649c83429c24f495392a6008c08e89409c733b8c7f690131e3a3ef444f900c9c6b2bcc5148ad725de2bba714cb1b15be242c5bd4e1d865a04d270dc0150e1d284e5098e199c320e341c490569c333a6c1c38ea486970d2c2384ad1847a2b42709ca53004538261978521190a0e4ca224e03945246545794dfb92062b8a29fc53f21b9119602a8465026937de6048fb30779311e1818c46944b2b4c91a8a249be72ea45d78a970956291a6f2cfe31d060e2c7ec4de19fc63a0c11e8f609bb72eb432a8bae9bab01644b04bb98ec21c3a533c27501f929961c4948a948f481c5d44a37948e299451b8b3b14cd274e5dc8b7f13a62a6a5e2cb85179e2ca459d8bc48b332f742cc45d18ec217442444dc794c629243378a449b8b14a42928ff49b7b00e49e3813912723822624cc4908e136e64818ba89b6732141784c3d8d7230f26d5d16d25ee119a6d3d2e721e9369664282f49b43004c23d4ca78786329a6cfc5bb0a41366e29092331271366621184c889cf28a45678af515e6372c2734d97886a19326aacb4d1aaa2ea234cc7530d31326e19086d31935365629983c30cd533e623e822483bb0cb40b481dd19f1364e2dd86809b1f1b4c1904d758e6e35d26c1d0591d4e0dfc8314d7fa39e1aec33f82349af704742164963815e258a6bac5bb190935c649182fc9adf1b649a44d6989b21b6a6aec7610c41356e1e192ea82af005c0ab4d5989361b6a3d9c12f0f6535565bd8a4d1e9a2eb269bcd3712f1072e0e581db01f1245639689149aa30f0c8b94d4d8842119a6a0c05506ed022e699808b030d34f60fb81ac9a6f0bac173824a8e071cdc18982f48df31be43814d3381ee03d409a4d2d990a05a2693c73706260bc2681c331051a0a3c0278d049623013c119498b9a062c441c5898a9a4701541b94aad899210bc5564d1fa3422b8a380d0c90e01344e3af83b89a1b1a242384d0b8bda0cc43b2895b02d1341617d82329a073c1478383851ca53406092802299f716ac67cc6d30a41336e70186850a4133562558a8e88c311842384ccd9402263c93089e2994f114c2274ca397ba464a64fc0151305326e36b8520993310344394a7b9d36414482c90571de200a453d47038e0605a2649c5a706e9323e6478f411cc60dfc7a24c8f991e0e2c1be8e60991f397c1c28f3e990b1a1c3418520893312ec24c4c838b6a05a2356c8cf02491a8635086ad02d1055e00e815698ff049446c4c71823a113a5b4c6a70d6e05a21bdcb6918e23aac1bd8ea898e3) (q (ReplayFast.packedGroup 6 0x49f49908b6b0696505469e88ff194611ca247ca6d03424c840458a69011d11ce61d8bd717c62f8455286c3095219543a586ec88432344238441f88e2233c9c241a18492023e045808f0b9a174c0d080b70162235c4aa8c85044225620d0c08b011e174c2e680fd14da31ec642861b1b660bcc1108c1c811f023c045841f0b1a068220fc0b70162248c197862304964c84699821f05e2047c49642ed816e02c4491832f14a60bcc176892d136e047c69941a18b06022c04780b70162235c2c4852126c202e4197847122124204344804b043e15ec496866b08420aec22789951cf21322047c08f0b1a4cbc2f38a34811f022c07e83ff08e24204a4c857f011e29b4344935f1c864e1421a8d3d221250544e8821f0442265418281a1040a252c20f85991df23ea483687c920a9107e4ed83d7185e2ccc64787c914f5068607e8dff0b1218740ee408f82de2652045c48f034217543b0885f011e126426580b7016211c448f85c12932022c947943b1a76107c239408b811e123c24c81a10baa132c2e0820d034e1d8442f9499016202dc05c824504ce09c404545c1849609c4677408ba64249f404544cb811e123c0d085d50ec21b7424c85fb01be03f40e58a6d07be132c2b385890c2a257c0b484711d96118c66d83290b36274c122823726c209945578c5d13b61bac2968ced220e1702375c6eb1f45274e8d089d296cf0aac0b58828905b0dfc6aa44cb8ec21884990927d0496498c5b541a1811e123c41681a10b12160c24c8271048a132c6b680f701ea185430e83ff08e202c405b891f23da02e46998d5103b231c4999846303ba3caa265c48f0342099c138882d093247b42c1808f253e24bc627866e8343123c41685890b0612640478dff01fa072c53683df07fe1874238824526c2470c0d0826516ce07740b485b70a42098c2658017233d2d9e6aa847108c631820d0c48f040a1264416847101fa187430c83ff14da072c6ff85890b0609e45b38d9303ba0cac0fb8b9f0342353449c4b67905a03f424c848f08e20ffc1ef85890b0621ac5b391a120862f82375d0510dd63dda5b3cb9f198e43ea416c499091e023c5b393bd0c4630dc990927d105a02e405880b7049652641388267011703dc238891f08ce4bdc46781b50636022a416cb670c460f7c990848f277a1264047824b1c8629b4a4c936108e24d7c23392f7086a34f44168ebb1aa92f7613293da979719d40984b7f9b8e29825b3cf3f04ea123c04784990496390c07e81cb14da31ec667827304d2186c2e985cd08e2336c265873712aa119c56e81b50631096e12d8320905b2f7482186088a1716342ea8c248933123c04786790a161d9424c827510591266047848f0cf2142c3b28499105b4cbc4ba85e710592abe7bf8fab20c61bac7ea4499891e023c2c686790a163f24222824b01fa526413983df23422aba247c49916fe2d9c05b80b1091e03d46259288891f123c24c8b7f1bf234445d8c53712552dfe24c8bcb16cf12645b38bb116fd30ee8d08b5e96ff12645b3949514da11c45bf853518761a044e84b7f96ce03f424c919d07be159c0478e290a6e16542ab89db162e2dfc701867515ad2d9e24c8dff03963aa42474499891e17543b0808f2876188461b932124fa179c2f48b67193e38b407b80b7016202e42ea8ecb08e20c9448f8b6b1ffa117c00c849901152d9e24787610baa476c3108b670bd2179ca1d927d2642023c64f8a6d152617545b58ffd001e082ca4784a323262bba5b5c47126be119c219911e89cf2dac18f448f89ce123c05b9176989715542ab8471123e119c21089ca906b20d409a4bff823e04d25e5c587016e082a53ac1a71a4a08e460a47bb94ea4db4571448fa6c2139c24787bb1763470c485c53723791eee273919d091e023c29b85950aae38a463081cb09ce03f430e848f0b2a0e5c2ab919d1bf252546ff8a6d1c86023c56e87bb0db2242c9df4a858b6e2ffa247c4e70b0e03f41ff85811bfe072c26a886b0c3a1a8c54291c311d22ec4a3c848f12ae003c86e8de3194d2a1607e83ff07be11ac5424bb184b248225ced39b24f64442088c1111309242e6518b2912162e124a9d1a115dd139e04780df12a6139c05c8bb1173a49f41339361276a0c7c0be892d007e13245598aef17ba41b4751906b20aa1494a334bc582fa34ca5cec27509cf254c8fd808f1c8603f41ff8b9d24fa2ec413c831d04ba171451a91d7036a2a4c25084e715dd28d6990876512ea28d25d8c95323f6023c19191d715264efa5cec0fd1c86254c19685d318f6186c139826915aa0c625cdcea31fa208fc8354ad595aa082a5c7c01d0302325257ec7650d75254e047895301720cac133917524122bf2559d04b1f8a08fc74c495392a6023c07e83df22ea2e3c3378ab3152643246304b8f81fa0f7c0478953065623a48eb8a9315652bf68eb8afc96ff46847b24ab3a3422aca5bcd1932342128c1ef946e968301142a68852962f46845f04a85a3422a1257eca9315be412c74c838b20812b762388cdb0e6e36aa549cf7d168128de2558bae92a7023c4a987650c4217a42f39321146b20b435d495384ea174c2e68765011e03f41ff86130416256c5e58e43039600440b483c3075a11042198d58904f11042248d3c811f023c413840126a650ea413d353011e17543b0885f12a6) (ReplayFast.packedGroup 6 0x2abe2bd8f8a93a70a8c4e94a2ba34228aa543c559245529ee9db83c294e716c464142bf857e0bd2435d48710d5231e4638031005e3b32534cee11fea3e3c51fc5a3149528d60978f1e87d345344ff83e9178d225e759889693a70a5458649d1877234124e1cb6113ae0fcc5af49b789b217624cac32f1a5926069a6894290d721ac0b4485f90be0a8c53947d984b21f624bac5150a1e164a49cc93904f1251e4818bb6927324e49b34943a74206149b34939830a346244bc8971751013628b804c8847108c4e14937a3422b6457f8d691455233e1518bde852324c414848c79dc200b478d48b595be2eb42b88baa9163039449d485f94e60a545434827954e2f7ca028be68fb3089c29041379f9e3b747e58fd1026e3c5a3e5cc8512b11ef628d8dec8f671cfc17a47338ea2231a376c2e307261002343c7d921c63142341c9590d061a1c4aa93208dd74d5405580811f211aa60e381aa8a3f1d9428f465987121cca02fc52500bd185e01886a88bcf143c3e544738eb611ca2e0c3e326b915ee017865880f700e403d44eb8c923ab2130c0d304c10bee10682fa89cf00ac6b044cb83da316a247c04f266111de152936288e715cc962441f847a1ef220bcce315dd10062e98955125615920f4cb6516962d7c0f48a8e87ff4a749d543d581ba04d218ec02302fa139a17fcfa1209a0bc62d18e7a85cb0fbc1ea42c1854226020d0ca2915e62bac53b826b159d013e027946b009e10040d093ad0c4609d463d42bb95e6507c57a408f811e2d320d0c04f08de013c2008a67009e4ca420094e10576068494789428577013c0fd840102020334a7085e7116a37fc2a9874708ee1da449681a1251e02b469d894711620b0433741a1809e53842a99288811f2ebc5d68a97149a2e9c045c1e30f65013e15d8765009e1754045867f065e0bfc178927d0c4217a470d82710116023c0d082bb0cfe013c2ea832f05fe1d9417891db24fa18842f4943b07be217c536801505ea1c34a4c843f082d013e027827501160aec33f81a114da0bd420f8227063a0ffca4c82f1011e11cc9b082e488e746e418e441f863a022c15d867f034229b417a8e430eca013c30983b90ba6023c197895507ee107c118800f00320e7486e813d1ca5107e79f804e863b0bc4755404f85e2022c15d81a10eca023c42f862324fa476c310804f062705440efc14d125a29b2027c67f07be0bd4a4c8ab1002e013c5cf831304ce09c49b0831b053e077a189cbf11c862f7418e42f18576022c33f81a105e202dc05886b905d90bc653682bb0116068461e42ed92460bc215dc1a1011e022c1818c6883bf2d347838ba883430bb415d81df03421d94045832f0cfe02e407a80b1016e248c07b8135023e24b418986210bce217c4ba8a3505c6123a189c7650c2a24dc0b442bb811606840ef8313011e45d43b2862123b649f417683df10be25d420f82bd057625ac104854113060b8c2398939147e008c247ca5308d60dc2239c3df2706105a20fd175065e11cc00c841e88e745d419782c90a22082c007841f9926105e8d082e585ca2bba189c2ed0116068433f8765011e0cbc30a851f1b4245da176c1df011e188c923917680f701ec3bb42e597522ca414a8a3083430b940478ce70116077c9de83ff136e06841768ae523ee099c18982e485db155c179908102a20dda172c41f011e022c17281df082e3b0c48582ec883f105c05b82e503be49f405c808f04e2082c2a091ab091d105e047808b082e242c623441781fa0f7c17281df01164c8453682f32932390c93e808f16d611c49af9415132a4e148fd84351a7a105c1d483ab0a2a005c118441791fe505423993bf1cbe2e6a0efc27503be0c4e1ff80fc83bf022c0ef84cb0b9a105c2e98c8515fa19043b2892b07721754047841f0c8217541898311104e0caa265c5d30b9a321419786110c2e18641c9944112aa15641794417882e077c2ea808f083f107c247cab3277d107e07e85d30116173464285d5011e0cbc30d861307261e548af8e30882f077c2e9808b0b9a32142ea808f065e09b490480fd14da31ec30d82f31c1205a45728d2715b9077e2e9808b0b9a321419782e5082e255c32481de882f022c172876505c6174c2e68c85011e0cbc63d839312aa1594105800f08d60dca172c08f0605068617182e51a5d023e04781a1082e09d412493bc882f022c04782f7082e107c12384ea883f022c04782f7082e068426580b70162248c99082f5043e526420f892c882f023c124808b011e0bdc23881a1016e02e402582e72176132c05884170c4649f41ef80f701ea3b2c9b094831caa3c04247844e899709d40d0441784e206860d085d50116023c17b832f01fa31ec30d86191ab6105c85d82e707262554139856526c203f41ef8e4308e2117c6de844f1c62123e251848e89331d5c8cc448f962e1d5c61d91930996297220bc1a101fa022c04782f707fe11c48ff8221043e10844aa41a18116023c17b84710932117c0d0848f1b7a081c311936107be30ec20b812b089e128c8c98be317c2297432a88d30e424b82265d1991549105e045808f05ee11c422882070342188c9b083df1de6037c2fd86dd0ec218844b580ad0c5636e42e4828709f621f444288390f1a20340308ced082e3fba24cc1a10116023c17b848f1b7a188c5368e4307be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc5d749af809e26cc5798a2915be2ba4234940715d50bfe088806507f609c413385fb08d2070463082fe930327b414d8b1a926f276c58185c51ac104463568111126e01943b4862521ee44840568469156a3f347e38e811faa273c4fa8a64926f01943b485fb1a76189487b91210a3602b48a08b028d5b01942fd8237292a1ab41fd8cb119c645dc0088025075a3412356c237022301946fc876917621892032c11100ca092c54986ad07be254a356ca1304ea285a2a8c38b18d9019608880650eca105e02782f1a84e188206ec01901ba2c32172c44103650b1618a8c9482230194088832f297a0cec33f814d058a0b9430a861113690b960328111065e52f433f833b029a0b1430a861105e23f12162c7650a3e11ea088c0650b1a013c08889af183d0446032858d05ca0444162826d22361a02162c11100ca16341728587009e17ec35685eb0bda185416082c5082e28ac750806b0aa11ab6032858d0d46044417285870b021d9402785fb0c4a08941ef86ad0aa2347c515806b126d044603282e50eca1a8c4c086190c2213644ab826d04ee04424c0c2e50bf609c41328e1c8d5b338c13882650d5a2602162ccb119c609c48af82650a5a273c4c08c5305660b12178cfc71faa17ec13282f085cb01944dc8fc514460b94134911a85cb163402782e50581288e134911b144526e6032858d0eca013c3518fc5136a185428f816918d634b48bb8a8504f126d62c6804f254e0ffa4d7ca750662349460a82c1071235d42a849ad9fce3f943748fe0902b054c59e4681809e0ffa178c81505e10196027806504962a4c5648b31142638642028471258e42043408b33135a03a471a49ad80ca092c5498987809e26ca340c04f013e1a044d789b9130e26b44da4ac980ca28861258a9315bd0196032804f0ace186451089cf0baa191a511c04f253920567e388151d01288613a8064942f2a4c1258a209303393c11c8ed48853026c4c04065809e01941258a930c460f7c2148405258e0ffa47bc27d083d15468d089b488532cc46fd4065959208dc027856700ca285c2389081144610141d9826508a217ec70e88f7227e38a421480e9078a39ac73b85511d392b2603282652236285c02785fb07fe3872511c9cf11ef280447b89e2942f09c403246ad9962371c162468194462b2450b93d0858b39dc11c8f5880cb013c16282790a6e313c1ef861d0c2a11c48408405258e01942dc93a126ce1a041ac40658ace013c2fd8b0307fe33bc6aa8647227e10a47078ef100ca380a323c98f1402275c6df8a02885344fc0748e0e858b013c627861d0c2a11c4840864719a6160c1028267080a0b146518471210217ec70484db085202cc58e86ad167b03648ea46ad8046258409c86ac8853013c2fd88dd209a2cf482042c5809e1014238809107920f1405e891f23aa366c0118961027210a416286ac8c8f313c02785fb0c8e101496383ff13b60f14581cfc71d023f545818fca8c8f11c484085670c8d313e7188237189e3562718c56708e242046278647809e191a707ce9b1c9e383c74f48f791ee4df259ecc531679382660f8d8b1c12305240ac3891f990a9e71488151d363ddc1538fa2902b33b46f688090b4622047d488151f5938a67278ef11db600ac6de4e1d9f8e3f5476e8dc71f1526b67a689ac9c1300ac59e42a781d20a9a59ecb3d22f1380e77e93b31de91e662a687988043415c0108e9a9bff0b348144ded805e45e26e3c02f1b7b168c8bc4647a8ee2dec5d68a4d0c8e2ea2593d10706a9288602785fb14422c9c4d94dab83ae3982593cdab164e03ac74d92731cd52c9e7278ef100562c9c76a4dab9d4a03ac77d4b278a9a3bec5938ef09443288483390531ef649cc77b4da18272067c02a80229b3f00ac92b4425884a330a6cdc1dd0e6e4aba088cfc71a4a3a047af8fcd1dba3e2c19e8453072600ac02291871f9e04447db4d9394ae42dc5194d7b8cc219a42904d4d817602cc4ac42c1858235326bac06b144535867ea8fc705e30bc47c548b18bda22c26acd0471eea3a647e29041209a0114077948a8f572b3c56d8a7715ea1eac5774d05a76634126a6d3eb1361288e14d8a2295930a6c5644d3d80ae2562696c03522ed346609c893a9a0b3f2c7bc82391d3d339e2f6897099c73a9c7bf82391fa932c67e38e9b04723dda172caef13662afc514806b05c9328e19681dd0e6e367c1c9831a85ff0bfc82041878032061a64ac5b70db503ee0fd80fa8abf52642af4c83809e10124e7d187139e3f3263dc3970a41157e84083711962157c17942938bee036c1494c718ab23e92634c5312379061e00b818700a5316e64282ee80e300ac0384c53805600c472d4c519df6393c11e8ed4988f14dc8da4c3d83da4842329c65310dd30de2a68c40984b2c341644c1d899235ec2274bffa06a40c41be903897e3110c27b436586ca2ea25cdc4d9064d2dae37d86f113290f669d083d88d53073c35449d3825e274a5a4c3f709392c5e39f8d74947314348f04a2d85924edc23d4295945a0a8c14a8a38961b046c5ff4aff8bd2159255cc7430e6a1aea4e9c9d315710ea653983a895fb22d47e94ad392062b4a56ecf2120460b347df4a0f88d62d6a08fc11f0236387416248b5916a283c578856f15e52b6653983ae95633c5c7eb82cd1f6d1c165a4870526b5) (ReplayFast.packedGroup 6 0x9d42e787a7166a0bf419785d7190a135c5b5879504d229b4721919b0a86090c6128d188f4f175c3ca80cf18ba09bc5de848f258e4e5c658479584e61e5476382490f2b02ac5048d7510c202ac14f8d7508de0d6c50b80ab1aea2a1427a84ed09e6240413a853d03621ef49e184690f2a19b46f289bd132e26244e3814708ba212442187a711424b944869325143124061ad8a17015635d4542827509da37944de899713122f0c4b981ed08d2271c3398147223a1174074884913521e9c4804a179aea339c6cd82430ec6173c2eb895b09da1acc50b4d9b815635d45428ce714621d8c12180ad05fa14662e785d7065e32145b5851899cf101c1e283cd150a173c59a8d75040a09a413a85d719ce090c3b1832f190a36ac4ca82f50d9213d418b4d59a3ee3562542cd75150a02ac4398d9508da360629e8ce2950b02ac6ba8d81053e2a146cad38b01ae036c1b94d81815635d46c084069b07230491988d89b034b1c10c829f243a11b417e4d75815635a62068a089ac34c1c80d4d5998ba526428693649a831ae469dc2490b2d347e4ca82fc89f7068c6d043ff89f60ffa68cd357089d0c769b3809b0639341607a92f2886f10dc32646fb8de21bec23a40ab81563b1c12480aa99df423c9b34c319bc61ddc61848d991b20a2a611cf67201e08f47454ac19e6a4214166902c8e0b3174572451989ae285a055c273015505060a08a02815709d4611853d0e0a09a428c87bd110e230456081f9015603e407e84ed217902ae0c489cd1dbe3f647418fe3005e02ac59ed2b308b12b063828c230a7a09a43de88c10b7a2cf456080fc967b308c38282690a7a1ef446085bd139a2b0459e4c23841a069c38285190a7a2dcc3b386a7136d2ef60fd8bbc96e7090c18147058e0a218428c4b1da58e48ac2034b038b8a4492464d1f7274242c2382c27304ea14643b185cf0bae2c741218cef0d661c1437882fd132a02b446480fd2446112461148c98b9e175c642832f0ec61bc427a8b03119211245b94cef84d22c742de8cef01fa273459e4cef848614643b185cf0bae13b427a8a650e22115439e86cf0d9a339c234870b089e05bc1158c248e17145c9e2870a99cf11bc17e4b1d8a32175c134846f1639338e1348b1c9963095c13780fd03960c0c2eb8403258e17dc5b486cd0c72341c8584ca3843a0a245aa451984d2146264ac13b1a3131fe0598c6d8176008a28cc2750a3131aea1c88dd02260454699461f96520a745ef451984e6187c721851901fa16f420191f715830f7c5604c61a3ee033c24743d580a60ba41ea4c5da3ee5264460934505151f0601c93590f81314e1219156986f3fb48078e8b186e3d9a627c6b70ed52cf61ff8b3c935304c44d44c299fc63a0c7ec8c371ec130966428b6c984727345b9c4e3152d187e1398b730c3d2ec6263897a96e710348fb90b51fbe13ec4f6461f939a187a3c0c7811ac92db69e3918502260bd259ed0e11fc63a0c7c68fd900fe14a42734b37a6b6369417e4b33851607440eb8c7e964f07440e481aa963b0c0c17e820504860afea5c82be8f830a34460828b0e7e1ce446c81170f812c3604a93a2857f230414581d7057e236243ac5df10e926d629789b48bf317e40b44b0b81aa2dca464c8c9027606ca581c4d9166a05a2342c47f0d092b2654c90b91755187e5d590b91b7111563988454845706cc86090bd02764c54115861e95832eac54b8d8116351a161b586849527177c2ee8ac0950b11b418145f985f617e253ac55509ad29962eb89250e2128ae96890c5144719249574a178bae285a18bc135062e3092510c92305e9285e3888739185126e66e78c3c936b01fc32c49af80324e3a4b9ceaf20ea0e2c8444937a8be4c7a488c5df0c1920d636784da9033048459b47d7a1da25ca055d355015602047d747438e6e1cfc3a18cda823f047c16346c18b5a0f2441a431581360c5413145b58b6a45022e1cb270b850e1675e8b0b21360e1485144a187ee12820edc1d103b63502202c76112221012356c3ef15dd196e7e28e9901d23bba323c9250e1d13ee61180ed01de39421ffcedf1fbe03ac74142c1a55a13ea0b7c11708f504461b883730a2a1f5a032c16f0222019402783ff0baa092c1608a1300422ccc1fd855f15262cc456b8af5136628a40748d6887ff09d40b7c11100ca1da40b7846d0582284c01083fb156a1882160c111144105be088824b00ca05bc3b491db009e0ffc598416f8222092c032876923b6013c0b783df07f60b0432340218042196c360464793da51dc5d68819174505be3118111822205bc2c686110c32159c0278d1104ea273c323416f80ca11bc088861900ca1844027816f05fe34444e7846913f2280c5009245131d0bfe4e789ec82df044430c80650ed218449eb804f04de446c1ff816f1d010446088846f00c90a9e035816282df276ca3b411185fe044430a806507f61ab43b4804f0bf626bc102816f098611a40fc92d50382339c49b89811b0623241328329054e11246ca81d30f4523268608b6d217a37520b7c0650d5a04441fd89af0b060bfc30a87690bf605bc23484ed0382317449b8d8318c2099415388c90dba35ec27d859b10fa37b48738f771c563e8a464c8c91b2905be5268a97175a2d343ab826b025e513c5d287fb21021f7c5bd82d5059e0aac3278655171a)) (q (ReplayFast.packedGroup 6 0x42408e8923125a34cc999849507790af601e80f51d4e0af210bc271007b085c1a8803d29110d4610b804f0155085e9b08216863b42248468f83211641f418e9086858b0e4c16281688697321c78d431d8c061e6210bc217048608dc06f8d410696113c10b8715081e090c1a8878314da03f4103820504f2250c2e28cc121e60c540918d3701a20c721a8cf4101fa0f7c536804f040e0d440fd8469177a124c7594351809e468430f8aa517c62134915893108462f5a1a5c34b042e090c11b80df1a810d2e12180fd09da013c20192c71141085e1398e43042e1e8c75e4217a6c229b472180fd0486085c0fd846f09da03e417e844f0196033475d82050046048c17a42179c8603f4121823701be0e14195820704ca0c1410b844f0696231c5348c6506a211ac17b81b517ba1f546b78c9b1b1e1ce4216856d003a00641d783730766368c459435181be11c497b845f146227d42cc8e8e8697090c1329091057b0f7c0278848842f090c1c2832b040e03f402782170d4e1adc15e414b96fa293c0a58a42857b0af49cf83c515590af602784c9273e2ab41e38dfa842f10bc2518243070a0994848832b060a081c07e83df14da08dc02780df05fa13c423882d70e060d2c228846323fe169c0b482bd0a42176c1e58af7015a166c01f88c70dc230bc10b8c6506ae0a1c4028a4b10723c4c39d8f94842f013c06f84e91b8a0d4416588051cd2437c2a682168dc33e3c5258ee0870b03f41ef824304ca0c948488d1908d60bdc35386b701e20e14227840f23422e145c98bcf0dc22d7a1c2c6dd01fa0f7c02780df0df24e7c1e58385118e291a1c2c04f01be0e145d94d19864a29b4721824305fa3b0c75d8d189d870bf407e804f08e24e7c1a5846307961be275ec1f7163d0c7699983dd0aca0c7275dc73705ce46c45ee4eb3853e2eca2bed1610af93ac639887390e1d3abe841920a9d5b1b3c3b1870e9d5714b42734ea992621a821bbc5a706ed0de68ff931506f126ae0c289ab094101de03b89529d4f090c133828a892f0f1c24b4b0387ba125e04c84970e9d27667908b031cb1251e2d185c689d3251c74d84e913b10e16647898b005a0e12540caa7053a2a02752c04f0b2d0e6640883989d47015c0114e9f81320eb274ec6af0b2d125e24b83ae9d37240c54d4e7b8e86119a73ccd951191066e3978737033649fa724cc651c92428c29590a09c93149429390a49a833a0c7b080451fb23a0c6a18fe299ab408476482391f11321e790838b1cb130be74a8d432045171e29585c7220e440a5dbcb6519aa2d7a278c4f10ed527664ec8bb6948f0e145238a971c922e9a5bac72f0e6e49fc225870e947f350422c4795809e1e523bcc52f0ef1124e0e584928f2b0f7c8ae88968927390c3ca43d7805a0f5a1c2cc2f070a14ac24943d787ae262c51f8c2e892730bc4c589e107ad04860908492963f013c58f80fc892702642498c8692334c7448c4b0f961e0a745ba4e778ade373a58fd48501f112ce0ca84b293b32a6c58f85df13b139ae49680f8824b075c0928b0a9cc307740b74e5f897a06ca72ac109281210b21eac92307aa0bd2729c0350415394611e90228933464c5af8aa517c2126452e4e4fa5ea2972723c219258d27d64fa82ca9c6b0a142a789f69c6318a424d4b11a3f22c441464e29847a3da270ece4d047a3b4a508ca1126850e461c889fc9c3743344eb4a11854a28425f5c4cd09a2134c5f54e198baa2c02707d17d065538262558a029c0737dc46e4d0194be0a944c7463792c234020abc5290c6d025e75882391f09024e13180970126055a6f4cde913f937ee0b4856507ed37e69b68b5e9bef04e41194d9989923664784447988f24b025a0c239168103fe0e980fe8c6f00ac31b4251847609424f9c76313e50c562dc8314884b12f4212424f8e42093a69bc72f1a6d282e3208a0a9bdb003c780400b865a002a56ad33915a92d063018b4095732ae46fb40ff838a03fa31bc54d0c6d322e0138c8a979302445e447a5867e1e926eac75f1c3517462e886228aa300ac2a84da192c206c26cdc13b0272008a4dacf292092065477743d99f8e3b747c58e811fae26d47e6429387b20a4a425c763096e212a6bac2192101094e10c828a846708340d3825280a7014c1194d419c8e20123a1c72f0e8511e601784789a470bec1794ce794020a945f24ce384420bca658cb61054a275a62ec53b184b00ec5d841db8392076a5e2c17701392f0e50182a517cd22ce7cb88b320092daea62832a960708f478644238bea108a580d36101552a163b1892513e526ee4dd9395160124ee10d893a94fb111c0554a6780264e3428b938e943313cc3b54a1793da0a945d546bfa58e1afa4dbcb0b07b5060e0c184a09353095c46c46bf96061afa4b9cee1032a3fc2480d001275e3a52055cd4101551e563ba8d228a330cb45e240ab84e614646f280aa8db71d8c27b45198f2a299c28c86b91a761462042c08506e6324c28b86db08be126a28cc2750a3211bc3ca826918c222861ef8849a342187a28cc2730a31210e6ac8cce8a3309d4055829f0a321e5429e884309ea0ff407c937f28f9210e0e5876b08e2118c4db47a784d2356228cc27306061e9c3ca8843015a09a417e82750b9e175c6428a6d1c86466c121851905ea1d8c53e48438bae338a3d3c2730606) (ReplayFast.packedGroup 6 0x270458c4b05a09e4124374904c92b308f48748d648df7095c144873f040a25622e5ca2105ea02dc53645398a72172c37d4ad1859601147af4ab78ed247aa557cf6f1eae3b4c2bd8f62955b3eec78d82cd1fed206e6e58aee8b6f02bc181436790360d9a112c5b71ea208941fb82c51b6526c68ba853713612a3620e84b5263922be94688ae94d31d5c150924c94cb01bc0f6875b0ae63cf45034a3fa6c2074a4f9c245199526c62cb91bd00c921ee35c91be8f0f40ac9b087871f863a5c43d903d047e09d4776802701d240cc1c585291362090c7b989f315a126c6055804f136121ee3c382751dda3a5c7e180e9049245d481980ab009e186481d838913d91e1e74b878710f640f4124917520660dfc532487b8f0e3a5c1c58a3e8f0f3a5c81f8a8d142a40f42928a69206645d467a82371f863dcc301854d008a107c6e1827d10f63e7c3c382671c0a3bb2534d03f151a285481e8e97005629a2546ce97207e40bc1388eed151a40f4124826522ea3e7c7e1903300fe03a47554a8d9f8640fc292902f04e23bb474b8f27005203a4509860320662b4467a8f7294fb09248bb4a6994263f0a532d037149f14dc1249470947f4d848194a138716180c292855109fe170a4f9c5fb01550dde66d8376939740847498a3f1ffd25ee80d8e8f147e3fea202c0ef13fd06be0d784050172208c0ba832902962ea44f6883312f62eaa202c0b9104619c40ba814b14261014206497ba4fa3b2a0d7c1af12bd25d60408d6b24f649aa4afc32910464a4a494c0b901f91b2e3659248905f19fc6a690c1067520b61ef8897105e2b22411c14b0baa171c2068ac90ce20ca42ea80ab208d171e0a585c68ce319c422287e986524a4a323ceb11ab913163af85850b16191a0bac3290a6a4a4c3578175035f131c224897a82eb131c0a584c5016602ec299858f06521fa4224946902ea06ba3f4c1c918951c9e7509053105a417a29ac14b0a6a171e0fb80b9163d14d629a82050652208c2e3814b098a1b26564840d208d14d63648275098a3a7429a45c59fda404478e90030062383229ac6c906523ac405c84c50e4e14d41f0853719960a3229ac6c906521c540d29135017214d4262814b0dba25d42068ac922721712393c2670d93462c5d84535a3da14d46124671a7f63172262c5d50ec20ca426284c718c513162628d2d1761169e89c8278898b169c22684c48b4f17541948bb912be462a262d18b03a70924393417583a205d44e5414b898a074c0a59132842f085ca4c806486df01ac4d943178b4e2d320a5c31703a6052c3b184c5065225ec389927d18c614cc7294317829613144bd9223062e074c0a584f50ec61314364867106522adc05d81af0e262f240e889610d960f741b78d7a8d93074c2629132862f488c203814b098a1fa2115c2fd12920c0a0e9c329098a052c13a81b2836338fc1ab41779faa3b745578fc68297052c13a8329098a293a0a5c329098a293c9118329098a13d45348763029629f42248a65001e06c40ba8177217a43044e5824b2795052e09d9223088e175419484c509ea06c40ba817703a642f486081270ec63a8c234844913e629943648317125208ac14f814a94fb00e46d04a698652131422385c7149f112438a49b98ade26e24b1c963218126be9aa927b1a910ed61da912e8c23144428689af2719172e3b085330de2172c3088b4f18f50e1e30083870b850d0e0da931d25b107561a181d494970fec87b4a47854a0fc44a14a438d7246f2201cc83080523d61528e7711e9281e151833893eb051c97249e783da279a4d5c1471659250e0f5806b0eae509490748b3834a31aa07fc0f501fe34ca450c7fb225d213e0fa8e168ddf1d44377479d8e621e72424c04f162920d62988b5528911e660b482e709b51c9e12280648e0728e4a2446f989da320c9cf46e1859a38921f5cbab13da0fac5d145c78baa02aa092c1d1024915b67398cd4812f025c11f823b1cd90de67fb8e950716408a057c56d015e013c53e40af815e1ae42e380fd0172171c057856d01fa09c41bc827108de013c75788268297052c15eca4d057a2eaa2e3c5c7015e15b41ef846b024e013c8d08bcf17be297435bc75b0379171e23780ae89431cbc9c040af8ada2854057442983f62dba1bcc4430e2902be2b6804f14fa02bc2b686e10486081c7a09185278e0de42148b750d6d10a613c842902323d045368e4305fa4c542508da309310de613c93c70852461408c8de318ea29b47218bef177a0bf401d89ab262a0de42e3829f011d1b860578a6d1c8615b4370824305fa2db42218eba8dc30e745cf80cb1b351ade5b682fc8c5318a417e86a7962e0bd2057c56d017202bc12186a70066012c62446a797e20bf43978b6c815f15b401980f501ee31ac07f8135015e35c22e3c7630c8d17167f6900320263c7480885a10b8d169e5a38b5916b62cec582456d849200f22adc1fb01a20ff4080453b8e4e213a278c75f1d6220d460944e996a62a349bd8b5089972a9c1f68aa4892b2d7c1f68b60892714ec05544238ab6281a1c2c29d165d0af63ad84ca842f11a49e6403d857a085c01e8035048608dc103826721ba037c6a0909114120d460278bb2857b00f410390cf042e090c11b80df1a8200f407a8ea7016203dc01a8243057a0ff4276846908de13cc22782fd015a))) (q (q (ReplayFast.packedGroup 6 0x21602a808492f304ac59b46ed85ce1bb247ec73f1a6d234e2998a0a91830cc465145c38a5a170a368c32d12f105fe368817e9163214c9eb47d7860231aa063c7d7018d005600a93d891331b34a39487b94f2008a1a8c351130121ae2c685d50a161acc9414853947e189a421d27d0ec21c34330896a905f08f470e8f571b8e3d8a3e0c4030c451e6e2f58711809e0fd2365c7530e9a2efa32fc0af05f1067e3a1819e8c0f288417e45d7819e0a4229ace190baa2eac2eb85cf0c160a8c5d982a515be27b429a80cf149a24d428b82732096181c91a8ba91af62a12305c2731f8914d629a85d51756175c2e78bb3054a0cc44f680cf126a145c41a85f704ea123a29ac535152e079c2b385d5175616f43058cb91635182e29a8a9703ce159c2ea8bab0b9e16f4198860b0bb6177441a8ba30ab24b1a302cbaf094a2e9a2ccc0cf1269148e74880eb201d076e37a86ff03b513ee3ad875117cd04ce0168355101e1e6c23c8009026510163028404867f0f1437c42cb89f63d549b08f43067e3994165865f1e210b2e7328523059608e47924523a6c23d0c27d8f551cca164c7a985991e590b2e9b08f4309f63d5473280450a4614b41658f2501d2099c7684593808a00ac2968459071608f42a6880524ae0b2c15c8c4121be17fc0f5930d1ac9148e36593611e86399427d8f551e4a02b47a9852309f63d5473293611e863c940568f5304923cb2291c5371e223c54792827d04724d847a1833f167e164c14685570a462af2365ce6509f63d549b08f43067e197e79280ad1ea618a629b89f289f70cfc9b080ab1e5911361c585290c510cfe2fd8e65089a3d54792833f1da2009c07484fb1ea6188c29291f31e8e02b47a18e87173a3d2227dc44d1eaa3c9419f8ed11cca03a49b08f430a5a13ec79685990c530b2c00284e68b330dfc5278f4689f74d840e985371e4a399411c8f1114863cb2159c52d05650cfe65f844d1eaa0cfc7a485a11e4a39942fd8f43005614b4888826710fa170c78a90e710220dfc5848f47195a0ecca4c8f10867f32fc2268f55067e3d4c7328f25015a3d0a19fc091089a3d5473285fb197614dc8f68f4303a6099c19f8f4f0c3a13ec2ab83c50e0a165443586a500c913ee8f6844d1eaa3d0c73285fb04ce3c542d1852d00563d1c1bf85c2889b3c9422682371cca08e411f8f111ea63cb42ac887a889b113413a8ed0889b39942fd8f2501d21134788804509f628fc7a982690a9a214c78a452386fe3d1a226c44d09f7399479280e9130d11361218f2c82830504501444b8a5208fc9c990eb25410cfe296833f0056170c2d182671e290cfe1c48e64857f1da447e42338a62449c2c78a7526fd069651f843f04e628220cfc95b08e1050614d8b2e822f16647e8407ba096410482680ad1d31014e03d81170486081c029826704ea09c401981a502823a9c8fb87c1057e23041469213033e074422590c30cbe44dc6018628839b20146548806834b01ec08b8243142a099c138809f1ec23a0c0d293c7039a0b5c51541cd839a3f8a0d2c07b022e09c47418a1504863ee40d282fd04e23f8c7b0809f05ae07366b281cd0f85069650a82711fc601ec1218f610a9a09d47f282671f1a08dc34682331fce18bc46e83010066069405984fb1fc23f6c4b3833f0aee2262119c44d1851045e08b82711f8907364068459088e45920d1c5f10d95067e0d181a5006637dc94088d8822f014c0a088dd0066099c6fb813911b101ee8f7805304ea09c403d88dd034a1c5417c8b0513763f1203dce0300f502b60158a1280f701ec16b8e530a4645d48c5805304ce02b439f828d02823a047e98f5f16623f1c6b2802b0f8620341aa40ad9a9a2db203dce03060619fc34691752316014c133827100662db40d281a32502218446c8141081a2b246118c3680b3092c421829e80a7014c29b8a3f1ca5014e46e80b30346067c03d805904ea0c04019932105da02b48ba8e5300ca143402940ad80f623746fb824a80f709d450a93210c46016401988dd016637dc51082fd05f211bc58a932e80b309d40568a1524fa045c2fd826704e20c040199185016628ac11984fb255e22c402c807b046e111c5188f611fb23f8c6cf8e82815b045c22391850466019202cc11704ce09d4138830100662854311927d264246140598a2b0466366c27d92af12460164164807b1616145c28882f7080602b42798e608283073438883e1022e26f4133827504e20c040198449086a26248c29293016628ac27d814105ee4e144cb89c70ce6234a388c1cd022e099c13a8271230a06bc0d28a2b046620bca418715160a0502314d18505fa044c35341cd88860f8413a8271060200cc46e81a30166111c31481cd0046112494984fb02822c14124822b08de32644e64629888e099c059819f07c2081c13a80330e22090c1248b070272075c21a8b0b229618a2583c301006613ec43989cc8e2309c413a81af02821124582430188860c04224873d0e6a0cc41388711160e34a40a082751b5236d43748db0960f09c4133844701be2c646948c1f160e069a58cca15162f09c46b643018e8e1cd418082750c410c0651f81a7041a0cbc223830100c927ae0d38331137a2c5c13e8d1b19fa345c301829b13d52c5e1978331137e069c4e082ab1822359c6b185250c06107a4e0c32d0662) (ReplayFast.packedGroup 6 0x14b402281ff1a8e00ac19e82651f3244643e485a319be36f46a48d85060a1b1413f82110e9a0414446886f0c6618ac1648fbe800f009411b917522fe08f422c8805101e439c3c7800713b24f2c8f78f6f0712129470e8de104ca07947ab8aaf105e018434791190f92337c2ff80e7052e4702003c025047a001c2528ed2800f0e641c48025046e45d48bf8459101e1e3c3c48805071608f46f082731ede001c03480491eba0794086805f0e8a44342d28f56800f07940158009000e029409480708733009411b917522fe1164407878f100a08f42a08e531c3a10cc7b4810d1bc20796015833d04ca3d5c6c2805d26dd04ce0ca813280bf38a480a4025804a135c74940259d2208dc1cc8e95267600d470e802523de27648ba8e850a5233b4402880f1012439c3c788811bc2099473a857b0f9236f466f936f1a92017c0f281950d8a46040608792873308dc74891751d0a112c00980351c3a135c74983990c5618bc3168e7f1d1a0b2418287c91cea1d146f044d784e637821ccce91089600d470e82371cd245d4742833d0a9a33b41cc88048897112c72684a584e23782225c2371cd23a44105853d1d2645d4742833d0a9a33b4402844b073315dc1cc444b846e082c29e8e9322ea3a14676880508963a343178e7f1bc2443413283050f9239d2225ce911cd215340ea83999cea09946f043899d2a39447b84251843a33ea119c2430c22082a055c4d901563972076d0e721be0942055c0ab06fe0e2c7988f39149e3ca2055c0ab1e763c6407680ad1e7103b629b8f1901563cec1198ecf01d203b4787824514863ca2119c03514fa3ca2076c045137502ae78c8e5d01563ce411f80ed08963cbc1cc80df089a1d1a076c0ed071610fc79740ab834e03b40558f350c320e2411993611e5e0dfc79886f90d461ad41e584d717350e260558f350c3214c429a85d91e320e642d783508157112c1c4804f01550e2622583890731112e21f80eda6c23cbc055804f01da186479c8399071639721cccf1913da09d476780e91cb903b61cc80ab0ed2013c78c8f3524b60e240e489ed06a203b49548ece873302ac0278f1907323cd41c483f513da03b41a892e31d9d0e6605585fb1e5e3c6430c84031e720ecc1cc8f31089639721ccc0ab08060ecc30c8f390baa17ec7978f371e320f147998e5d071611642a88ba9175e201427f84a507310e261c48f2e8e8f09d4767438987123972055c0ab1e511cf613491f68e6b04bc7944253819e0954129471784aa0a3c39c82608e1f09546c146e583d64fa49724647864a3ab218cc25506320744457431f8a9a2562130c25504c20c7c0be8205004615f610d88d88af3368c83f44f18e5e2642241c87306a10f86807854b1ff10cc67f8852d20390cbe0d380af04950cb62f691128603212420642ad9a2a1b9a0e5c3410102120a0d3d361039634940e581a7055a153460f832f181608f49a78c4083970ab42b387470e6a072c04f826718aa09d43108271060230cc4f54301839609c41568301034e08ec60f832f01be0bf434684c518310c0658b81cb83960cbc17e8331065a0c049b382ad034e08ec2a68c1f0a521a341348c41188630ac3018987249615e2180c30103970ab42b381a7041a0cc4125806503960f82180c2ad183e0cc41808c0507160d42180c1a704fa13c4139830089e31d1c39a82ad0ace18840d3827d0a9a307c294833d065a0cbc19881cb137a27044df82ab09e22fdc6218c111bde1f3a278c7470e6a0ab42b38621183e069c545838b01d231544f54301983e0ab42948567034e09e405585fb1866107c60c42ad855a36b41808d6c855b307c0d3820d09e20ab42be830104e2072c139826500ca0c0419889bd1312317c64b8cff1b1604bc2bd457d89e23494180c2491ba10ab627882ad142a3492156c3010396364460f833d065e0cc429b8273142a457c13281d3137e26f462f8d8b034e354c67f8c15055a322a278cc1f09e200bc6a281a7065a09cc1328e3b1a2e14b471587cd21ce1e3443e935526823522278c27118ed13a629487ac898b011401585290a9a0e2c2be406d846e01b201ec6b90dca00f417b84c5098210fc619865f1ad113165808714807b38642628647098a11bc17b875f0e2a1c3c4d3929308861cf4274803d09e22b242068ac08dcb175432346df9dd203ac8084659a676004c27245e59ca609e22a3c0e901de3c2a0a4c249029101b6a3b806d00de263a15bc38b01050a0611e8716808314ac31780290cb21bdc50286e50dbe20140208806818b02441e280bd080612e41d5408380621962020c6170092078c08186e102d60adc317810b040600c419e80c5061a168c43780410f6e151c97f40418082020c3b640c58cea0514085820300620cf43f787f10fda1f9445281c31112362405480c50a8e17f42ce82810bc922de0b5932b11722c4c45b8d850082070a050c38b047a495a006c0a100b600324ddc23929151ede3db88ab01511de66f08d408cb31de400d44e784924a2226cd3611e5d0f9e1f392e8820f148449284d90e25010e03f852d0cb20cf42d1818f0316009c46185c3114e139c3a6880501c2439c66f85df0c1e22540e18107008636124cbc0171bd922ce18088b2930f14b4888498183da281a44cc7631131096e3b48a4a81ab03549f241818302096a249c5d30925)) (q (ReplayFast.packedGroup 6 0x3e613880fc8017007c00480150d1a22d42cb904b00120d1c07481fb019e09c407c400981d200543468009001604c496391f7121609a48ed41318bda100c8f59121219646f41c0400b8016002400a804f28421d8439681f50542280ca0289a12326228c2518de90ff6330c6638845081e27e4987898e8017002402789b312a61ab456f4009802a1a340748009281a4b1c634825a80134d84027800b001200543468111000e5264430802082230c0c4d8401f97fa0052005c04f01d21da42f680150d1a26cc0f8811115b6243c12a8af5051a04c457686c3001631c48ed85bd003e2bd2005c0e90bda48bc0eb81c903a209541468769044e002c39b86d303ba2554708400b844e10ac175800a82630a3436c8d6f06b20bac68141118222159c02789b303e2005423489a515d5044602789b301d207c43b480150d1a476c2de85d515ea1b1400fc2bb1f65005607480150ace007c09883470bda1d942c38581044a26cc56f81f1053619fc1dc81e50a3e0fdc5748adb15da134c06183e502e628a4035811108da2bac0a387b5071d044600a801f02620d1c1128adf136603a414d81e515d20f942c385810eca17b41dc83f715da04442018aef254e16f46d7429b822208943a88131136607c400a801f068e16042c380e90bda2c44126825904aa342c56d83f715da48a413fc7eb0fee0cd2112c111002a007c09883470b02161c07485ed05421d441128b11049a096412a8d0b13d20fdc4fd92290fd61fdc19a81ed131d089609882a1068e007c00a80e90bda03940f2919f13ee27b423589f906ba11bc03683f508063afa0f2c1a70b0e16043b285ed07720fdc33f91f711921ae411241118262044450182a115e904c6027811104fe03a40678b9f03ca13ec1868297054e0d24074813105350d262fb8896854f079c1538cf2861b11bc00f429b8222013c07480cf173e13ec07e8bbd07be213c14b829b24090a9e436880106690a6e14b81e5095609fa0f2c1e514ed0a5e4678aee84ff2f9c1518af482230054088804f167e069c0888015003e03a4906922b04b2156429b8b548223007c00a80e9068e17b42c3858112ba342c68982591621007e57980151d4a044200ac01515e6007c088c2a11401007e00a8af3009e0a8c5f24015802a007c0a0846f022107961518aa6828323a40744111803e013c07481110162050439c85f7290e100c44b929f1e06127c13885788223007c08880e9019e013c07e80f907be078427d917b119d0506074813184ce4832088c46f003e03a40678b9f277d007e074801f15ea0d1c2f6913d06920f7c2de85d30b9a342c088813108062bbc8fb92c704da095c1378daf15da397c1fb82291b3504c600f834701d217b489e83df1366503457480c303e22b7c2368a29054e2baa088c01f15ea0d1c07485ed227a0f7c1a485cd0ba6342c35e85bd14ee469c2378aee803f0d1c07485ed227a0f7c1508a03131e07b400491670ff61ffc3d08869135649644fc846d2841005600a801f0ec21754310401f802a04441a380e9241a0934067875f121e2e7c00f8af1145229dc56d875b03c605ac19a87f70fd60c3418386bd07722b5c1558ace803f03a448780cf173e483409882a3154e2e540d3816b0546297c074920d049a2d845b486bd0d9a0c345ec87f10f62007c23788ce82630994559401581d217b400a811197ca0a8c579401581d217c42fa8c9f1c3203a42fa85f10bee17b439c8015068e128c08880772326233a088c4ed228903a6088829704fe04c40f28a1101d20d3c2e38a8104d6050214bc13101d204441a781e50eae2844234861f028206ec2e38a80837704bca1591a103760f7c8728196826304c4088838517cd04c608881310c3e5014540882d234104c608880e9069e07940f6846904fe19cc098814084ff2f4414e8b2483cb0444a2c4141a92e2d82088c04f133a09fc70d81ed009e079408885bd0baa2b1c0a04111809e044407482bf0c4646e41c8427f947e044211dc5d5264204a20f2c0e90ced04a60d385d50ec23bfc31040e981d204a4027829b03ca04a402780e9053604441a8898f25fa46844fb83df12f9079623789fc825328440f285c701d20a7452f846b17a22d8455381290473051c3ae942a83cb03a414e81e5042311ac5e841e581d20a745088a5f17ce4bb43fd87a10252297c26e94e5104e049c05c8b7881d304440748a3303da2cac3ad8351066a1ffc4348851025311bc30f41118d0232f2074c35101d2013c4e283df07ca450c2f58b2281d3013c4e281f10b1a46841c8940d14662c8c03580c302c611b459240a5834e0e5c17d824a812f1bfc7414071834e38b41e28061080616d4232846309e61d3a030c3c50221017e24f8da2804b0b5c0da4009854227b2003c007004a0024017805f00c208ec03882730ada180c6de82651ccd01c604b800680c3001c04b800700be39c4004802504e615b4676880521ce38ac1328e7c80bf001c11f8239004a00240748097005e09cc7c48ced101e1e3c9b782651eb500960038237004a08fc11c91751f0d00960038237004a08ec8ba8e6e804b08dc8ba8eb88013001c0048097000e009411d82711c9500961388e568013001c76b823f047209c47c24007800e00242528ee6801337840038f6d004a08dc8ba917f04e6408467688091102203c3c7880521ce) (q (ReplayFast.packedGroup 6 0x9540b38bc30bda1d943bd8679223605a42e9825082cf03a412a81e7009e48c48488be709f6298c39c820d143e04bc3fd87e505b60aa419081671c86027c0cb403d801203a4a0b803d05ba0a5e192829685bb2e5452482bd8eb6511a14dc6630cba166201ec0e90012505c077803d05360aee1528b9485370c9448786cf0bea17c45808dd4807b03a4004941701de27a4192803c8517098400480e916ee2e2c1929417052e05cc4f140e38536038c1458261148a0a9e145826101d20024a0b817313c62e1c3ad816b025e065c04f82ba851705ac14581e3025e0a9c5c487571146065c3fd809f0f420af44f18eb516f50af63ab82bb81d206ec5de8b84854f04bc0f1816b001203a4723821902c20a9c8ff82a90576228c14687fa857704bc0748be5054a1d6c50081970376027c5de8be0854f04bc1538be50d6e2f4a153c1e301d209ac4518bd117821ffc152886913f20f9c848922b179e09a44a2428d8fbe0b3a145c1e702d600240748a4514c2086445187f70fd6058468090912456093412b873f060e0aa42e541618432179c2f6823b0252162464240e381c6079c15081a3055605ac074827b054e0a2c500867519b2228c9968161037e1ffc3fb820d0e461b1c41587eb258e27ec18389f7049a1a1c1df911b051a0f7c85a86bf0da9068e02781a2851705ac15382ab01d209ec06f82bb0ffe1fdc414882b0fd606fc18392d30616093434387210e4647dc16e820d22360a3414586bf03a20a945ec8bc7227642d41df42bb8542228c53042a785561f8c3f087ed0fee0c2c38c833485430aac0b582a081c70aac0b5800901c6142c07781a30543078c097814505420b7c390879e85430aac3f187dd059d068e155816b01d2297c0f38a1f0ff61fdc3f287eb060e0c2c12687212122083416e40e3834e0b5c07480e303460a9c2f682a0854f069c00481a328260a8632f8d008347002407486630cba24c42cc94131a01038e0d382ab05ae05ac18280e9025e0514414803d0346386407186f50cc6197475440e3834e03a4004877b0cbe078c50b82a100d62fec07142a1943e27fa0d1d2d11c32069c004866518ea1d7c07480f12246068c15085850b1625bc3528cf9124a10da150c0e9001219943af80f10ef611ac73c8d9508de111c15e8403112e2ffa01ec0090cca00f214dc16b060a0cac14d8be904c22e2c1558a63025e0514055882925a2513c27d804f1aae038c5014261801203a417b867f24a60984077429b83ce0c14195800901d21d5c19a87fb0fca0a6c5c58e470432298c097826b01562f546f191ff11a21dda14dc68d060a0b5c155940103e90a5e067871684c34adc10c86fb2455096e0a080ee83cb2e144fe8aa517c21c945c940ef81de32c20b9c2a5170d03be077817304b60c9427d832301e6340415281e5285503be07789fe84b7098406b825a84c303a40b9800904ca4ada12dcd0101e604bc12d82a5170e2e540a2816b0556038c414871f289d096e07985051a0227fc0f289e313d22d9c50f417381de05ca0f2c00901d205140a389e31aea27e20b9cd0113fe1d6c00480e901ae03cca2787350fee1fac0b991f7040e285c01d84071ab20dea0b9c00901d2093412a825913d205ac18382a90556278c10c8cd318b503be06b80f31a0203bc39a88dd0cb503be13280d701e63404152812f0a0a002407491f7256e2f1c5c384d3018605140718b95064a13ec077944f11ba1ffc4e781c3081205b45ec8d6f096a0d0a082c6cf04c103be68080d701e604bc00480e901de02ac669832b040a09946c140f3954e0a944d040ef801203a410c80d709f6340407789e3288e2682077ce5b1a0201ac50b40d781de03a4474817301ae101c13291f681df002407480f3043223a4082820d01ae333413889ce81af041407488e902e6002407982190436083406b81af044a079474c904701de3332112c1f9098646b49408c6d036507960d38cb101d21dac204832d23ee095426d8d511741041607488e902e611bc36480f302e603a44748009048a09c4132827323ee10244e7906f13fd03ce004820501d203cc4b081af19a6179c0b985d9258e035c47481051d3241342028407208d041610292c711d209c413287a3051a236419690b50d7e04148328fa71ef63bdc75090690682322a079c0e90012334c102870f0bce005c3e580190586035c4748173196223641328ba104ce0b9206bc17301d200240f2824b19a6179c102870f044a095c3e592d11b36006406b800b19ba1cfc39c943301e6365a112c0e912ca0a2a0f2c173001203a410d8965192a366c6fb85f70b662f1448e90ab040e24c20b9c00901d205cc3bd949d08de1cf4201417381d217b4004817303f2130c0f292d5040a002a0facb7f147907960748173098607e42f680090176002c138928082e703a42f6800902e602ec005826723ee47e46ac840303ae13c44294173a6c203a4474800900ca083410c817323ee100c4e78ccc82e703a400480650432083447482650cb63332098c2bf0f8101660048205147e03a42f6823b26c2092c10e82190436186c139895504d20d9c02c866e80ef00744d4401f9d822d8200ac3f107c627da005c93b12e1002600a83df0012002c8d08296802b00241a380fd0262099c00a868d00120d1c005801f01d247dc8488077188e2aca098c009068e) (ReplayFast.packedGroup 6 0x34e3fd87e500be03a401e88e91962034c16d820d011607b43ff886901b5034e01e80e905520aac06983230631036e01e80e911d24b1c1f482d88117017c0458145007a03a42378be30eba036c4748bc281b7013c5018d7d175d022e045803c80bf098401e8a4500be2e2c045c32910464a5a02fc7510ffe21a43fd87a104c2017c4f18b7b13ea4c445c0846d1709017e0a0803d811611ac06d808b04c22d1c54880ef00be013c01e84fb25e250aa045c0ef01b6017c027803d09f603a404580f3029a078c0b5810517162e249788b810d8a4e4426886730ffe1fdc0e193370fd64b22082c0ef00be013c01e80db011603cc0a681e309f609fc02f80e900120864848824d01e6013c01e80db01de022c0a6925d0209053627d800901d22a9c5558a9115522a840f68e47114613443398a9f26021fda079c0db00be002407480f3152a094c54840f3811603bc02f800901d203cc10c909104aa2e5c5c8826b169503ce04580ef01b62e245c0826b168d022e07780db00be0024074814d01e6058412a909104322a445c48b4710c6022c5c28a8d1705058600480e9152a2e5c5bb9391043247fc3fd82a90fbe2d2c09782d281e7053407780db00be013c01e84fb001203a407981ed066a2a443fb821923fe1faca0e909081e7053407780db01e6017a0a6c03d020b065c5b240f3801203a49c887ff0fee21a43f5925d049a424410c8b89119a11a45c240ef81b6017c01e800901d228745228a6304324244126825514921ebc92e40db80be013c01e84fb01d2036c50e8a6303ce28f4a2781a30ff629243f28255212208341708a5908d62f2c53040db828a017c027803d09f603a400481ed066a1fec3fb87e50fd603cc06d824d01de50ac5a5925d16c9036e074800900be013c01e84fb03da0cd43fd87e501e648342f880db065609e410385d881b7017c027803d09f607b419a87fb0fca03a48488009043603cc05b80b1125a036c07491f7241a17c48a0809f009e13ec0f683350ff61f94848820d05c21ce406780ef065604140fd80f70e364aec2bc8da3033a22ea082c1a703b204d4055891f025e2d6a06dc05f009e00f427d81ed066a1fec3f280e921220834170800901e6036c08a832b015603bc0978a0e81e7095491890910e72083410d82db05520c840be892d1c85036e0f6805f009e00f427d80e9066a1fec3fb88a50fd6036c96390912456093412a85db01e619d4082814d152a516c54f414d809e49745ca88d5171904160278be711aa2eba079caa917d249745cb40db80be0514027803d09f608349308aa928562d8a01ec0db01d2002402f82970dba013c077803d16c228f40f3875b066a1fec3f280f3041a49841708a0f16c503ce0f3804f16c21d6c19a87f70fd61fec45280e900120a5c5a5909124560934134873124522d740798b6311aa2d32079c00901d20a6c07840ef809e03a450e8aa7152a2a3c0f68145143e0aac3fd87f70fca1fac16d82df041a1c84184909081b703a4004805f052e013c06d8e4704320984848922b0f060934134873f01de28745538aa9152a2a7c0f68a1f0ffe1fdc43487eb07ce48a45528aa32276226425b944b280503be02f80e90012036c10c909104d209849158e470dba013c01e8b6116c628f45ac81e7143e1ffc43483e7128a2d7a06dc0e90012017c14b8b77152229141538b4680bf0164079805f0dba00f4658405f80b2017c06d817301e632c427d94471a01036e02c8d0100b203cc4ff805f13c60af465840d3857627a202fc05901e603bc00480e91a0232c409782190bce081c0828c8506562db40554059801203a42f6808501b607740a684a300b2391c10c8161120a179c88d8cef03a2075c06981e903ea174c0f2927d00bd07d60d384a3190a36948868e311b461da416241e9834e160c2c4861d124e32141628da483cb16242e982be80b305340ee83df01b6021407485ed001228fc11d82fd03ea01645db923503c901660048a3f00b105360ee80db010a002451f814d05fa126402cc059057d053607480090bda0814005801d147e08ec1958207043205342f3911b04d233bc34189791b4a0afc93e92bb221a0c720eec00901d217b442987691a22036c282808503ba188c2de849903d21824563819683bb002407485ed10a61da4688856709322edc30481971b7e393a06dc0e90bda002412a922f2236074410e80db125e09cc0ddca3f0c45036e00480e904aa47dc201876901b604a651f91da81b717342e985ed04aa48bc88d81d1043a14840ee8645193502160d380e90012059c3bd85cd0ba6505c33c858d0eca17b409486bb0786255449a8441043a15940e881c901b62c340424197807a2aaa0b3c1a70ef6174c33c85ed0eca05a412a8cfb043a446a094c0e9001204a4121911a825303a400482690ef504161218207040a1c3a00fc655003e0a9450040e3834e2da201ec00901d2059c01e8325020900f60cb8167007a038c00480e9172e27a40f3875711460a943fd8b95114a17b42ea8d11047604a44b483df0ace19b4349864f0efa447c2608b92832f059c01e80e3001203a414b8b97149209ac5c8819708d22e4a0cbc7570375059e01e80e3001203a45cc8be904aa065c5e1909102ce08645c5419781d20954004911b041a08645c5926114c500f60d380e3001203a4145803d1732))))) (q (q (q (ReplayFast.packedGroup 6 0x20c416e82d305be06c40048d4a85bf026416e8e331c3e0c6416f8e0085cb0624038802b05a614bc4028356854f0b741698deb036237d211fc2dd05a632bc0d88cb68313006c18682e505ba0b4c26784cd18ce37646e686e908363704048823f10aa062211fc2e518ce0b4c16e8dd9061a373420d8dc101221ba400d84cf099a08fc0c4c4b10312502a11fc85b113a0b4c41c88311b921dbc04c82dd1bb20c346e6841b1b8201c411f82df1b7508fe26984d1008e4e4c1b48dd30a8a14044b3868d09ce35ca038cc21061a30e416e82d300e200c40d88c4480e3006c0388053060d01c6169830d05ca0b7463e8c730a060c740188d2080370d3c11f830d05ca0b7400d8c671bb2373464e8071086a3722038c2d30dd2026426784cd106220f442b84b103121f5a00dc2a700560264169831d063203dc07a81b11c0201c46f5837f05b2445c00d41b18a5e06c2153c2dd196e0b7415384351c4d0a9e169802b0a5e4ddc418423f869e013c18682dd06c637646b980af1a6208fc6e986b9054d08fe26884cd0c0608fc57d846915f10d9e1bf82d9222e1bda1b1c02905a614bc16e84cf06ae20143b7883905b228341b18df51c4e36346a5845f0d5602bc678850702ae38f21b1c2d30a5e0d5c405885901320c643df8e1f1c0204846f5434f8012303218ec2d30a5e0b9416e8c7d18e606c60d887be861b0c3418e809911660d8c1b3834905ba0b4c217834f06fe31141fc8c34869f026419f82dd05a637d41fc834e86cf0c741a482d306ce0ddc21783f91bf90dde1a4831886cf0b7416984cf196e382c2178e27141a20f440f83a104ce34721b1c09909da13345d4434f885e379a1a4c02b00622fea18ec2e518ce110c62682e505ba31f401882d3085e0fe4637431989de207445642e586320b4c16e88df063a236c1a488e50dd20b94477834f087601ca1a7c6e9099a12cc42c8883117a2384132845686930c6416982dd11be0c7421788da863b0c744778503087e239218ec02f07f10c66169831d068e00bc1fc834105a60c741a3802f0a560d5c40588590f7e20143b7834902420c646f582d918710d26017852b06ae202c42c87bf05c210bc7004347a6c20c321a0c0091a7d0cd626984d127810cb604084d3099e0cb218ec2dd063a4d846ec432da9520c2a18ec2d30a5e0b7418e8df5065a389c09082e11c15048622f83c506e62fac09084f500a90cb61698831107e202c47c431d85ba0b4c47c88050ede0b646224319899e133424384ed17ad0c360048d308617133c26694ac8613002462c430780123242172c4cf099a12b447c42e1873620746bb42dd80120b7216fc45f00c10b761398d2a83cb445c1b04099801223c204ad3f5078a025404c81e508050b6e017835285b3134c268804706fe0d8a169c0091a9d05e61678371026a05e48b642d18ed21882167c05506e50b165a2920e857f48fc42942bd80aa467a15dc567000d053e0a7892c85470a8c53240238046109c4ef42ab80123f12153c04f015e165a0f2c4f503c90a6e0b5830a834f069c32f4107834e041a14cc1a70b6d0a5e0d385388517069c1bb40ff834e03fa13fc1a712c502be0d380ae84df069c41a426d834e1e62130c1a71ca9096e0d383d484ab069c6fd4093834e024a129c1a70bf109460d386c082df069c0b7423b834e30720c3c1a7030d08760d38ad88437069c5394213834e0ea20fac1a714f507be0d389d083d3069c37641e5834e11920eec1a7194d07660d38d5a8347069c6a8419d834e23f20cbc1a7192505f60d386a082e7069c3a04109834e042202ac1a700a905a60d3850882cf069c26d4161834e11ea0a8c1a708e905360d384528283069c1e14135834e0ef2098c1a70ee904760d3839c820b069c1cb40f3834e0472077c1a703dd03a60d381d881cb069c0b440dd834e04d206dc1a70ec21b341cb40d7834e28b400e80dc81a7075c952408b83d6485a042c1ed250901de498920c80bf069c26a403d8e22225a00fc9a30ade0fb429d400981d2007c02f8009007a01dc10c911b1c8e09a40984077834e03a400f8009007a086448281d70bce17b40728e4700be160c2c48da50a420e4c3b48420807b00f406b805f05f9007e00f805f01d2002401e825b11d2339c68081ed05fa32c4723821911461fec3ff88a510d2021403b8bc2810b052c1948409216a3e0203bc75703da2b1c6df8ec50c0627fc5e38bd1289a11a45ef401f803e017c074803d04b623a46738d0103da32c445187fb114a1a5c6df864f17862c043f4401f81d2002401e805f04b623a4106854d00ee339c68081ed046e09ec17e8cb105ae084c45187c30ff61fe440687df114a226c069808b06522f0c00f82d10552021406d866d26e5036e17a8a21017631e2069c1271b360b3c14c815105521eca045c0e9007a23a496380ab0822022c5e1814b0ce2102485a9072811703a401e88e9003e0b44154808528d2303c43382f4810b128c4e44077802201da02fc03d01d223a4042805f007a34040f692ed1786052c50f90ae80bf1fec3f2800901d2017c04580d302ce292451e947b08d62962069c03d01d223a4680408b834e022c3fc889b007a0024074846f01a617b43b2949d0ef619e40b485bd08061af437791f7258e128c12b826d04de086c6cd81b281a700f423780e911d2034c5ef82a513f9) (ReplayFast.packedGroup 6 0x34e23383cd01a505462249012826f00244ed40d78ed2214a046c08d0c821b3c65582c90026007406f8136811b007406f808d0ebe42ec18182370492035a09bc65914fa08dc06bc44501ad023600e808d01fb013c58040d78012350200ec271088a002400e844901be070432083110e121bfc38386dd118e035c07e90f1274204dc334817302a205dc173809708fe084a0b9d3a11dd23b8476c852d115a168c8854151832a0cc47cb89e1203904de4638f231e263b3478d852d13c103f6192910c81af10cc06b8013064a139206bc709003a171c224870703821b7409b82e70c8219a404b847f0cca007418886ff0dea29f407e84030b8e07ec234817314622e945268bad152e09ac5a6401d83821c2437f87070dea190436e8189064a1fcc164944b0026007406b82e704da0874004866908fe24ac53e81c303a504de00481b11e2e3f1c76e8fd51f9604dc097897481af1c1c32083250592004c08d818903821bfc37a854104ca082c95b81cd01ae0cec0a8824a81af190438386ff0312150419282c90026082c0e6801d0e12512c3f9806103821bd436e82fb05d609142908097043a17bc00480d70372074e51d83eb0b8907360e9896a838719042a0847f1256101a0e0c32519c906e627a81fc8363287420c8f168313190419282c9002614fa0c1c1951e3905f617d82308007000c43a417580064daa020c0030081055e00188b68087000c0214141800638da090c003286d03be00181c2818f000c3bf40bb80061caa059c00310e1025e37f86f501c901860048061035e208c0ba86710652257c0778bb1017602cc13381910f52131c3ce927f012e1b34a25817d0c0d025e2a08e53046e027c36e913907562f242cd83b30ebe025c17e82d7018e0f1451d81210a264592090d0211e463fd47b78dc500e61042063ca31018e144c4e540c79ec6031c7f440ef92be018441183290b8e014c21e8279097e4e82030c95f0892208c0ba86710652257c2e3814b0dba150426388430f3a303c03040ed95060bb2039c54d0399018620687c5147642d42e24037946e2a5a00dc53302821482001c0370006006c002c5330aae1abc2c78a3f17e9000e001800504e2367201bc061006e08fc6b940378036110403088e300c2000c6bc8005006e099c6ac403780e600dc1c580610036150400280ed0496394a076c01b0a8200141388035099e13343558563243a015c89882350306118c8848bb50c8213cc23681070cd501ce61f8005000601cc61388eb180203bc8988349185a0c6413a8c4480e7001413a8005181a099c6038c450a5203b43018cf680c300141388c1b00c201cc0028275003600d40c8843302ae33ac0908ce082af00a40ab8e3d1c4652ac41f880b1159055e09081571a7d0486a51845880c3018400282750036099c01a81910a8204840c4823f1a6234246ec860304fa2d04292806b083d062600290cf19ad01ce00282750036099c01a819100e603bc0c48cb3191232446468cb70a520e2c30188f680c3001401a801b0322018403980ef031232cc6448157192101ce00d844900e5062600d8541000a03bc8678c9c80c3006c2a08005006a09d499d819104e20184090823f000a006c13380350322335c6988d09086638546e487c3108252aa090c005219e374a030c029046e000c090838b1be2239c71e83191c0e0f140308469080504860148121101e11641aa852d1c790486014878900ea011466840ef800a00cc02980f701ea02e40744099813224fc0774099a6fe0262077c2970de203ba04cc93f0a6651240c48520806f00246a3400380060d04219801a8007001400180370a7e006a001c003003602642248c9c8133000ca55883b10260cd466b8099003614cc35792768133134c6e99393184102565fa85330d5e01c651f858e8007000c402876f107252ac0384003899e134404c94ab082a104c00184fd06aa0df416f8073196602544568cb6813320ec409809900e30cd416c8c0117f6048461f837d00e1048693a801a813320ec409833505b20d3400d81b1187e300429986af0ab246f40e9858e812b0c1c00d4005813206e427682d301320c241a3801b099e1334170800503820654257885510b220e440594ab19da104409080951be21abc153412185a602646fa81211c4d07060dc809905a60b7c1a3801b0c9e32841e29131012a322465b8bfb0b2632cc23481c0800b0c241a382d305be026400d81e5000a32cc35782a7196e33b416e8804800b0c241a384d3099e13442668195095e215442e88590ede1e3c4058d7709f20da4002926a85c30b7c65782d301320d1c184801b187210cc70f94ab107620fc409880b05b233b46f580951c650b763b782d917f507961a38529061200bc1be81e506a90b4e17282df0612006c169843305b90b4e17282df01320c241a3802f00360e6c410885906320b4c17083078d5e186414b870285c30d1c18482e10a520b7c717830b196506e626684d1179e11ac2668be10012006c327872903723202172c44100350b7e224801a85a70b4c65b42dd899e13347008ca5295e37f2169ce33065a382a038c36100e230fa153c5ad052e388211fc445003506c61be81e5073d06262d580ee80374d8400d407189a613449ff401b80e2006c186818900560c74029830d031201c401582d3047e0b941b38839054e)) (q (ReplayFast.packedGroup 6 0x45a417a8a33027e0304063416b8536193c1b4821706ba052c14b898f14c20d9c52f8009242a1fdc3f587d10ffe1e5c0f38237064a29240b5824f0306025a127c6690cc2193c4c7821714be23b400485db127a11fc23b8bed14660d7c2928803008a093c640429b86ba052c14b821709820da417e8a6114be002490a87f70fd61fec452876316021c3432386bd14920a6c154824323fe29644868a4c86d311bc1ae436787be085c52f835d0852263c1f88a4c86bb085c52f8a5d06ba0d861f68a4c86bb468452e4241803e293210bc1f114ba013c4c78009106e29320f8c24103e2503452b41f1a6c2293412081f106b60b4a0f8c04f131e0f941d9821714c21da4120804f131e07c40048a3118ae1ffc4158d930f4e476a10bc04f06c20fec52b83df042e0da44c780c3149a0024514831d1212483c3c8871d104a0f041ae836686d3013c4c7836107f6295c52681f105ee29144358a6322ce1fec422923906cf11b452c421786c20fec526824126c2085c010436184824d841b04241809e29344c78009048220dc52e424188de28fc027898f03e200245308c570ff61f1c5148567063a09041068a3f26c20d8e181806486c329340048a3a86bf002471a435787be00f443f8ac8866f0024172c4e305c90c3619b921106190d563ea8d6f075d0d062058340869f25ec7f8434d80120d262018347807a01e21a0d0b500f10cee206807886633f547408fc71f96168428942dd81a611c215bc5eb15ed09ae12c88c0848f091c05786b100e20bf451c808d262907361e381cc83d7097418d41e380123a0200ac3eb002a2f1c1f289fe831f0f7c564909f07e906362f685eb2811055e6ff905a8207018414b4041859a0102024c62f005e0cf4166889f02160adc37b861705ba0124402818f0e96056408181570dc1060e336826a82a300247f14083801201e2038c53300e101e67e680830492403c0a8807882e34d8451d408382e23c7421a808282e33f340c18127010610bc0b84183a01e45d403c41719a5a05c20a8c43101073f340a89013088a01e4807824901050546327936100f2403c1a081511e3905c68068f1d03060d220a8ca151f99020e2248f1d0a82394c1a3818c80f33a2c03c8f1d01063ef47e680391fda11641c585290ace08cc7b3800700e5020e03c8f1d1d163f340a88f1d1fda11641c585291fbe09cc808862f1016222c221900d12ce1a341818237048601cc7b34079824e01e40418fcc80f33a2c7e68fed069e116440288390ede0e2c2b3802b202605c47fc83e1008e4d2c43c81e320162834316807904020cea03cc10d076620e41af87a500f20e541d8900283c7159c0da864b05ae3d9c00387b881073c7404183548243152409040839e3a3ef40858fed1d16116440281030056159c51d833d066218bc16682dd0c2e012437084a301060104348815903c6055a0b8c459101e1e24402883921be00ac2b3833d0552314c1ab8f67000e402c0ff834d008a10e40868a0d0e76350c3b68075018207ac0b84331a01a3c747f68fbd0c5e0b34198808286af06d462982d71aca3d9a1aad013069f11047ef8271068e0d221a6c78108b10d260c68fdf201a404c771802d069209cc809900d1dc63fb447c88091102049c71c9011117a3e4c3a2844e869345d4124833104ca09cc8078f93202214944d7418d9dc600b43598433201604342208349088a40342a08ee31fda09cc80888ad0af60a5c4028f9300c2063433590031a6a4e821a4c441024e0b921a3c127030611048064341a016404c7e6810d1d163fb4018833d0a6e09245278e5313ba3fe477186f7008e20146c2833b9f2609947ef43358a6e155c03843318dd23f7c1399010865b23241a84099813242b432e87bc835745440fc84b922a606aa194ca4d17562eb45d29215028e19cc4f387fb0c9e211422d844e8307060c771431da8ee01b41b78a2886331454287807086232a1c038410580be0414038430d8eae1d445f9430b8d7228fc1814309a4361272161c2c314460b1a183cba7152e12a45d742fb93f22e941f78bce80e301c42ca42f180123f82026c04f009a46d42eb42e78abe2522172c1b3052d0b860048f1685bf0744581401b8d3a086c00d42dd8c5e0b3450242d9936a0a5a169c00914610b2613981b2854f1bcc37e80e4852f287414b82a7154200244c68a96854f0a5c54b82a7154a002490088370996013c4d042a7852e1d5c1538a910d12055454b868d001228740f683390ff61f1c169804f134201ac16c8a770aea0b2412042d985a61da402789a1152e0a5c50e800912860f9454f85eb07be214a169c009052e28743ab81ed06722a5c553856f148e373c4d0855b13a90b261068d2e854f287454b8297054e2a9c00486750ade1a64455880118790a9e14b8757009e26840049418852f0a5c0048903054e0a5c26e84cb152d0a9e02789a1052e002441b8a96852f2aa42378aa482a7013c14b815308060f2c35c936102a60f7c00489db1b71054e027846f052d053e5368153029d0a5e29b943284fb0f1c201426d802e34f2135c1f126e508fe2378402843b1d94027846f05e1084e3b2804f08da0bc20f2c6bb181219fc11741d384862b920e6c0e507ee08720e1c01d0255070625e863d07a207f424680dc8373250442941b18a8e1b7a0c4c3ef0c0905ce4d08e0913f9) (q (ReplayFast.packedGroup 6 0x4ac105801122be091409a82f903a6093c2ea8245026a001c40d8106849f04ac30d849301fa173418082f9132a321410580130022457c13982750baa091409a835921fe074c0038da50d521eaa0e9c61b092617341808995190a100c13491f704e609d40e982e905be093c1e491d301ba06cc0fe424f8baa0f745938155020504ae095824586162c0209ac0fd15920c2c01e80fd15920f7c2f581348483002405a41978ae62b2a0bec06f003d05560048de4825704ac0aa8623009e4d8413a887305fd04ae9b0812a82ab055431185d3026a17b40be824082ab188c2e9812b21ba003c15b8135a27a0c0a095c6230ba617342ea8915009e065c57290c90e0a5264822921d00ae29ac55b8d0b04ae1f646ef815522460c0c09588c5007204d20cbc6230ba624541b187650902065c007820a8483188c2e985cd122a4d8403282411a160c0a120c06504824d844398ade8483188c2e9800702fb0c0c572820d122a013c3b2856902fa176c00790dd10e62c6c47989ec84731da41a34233a6c2379210bc27307fd01d61c58074842315047294075847a01d200ac009080e00520e3c1f703a2032c0668d9b035907060f6893718ad060e5448e90826b1aac0e0844e8237013c14a89d310bd03460278af10b7a09a46ac821106b609a46ac801f03da0f7c572804f053a04d42af908101a20ff45618a7f028e4a5433682f303060bbc0e3811b1cd504d614e835b04d235640278abb026a29fc4288865108a229491b88d5158611ac579413587be013c3a485bd07fa2a4c84e8af308da1d9c1b88ab9026a1bc49bf4211803e07b41ef821107fa2a4c306421187be007c48181ed12222b120f5cc17124e368c17841e78012013c194829683af08cc0078a66839324f404b41c58d5e025451c85550aa6025a00dc5412262262c12286290ab246f430e8615003506f605c8052802b005403c4059809e01620dbc23d0989063e007857c814300ac050418d805e0aca063c1c7018d062636b81ea8307003c136417b8eb626020b9c04f0319057e0fa8520829b145c6cc413b84b60bb209cc14d04c104c60278d04820f002459c4103801237ca07fc0091b71036e2948386818f075c13f40a98436125a042c50d0d0900ce01980fe806f199c003402381b6128c06380370046040c54b8a4d0d9a137c1ef8009009e2eac90a87ff0f621fec3d08b4d025e06f45908ba5013e107418440238012228406d804f07da128c063803702060a5c0118b8714be137c3d08845114a0214027838d070602a491b821117c9008e1f686cd009e137401e80d107be041c5e8841d0d1217cc0aa849d274a119c8e69361038a0e8c1b680231af6113c0198794820f013c1f68a5f09ba08e424a40378206036c027803707da3d2a01bc0370207036c26e803d01a20f7c8cb40db818e137401e84a307be2b2408186cd0bd64b0c08383a30cc235ec06d85d0820f1d842ea870c8207137401e8ac9018e137c27084a307be040c1f78baf09560a5c08382fb026204e41ad800906721fec3d08845246e2dec004801f076a48945d682f7063904e61ef803d1592041c17d817b0bd60f6c0c780d5039203646cd81ad04ea0e8c89b86230ace28fc4ab8adf175a19cc534413187be00f4564810726c204e40bd85eb02620f6c0e480d9035a057c63f4131820e4d8409841398bd604e409d8131136d057e0e48c0f25aa109413b91fc82634874032410782f617ac483841d198e126c39b872d074a0f4c6cd836b07ee2f6c9b084908207138426f84dd07be128c01e8ac902e6031c0bd8a0300120ce43fd87a1226e27b42f5810705f6040c4d991431402057c4eb41078bd6107466387370e5a24548fe85ab07a6255c45841039356085a063c4dd0206031c0c4804f1bd1040e098804f020e0fb40818bd88263041c1f7810313f5041e5d38103894e040a063c4dd0c0a0fb48c140b587e201aca6881bf0dc9015613882672769007e00f80090006240c52e401f8006297410b836114bd000e526846f003e263c10b8a5f000623d4530401f842e297c00f83fd14ae00242378a610b82041a00fc0830007085c52f83df07e20f8c4c78a5703f6034423780c7052e130c23484f714b21cb439883db06b64874001817b198610940988055086a02d463c400394c219cc10b8a5f003e298c3a6800914b60a4c3618a330006177c42380b308ba1fdc0db830c818f085c52f846f14c2007c53180091abe1fec4528469121a296200fca4d042e297c063836900120c0c0d78297242a1fec45281e714c2007c4868a5d020f11a452c40c7818e2984083898f149a085c52f816b87e223d2063c21714be002406381af052e4854083898f03ce1d6c526848514ae05ac51991f7258e081c135416b8ffa22443fb87d10eb6177c2a792ab2645041e10b8a5f0012031c0d78297020e48543ff8869149a21442378a5c820f041c52e8a61018e06bc14b81e7042e297c0048240820f031c0d781fb020e0f7c5b7410794c20a5c0f3821714be002403c83fd14ae29342ee856f0689031e10b8a5f00120d740a58297242a1ff4448836706d22984063842907fa295c52685dd1331031e1b482fd02d60d740a58297131e386410b8a5f001248543fb84c10536198433487eb02960a5c0f3876324fe232c3899279020e296c524822102da48a4896824d0552) (ReplayFast.packedGroup 6 0x2e1a05dc1ed001230f43ff87fd1056224405d8ae9157e533c4898aeb08da22d205dc009032e11cc5914089818e026404983fd07be013c1a8801f16362e8c5d580c903da035c56f80bb02f615c42b3856b116a1fec3ff87f708da4d843d0882b0fa22e94910828524da083c0a3820d063e02246748e6318a205740c5847881af0f7c04980c701320d4458d83fd1746178c00f81ed009e2eac06f823726c20d147e38edd089a3a02063c09907fa0f7c43080af0c9e1acc06b8351046e013c00f8b1b17462eac0638bad03da30f42288c810ffe1fdc33a882b0fa242dc40b828481af11a404c83fd10c202bc02784f303ea112422286b309da0014049800922e6123c51881db066d031e1a88237009e007c5d2894f12a22c6c5d18bab03da30f44f385df019218343fd87ff175a0d1429287e510560bdc1df90b716f62d342d0854b0fce0abc95c40bb86a2013c00f8b1b1756177c45f409981262ef204ac7d92455024e049886108de013c049859700122bf2049c0b1016e024c057809504e2081c359803b05fa248c4bc819b011a288204ac0b7012606440574093812613cc27680f503f611a4219809504e211544258108812b09c4049843308d20ff407a81fb01e624b417381b508de02e400a84ed17422d8c027826704ea063c5828b5714822c3c4c68b7081274d8427680b901ea07ec00a846f089e0014234824b243a00840f3408f804203fa042c351022d0196220833680b30b840048edd1fa206540bb4015807203a2002c01500b21abc0278597012a15640029351048e294c0ef4059838a005402780990d5e02542a98533062211042ac8555000a28e4224805907be01941fe814b24f211a446982ef052e0c5c39a801e80cb1abc00280950aa60c642208015009e071451c80590866112429994d508e239ec0e780c721e244e416c4059809e111436d835708e215fc3934015838a112403280950aa61104002808f010a005402c87690076189200ac553066e00d49b489b70029021604780950aa61abc18c85590aaa001427984f5010a2c7420382df01761abc04c8597012a154c18c84410ab215540028205147210cc23483cf24f2234c17781250126169c1ee40bb8d5e021469d408f811e0214206408f810a2b24041408586160162032c0950d5e018451c4059812a1564222806480af0c9493c404783824894023875128524c7c4f386730a4e0ad42a5865110ee1dcc3b7886f03e621e42f080ba80a3048c0b0403b80b200ec02b840303f21be404281bd007201441398da0810b09d402c803b00ae1be4164405780ae4d84042405780ae3602042c05701fa2c0451f8915007601642e6849305fa0214a4c827504d209cc028812b255e2bdc145837523fe08e428b877706a206940d94085960200ec02c805701fa28fc43983510472279406b405781fa2c0451f89150076016413a949d01c6014457b936110e60d4403c89e50f3500ee13a8009160200ec1ef80fd147e503407f8b0101fa28fc1398232807709cc580804f01fa015c249803b147e002451d83ff13d9015e07e80571c8e2c0451f85eb0c4e0164042895526c209cc0d9842f08820694250835105c60762042c0fd00ae2c0451f940d010a06a202bcb010bd615a417e4051960203f4249808f00a20bf43b2867901b2015c580813508de1e6a06cc051001e124c86e8b0101fa28fc06c86130bda120a06ccb0101fa023c028849305fa19e43b280578ad2046406c805682332c0404782fd047e15a202bc017160203f451f83dd1a0e0734111825480a3023c02c8b0101fa015c134801904e60b0c028849300c228fc17e93510eca04e408c8b0101fa023c17e8273001e124c86e8a3f027617ac2b483df02aa03fa09dcb01156a100c2b441398eca11b440a8997080606e2047cb0100b203f417b821f04e6023c095881508d2100c06b8009047104ae0308a3f03521da408cd40d03f2343c0bc408f845642f42218b2680b303f412180591602013c01c808f03fa03a408c813d02e615a420183cd1bc6044c128811501fa19e424985d5147e2bfc13981ea8233023c02c80391602013c2e6849301fa28fc0fe804b18ea04f417e80e9022604646428a210442255416e89150892193206bc403007a0afc03c408f960203f451f940d0ed2016401c84930076175409580d7091217a463a8de308d211bc0bf8cb5011d04ae07e8b010926173402c8039147e5034027846f09ea012c63a813d05fa0454642819f0275016658085cd092603f451f81d30c36184c02c846f08d204e46ca82fd03d2067a02cc1d307be03fc58081d30806184c30d85d50926013c07e8a3f029a19e423586b301c607f49b0812b03ba1b6411d84c91b460f3402c8e4483bb2c042ea80fd147e0cac0aa414d829a074e580805916024d8407e8a3f147609d40e941d9842e1de20e9cb01009e085c4f6419f990a08646d341399602184c30d85cd0926347c0a684f508d213b458080fd147e503430d85d50c2607640278737033e4d84167844f126604e20cfc737029a13b458086130c3603f451f936104860774200414da6c22c04201861b0baa184c0ec85cd092603f451f819f08e204ac4aa808505f904ae0728649029a0772083c54d09d1021628b8221010903f6430810701fa103409541358c2601e2095c1350105041e9b0849301fa)))) (q (q (ReplayFast.packedGroup 6 0x4d9c8988701078a30c203bc26527420934000853700424d8403783df00ee1ce436c9367245644c414f91a11f6101de13293a1000214dc008820700e2390c536802126c201bc1ef849d00ee33248868085245644c414f87bb01c62aca042c28913060bd40d34077a74201c4721849d04ca026c00085370412081c0098a6d006e013c131949b036a252c0428a53084601da042d3c705c62b947e2801b06a101de07182f280231504000c071004200dc02780ed0a2e004404d93a1000201dc042808f0686025419593670bae08a47e28d3901fb2acc08b40959c86008407e408f8042004c0388a6d00de0f7c6d982f3278e156411385630036099455987ba810b008428b891a80ef145c010866b002601c47218a6d0b32023c03b400180224e8404d80ed0a2e004c0388e4314da00840008599010a01de131834301f9000600893a1013603b4009802100de013c00081a7053201dc11382630db2025203bc0ed0022026c9d080010532069c28b807114da175c17a831521e6038a000c517002601c4721802100ee0d0c00085d704c603f636c8bdd030900069b0802101be15642ae91d724620cac8af89b5000101de009807114da013c6d982f3278e089c131830f1f8a26d442f401ba6c2323c08d8a30802303b428b8071006e09e4010832b003635bc98e834300ee004c53684330021023e17b8ce28023145c010936100de0f7c02780850416003c00883ad08fe0f141ac8c4f05e6489c0474085815e338a00dc0ed00e200dc13c8013004201bc1d7801118ea082c00d8da3010a02bc72180210b0a035c6048bdc810b01bc24c401b80260ebc63a802101da145c03b866b004201c401b8279065629b4037804f000a506c359801b1a4e348a00dc021006e09e4195830526c201bc06f80fd0496333c0428c8f07ae006a07ec021006e09e4195830526c20b8408d917081db004c01b80711c86008429080ed0c7e2d249d08e0f04f103b6009803700e21484721802126c244dc9d082790656326c34d8f44812b313c07183c704a5004e038802100de013c0098095189e086a04ac50f0a2a390c010806f124e002407691f501b20cac04a408d80420232076c0091c86143c28a89270a36008403783df01da1ddc046c089011903b600f851b25460c8c948829701a3368c51a8df8802701c4721802100de03449518323002648640048da31fa1004e009807101a2081472191f501da0e9c98e8343024621ea076c0710a36034436b8e4323ea4a8c948802100de013c10d876b0b6205a406bd36101ae113a068c03700e200840688279065603660e38b9e81a3146c28780130b3201c4721802100de097c2dc9269093e00241328543012b368c7f040138a1e457c2878071004202241058013011b0cac19b40138026003c28d850f0a2a01c47218a6d04ba47d403b92bf058d01c613880f5017203dc00a806f07be02ac0048092809b146c28a80b901ee03d40378ccf023e08d40c4818708060e8c0984021804203b418182fd00de013434481a8809b008407683030486008407682fd01a2023418982f480430344027807101da013433480210aaa1642010c0ed00de11c4026804f01fa034433487430e7e4d84037846308060084a6a83a3065901360688109009a24f4153404d8212033c03880ed01a21b7401b93610cc219a40e4893d0522179402680952192008472991ef01b1045e5178af0821301c40d780d101fa046c08440fd81a203f4084c44905c103f60d7806f07be024e481809281db1994068407181a2199403840d981b20cda038c0d1000a01c4068803700de092c2a0847101da44c4a4c83cb06d618e404b80e50dfa112419b8d7b04ce16ea076c14f260901c606880ed0e5e1cdc052863b26c201bc1ef807108e2092c34485410b32333c0108d5481db1a7c068d1b901a1036613280091f8e3a047ea851d1f15034606c806f00c200dc0278009003e2d7c5ef8297012630f417087ff18ea378c3d880d10e2a46c41928b9305422e1401c80ec81b302bc037806111fe0f7c0278009003e2f7c57780d90805024e00f809316bd03462518b5f003e0a5c09794c109762f5a054c0a91d3d0276037800907be013c48180fd003e2ea44dc8be0809700140574037806e054c01d9361009e012c2e7826f0aae04dc29a404b806e013c0258515064d012e01b8531009e221c13a80c71c8609cc03781ea806f09d4134803718c2012a01bc09d006e00ec00393cb018e2b34170404b813a00dc01d806f07be013c06380d115e2289c5718acd0eb20b8447d80391bc6012c57091090459034601d8273156500de134803b26c2008401b80d0813b390c134803b26c201bc027824b018e3184084802122620274667410984d2318401d823726c2037c1a88e811f8e3f4c2268edc813b00ec29e827304960884102809d11ae25dc0f540d180764d84068802081fb240c5ef40d997520a8c0cb820d258e2ca206bc46b2789031e0fb80bb80de2c7a000d04b1d323bbc8208b3d000102763b8809c8133007c049c12f052d02260fb8b9f017207440d6406f8126390c0fd83fd00de0af49b08089018e04da037c3fd00de031c044824b26c25264169406f8112031c04c83fd07be013c00f800903da02ec5788b2b178e01bc064816317a2035c3e887f718ae11b45f240d780120a14107820d2102) (ReplayFast.packedGroup 6 0x2ee5b08b4d16b602e64868b62815f1da405740b780d6007a054c21b015102c60088620815f0044094407380223ada031c23d00e50036031800c815b002474d40a5854a1b9204fc0110425011e00480018002011a010c00100410276000834081370004282409580020312036c00100d9014e0008052812700044e1408f80020c72046c0011531022600080bc810b00044d940838002271203dc001133501de00089ec809f00044fb404b800227f201bc00113f100b600089d68047000450d400f8002101a005ca0300030024007800b000205c2005c04f00162eaa007c037009e012c763400b8046002c0fd8001248e040425a8920801701dc5d7807700f60024000801f174630f43ff87f70fa224a43fa87b1174e1b0c00f81ed12a2002400780df060e0a5c4498db702da21340cc83b7013e00b408680ef0016050c4c2407b8ab6008a03bc0010852008e00780091752008c1b24037806e0aaa038c01105a101be0208baa80d30cf48c682da80ab004420b404da3422ea402a808307f6003c03485050082002419987ff0f2e0c74004804c80d301048d0806f15c6003c4f88a5100d200240308bbb29a206fc48b406f8082020c1fd814b00aa0024007831d17461ccc5d74055801e27b2026d129174501060378055009a17ec027800903e22ebc5d68951129e27b40208469174901be02a8011147e25341684055947e005c1ef80fe809b28fc008821c808f2b2419d404380021032020c1ed18ae1fec45288450f4220049128069008d00fe7b78f710dd23daa01ed02120461ba480d4037800203e2019c6310c6a02ca010c99f07e62a7200dc07f0a5a010c23c40198486075a00bc0110c45005600881ba802700241ec4011807609cc155400f8002020a005c001076649b401e80fb16350006000800b0d460272005c0010e7e1cdc01080370026005400c8011001e005c0059231030200e409e915f022a044c28c850f17ba526a007c011002a004c000873f0e6e1cbc010867f034e003c003822f24620cac559400f8022000433f81a70026005439f8021006e01bc1ef804f144a003c918832b022e3f12007c00f0412143c000867f0032005439b8021006e006c63a813d022a044c5ee80332935006e0098011034e006400a82e102362ac2007c011000219fc0d380130032005439f87370e5e008401b806f07be013c1058e5322be003c72181ef17ba001c5d0811715a5006600980010e7e1cbc01080190346150433f8ad4803300549e3801300021cfc397803726c2037c724800b0cfe069c0b382e12462046c0f28b311f8e3a040038ad080170054009800b00021cfc010936100de0c0c00b82e12462046c5988fd71f8e3f3c22786f7100a20e4a698a0c802b07dc05c80ba8027002c1028019002602e45cf8a6d019603346cd86368027006400880af006e4d8403783df009e0054170801320ae055c7e390590c06456a00cc0010e6e1cbc00880af014a0cbc103864505d606742cc8ddc80270044057801505c200dc0098271209e413474c902720960e2c020401380021cdc01080371c862f747e2904d00263a6200ac001040a004439b80af004200dc9b093c7027a04545ee807b1f89004e056904a8023000439f87370e5e00840b481a280170044005801301720004321873f0e6e1cbc010827104ce45cc00a80170da2015418d868927890056000873f0026099c906864304e2004400a80f501ee03cc05880b9016e1cdc3978037014a0674125820706360eec29088190b75005600580010e7e1cbc01081a30531002e000873f0e6e038c000873f002602dc07a80f701e60054005867f0e6e09c4103895b00be013412540158002004c07b80f50e7e1cbc33f868d0172005439b936101be0be41708019045e046c7af8fc71d0206dc02f8fd28033004c07a80010e7e099c14740138002190c39f87370e5e00849b080df0026033c4749231051e48ac19582590ac214842a082070a6e005c33f81ef034e00fc8258e9920822acc6a1401780420cac01b804f053203f47e240138026005c037843305320f7c21a842f05c2022408d8092802f10cc009829900021cdc397806f014a3434321868a8027004421980371c8629b400086430e6e1cbc010867f0cfa19ec0d381b50026092c1038d7f003204742168bdd085e25b449c8e40802710cc00880010cfe069c397806f07be0794003895280230004351800100de1182000c071018e0004010936100de013c008827d09920cfc24580e50ed6004c004805f1461004e037802107be040a008c00100e2008401b936100de037c217800916d63f647f28edf21a23f72000c071004200dc9b0806f01be000400480d9002200e409e8dd71b4640147f8901d21a23b92008c2970042007c004806f07be023490c80d0800301c406c801300e2390c5368021006e4d84000850d0a220044103853700ee09e41958305010a023c4c18c09241a0c849e38017075e0d0c1798ae500360d448b84017802e4afc5c7408f8022069c0388e4300260004286820700ee00dc13c808500420cac104806f18c2100c9c183c7011e0ebc1aa891902461844709408f80e229b400b8c7501aa08c406b82f4810b00dc14c9361004209e41958305001245c203bc0010022081c288850d00e229b49b0806f274201dc238841d089e4c7423380d31bc6)) (q (ReplayFast.packedGroup 6 0x545e68b9125a62e02025c14b0606078c03681a08093026c23e91b101e2081c4f782210e160124227813f024e00244bf801e80930bd40b78051089d00de0a5829716de078400f846f08d2011c3fd804517a6012c5d28a47006d011e0048c572422013a022c1470f422294373812f009a02e45a640418486018c786402389ba0102005c061001211bc024800b004601145df875b00d60fc40f683390ff61e84162400b80c2002c03080470092291c5d7404780c2011a024c0610092295403d846f02d629c2017c75b00d6483c0df80a48057016c01d800700f201fc01593611fe500ae01d800700b601e40158353101e1e3c0408601030600a477391191f320994757402b805e00ac0148e4c8103016c03e407f8c0201f202dc17100fe016c237833480b7016c03c407fa6c22772010c0211535005600a80ba80430054010407d802a2eaa03ac01515e101ce00a815e80e3005427d406f802a2862033c0150125017e00a88b480bb005459a405b802a0232007c015001d015600a8b2a809f00545f2404d802a2d82025c01517a1012600a8a6e808f00545f34045802a2fca021ce950dd23a3a020c015008d0096012804102922ac2020c02502923f144ed80150c5214dc19a8755132613ac02f804100f20054237808c808300541e5800e804b0054018834b147628c45988de50076001c7248271118e0a1c02082650032010c7428f8f1fe63d8c0228201004a1e2c43e88bd1ac213b404e83b3067e001c375804b025a072a012c54d21be07546b280251fdd010e1438b3100760cf48818805101e1e3c0218e911eda3e640229355025a3612021d103100a0cf4003838b15ce39a410089470b461534329404180620d2c1668add155a0e2c73f4031a6c201041bc8fe7006209cc003403180920aa413293611fee01048118529059609c47ce85a31fee00c4775804300fe230c2e184790d8a065498c90c7230101261328f9d04024d847fb8041204614a416580310f0e3f5c01d80070b4600a4775804300fe230c2e182b108f21d342fe8069032a0482021cff70f923baa020c041000e05243054041802a4d8429b80410086394c7758e950ace3fdc165801b1f3a09947638fc4808700545a18900808309247eb4029801200a201ac015008500a600a802904ea001c9b0826704e2014c0558f8d1fb200c445688051022000401a8fdd16120ecc007403584e2014c01a8089035608942378095079208ac1554029806a01e413a800726c2099c138805301563e347ec85a30062036c0a88a7d1f89005e296910b1159000600a8000801b0024008800d00260cd4223800513ba110c38a89ad175d004e0048015009900361328039000a29f402984470025001e74980490d1a00347ea844716e600a40038f6f001a014c774902100823fd46e28017267d01267ea80491fea00340298ee9004e00e401490210082013c81291ef032208dc0838f6e809f012401490211fea116440387731016222c407878f100a20e46e2800d00a63ba4013804105023dbc00c8fc10c5e10d480b8d870cae3f9413284431f3640742549354809b11bc000404180823fd4024c447001901061c59021005305247ea400d9faa00340a49020801b013c9b08dc50b52159c7fa833d1faa3c8c749802923c6201486f800d1f8200647b7800703fe01140838d650872005c3c282d701823ba40ad804d04ce05043b680871f3500369b085a91fea3c8c749800d204a012402a400da6c237142d48ff51e46478c402876f009e0cf47ea8e930052003411b82bb00ba084400c8ee903623f04101810b0eda36140408f9b20123304020400d8c9e4d846e285a91fea3c8c8f1880f0f12201486f804f067a3a4c014800d1ede07fc02281070142359421c801700ea1d4c16b867501823ba40ac815b009a1a54133876d11523e6c04380ee801b3f549b08dc50b523fd479191e3009e3a4c00c81931f823ba40d8820302160034099844120390036407878f100a1dbc02793611fea0cf47918e930052016c0068d850eda028c7cd900922620102027c04f00ab3ba41388fe4809f4d846e285a91fea3c8c8f1880f0f1e013c03f8f9b04ca3f92027cf231d2600a4053404d821a042c7e081b5202d0106040900917f23ffa00bc54d01c2039c0758027008a07fc6e28ff50b520cf427488a724ae0ae43a9880521be359410a814525ba223c44a87e501de5004087807c802b010400a8303009e01cc3b2800900821ae404f80b10bd6005c1ef804d06e228c2027c01522e9010600a808f03c500569b08009002a28fc1388de5008100560049361002a28fc0578041069a4b1c1218b3080973fac1c58e88802b0024027801507be28fc02080550eca240c0258be11286007a027d361001228fc02080710bb60054a0683df009e0244033806f1646030c00f808b0f22209405b83c080df030414187d30f2e200a033c011008228fc14380671b8a17242fd910f110a20346bb8e84809f004400a8a3f281a010414380671b8a17241ef85fb0106013c037818d00fe443c442878d1d0a009c053406f819201bc05bc35b1461024605b804080df178c85b91cb0505019e9b08a3f012217ec0378009003e3a445188ff300d6019c06280bd050d03161388150817b14b400b85fb031a3e646608b9d200d024651f801100124082044c0910111) (q (ReplayFast.packedGroup 5 0xc8f780130222001474891750022001c005801a8003004c0018111000200140a84001800200240098003022209941398007003a45d40028ff320463a447cc85a30a261b746ed40058006004c02f4001800200740138003800200240018025003e00a4002802b006a13b419b400380120074008801f088a00140038029004a10cc10282430026081c0e18265000600ac0078a310036371422088c70046005400c800d05f900565188011000e1b7400a8061069200841d98973025e0d3c00b81330b463b6200cca3926b601bc00c83c70345003e0098035002a13cc9ad800f03450096012801f00520192012c0290022007c22282650882016200fc01f02920094004802a804b00249b0801d004a00c40098035002a376a00fc00900224d8400f4027801245d4012401f9f8e0b840038fd71f8a099400f8f8b0dba251a00dc02902a2099400d40239cb23c847668f1b00820b6a00fc02926c23f141328177017e45c200dcff31dce3c84748801b1f31006613d807280072ccc001400f84f60172006cdab0d4d002e0be801f010a002c03a824115bd002e006800b00ea021400783f115bd003e14b8085001201d400f81ed24221ffc3cb87fb0f422b7c007801c801b01d4042883315dd000e01180550106003458d8b290006015404182a5005d003e035808b037e0592006c3f1163500060048001004e10d4224844700a6003c2218127001a11bc01d8007002a2ebc03e85bf0bfa007436580191bb6407a00cc03b000e010c00e8dc50dd21b8c7fb8eeb20320b542c987db007e02cc01980190a9201a41018786801b0034013802b09ea00ec0038449088e00e42218a311ac20de4374800b1bc603a423483cd06e5009e223800d1662000400a8baf0892110c0088cc4801f003c1ef800d1d22110c80d812700a6111c7738ff3004e00b401d8449086a001c01e9023003a40544568017058218b4402880b0b3e167441c888b12ce1d4c0ba860f0ce6223c9a3828c805b00347e9400f801a014c773852300b601da006c443002200040a48005088e003c006846f066a331409b8330801b00540068071003e13cc27a8537024e0f1c1e481050e6e02a406e813f0559003e007800c80430084056401d805a007400a8b64805b2d34016804d054a02d400f401d80ce30ea00ac14b003a026c00a8665052e007c02387fb08d2112402282e101322d6a00ec0150cd200a42608661006e003c23f86650c9e052c22482fd16e60024172801d012e47fc336809b052e007c1998c810ff601145e9401580224d84234846f0982015c3b180f10296012c024809b052e002400f83330ff61fdc45280450fd6) (ReplayFast.packedGroup 0 0x90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33906 : (runProg 6 (evenMask 217) (s33906,get4 s33906 0) p33906).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h30 h32 h38 h68 h76 h82 h86 h88 h90 h96 h100 h102 h106 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33906 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7538 u88 88),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4874 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2076,(R Z5967 u68 68),Z2076,Z2076⟩,⟨Z2871,Z6615,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R Z7715 u30 30),(R u1 Z201 1)⟩,⟨Z1148,(R (R Z5093 u38 38) u102 102),Z1148,Z1148⟩,⟨Z2315,Z6098,Z2315,Z2315⟩,⟨(R u127 Z3056 127),(R (R (R Z6794 u28 28) u68 68) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4131,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R (R Z1445 u76 76) u96 96),Z5311,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2515 49),(R Z6304 u28 28),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3217,(R Z6985 u30 30),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z658 79),Z4724,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1824,(R (R Z5619 u38 38) u102 102),Z1824,Z1824⟩,⟨Z2678,(R Z6470 u28 28),Z2678,Z2678⟩,⟨Z3328,(R Z7346 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,(R Z7564 u88 88),(R u65 Z32 65)⟩,⟨Z952,(R Z4917 u76 76),Z952,Z952⟩,⟨(R u106 Z2113 106),(R Z5991 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2907 u88 88),Z6660,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z249,Z3858,Z7766,Z249⟩,⟨(R u32 Z1199 32),(R (R Z5159 u38 38) u102 102),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2347,Z6135,Z2347,Z2347⟩,⟨Z3101,(R (R Z6822 u28 28) u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),(R Z4316 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1499,(R Z5470 u100 100),Z1499,Z1499⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6347,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3237 63),(R Z7092 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z705,(R (R Z4759 u38 38) u102 102),Z705,Z705⟩,⟨Z1897,Z5705,Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R Z6504 u30 30),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3434,(R (R Z7423 u28 28) u30 30),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3704,(R (R Z7633 u28 28) u30 30),(R u1 Z89 1)⟩,⟨(R Z995 u28 28),(R (R Z4978 u76 76) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6020 u68 68),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u113 Z2947 113),Z6707,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3883,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z5214,Z1280,Z1280⟩,⟨(R u106 Z2386 106),Z6234,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3126 63),(R Z6853 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4420 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5506,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6380 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3258 127),Z7134,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4801,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2002,(R (R Z5790 u38 38) u102 102),Z2002,Z2002⟩,⟨(R Z2775 u22 22),Z6539,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3501,(R Z7499 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z150,Z3758,(R Z7657 u28 28),Z150⟩,⟨Z1063,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1063,Z1063⟩,⟨(R u108 Z2218 108),(R Z6056 u28 28),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u106 Z2997 106),(R Z6739 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z354,(R Z4056 u76 76),Z354,Z354⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5271 u100 100),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2469,Z6271,Z2469,Z2469⟩,⟨Z3183,(R Z6949 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4608 u38 38) u102 102),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1786,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1786,Z1786⟩,⟨(R u113 Z2635 113),Z6436,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3292 127),(R (R Z7309 u30 30) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z758,(R Z4825 u90 90),Z758,Z758⟩,⟨Z2035,(R (R Z5812 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u63 Z2820 63),Z6568,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3572,(R (R Z7518 u30 30) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7544 u88 88),(R u1 Z12 1)⟩,⟨(R u86 (R u82 Z909 82) 86),Z4889,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R Z2080 u102 102),(R Z5972 u68 68),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2880,Z6620,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z213 1),Z3820,(R Z7727 u30 30),(R u1 Z213 1)⟩,⟨Z1168,Z5100,Z1168,Z1168⟩,⟨Z2327,Z6107,Z2327,Z2327⟩,⟨(R u127 Z3063 127),(R (R Z6798 u68 68) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4168,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5425 u90 90),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u49 Z2520 49),Z6311,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3222,Z7006,Z3222,Z3222⟩⟩,⟨⟨Z671,(R Z4736 u76 76),Z671,Z671⟩,⟨Z1831,(R (R Z5623 u38 38) u102 102),Z1831,Z1831⟩,⟨Z2686,(R Z6484 u28 28),Z2686,Z2686⟩,⟨Z3359,Z7395,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R Z7568 u28 28),(R u1 Z37 1)⟩,⟨Z962,(R (R (R Z4928 u38 38) u76 76) u102 102),Z962,Z962⟩,⟨Z2125,(R Z5996 u68 68),Z2125,Z2125⟩,⟨(R Z2911 u88 88),Z6668,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3863,Z7794,(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,(R (R Z5163 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2358,Z6143,Z2358,Z2358⟩,⟨Z3108,(R (R Z6829 u30 30) u68 68),Z3108,Z3108⟩⟩,⟨⟨Z460,Z4348,Z460,Z460⟩,⟨(R u86 Z1546 86),(R (R Z5477 u38 38) u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2544 49),(R (R Z6358 u30 30) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3242 63),(R (R Z7107 u28 28) u30 30),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z717,Z4767,Z717,Z717⟩,⟨(R Z1918 u102 102),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2727 113),(R Z6518 u30 30),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3451,(R Z7430 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R (R Z7639 u28 28) u30 30),(R u1 Z100 1)⟩,⟨(R u82 Z1011 82),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6027 u68 68),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u113 Z2956 113),Z6712,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3980,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5220,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2398 u102 102),Z6244,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3151 127),(R Z6881 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4460,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5518 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6394 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3263 127),Z7151,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4809,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2007,(R (R Z5794 u38 38) u102 102),Z2007,Z2007⟩,⟨(R (R Z2779 u22 22) u38 38),Z6547,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3517,(R (R Z7503 u28 28) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3762,(R Z7671 u28 28),Z158⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5047 u76 76),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6064,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u106 Z3008 106),(R (R Z6765 u68 68) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z365,(R Z4076 u76 76),Z365,Z365⟩,⟨Z1375,(R (R Z5277 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2478,Z6282,Z2478,Z2478⟩,⟨Z3194,(R Z6957 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z620 15),Z4636,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1791,(R Z5562 u90 90),Z1791,Z1791⟩,⟨Z2656,Z6444,Z2656,Z2656⟩,⟨(R u127 Z3298 127),(R Z7314 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4840 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2039,(R (R Z5816 u38 38) u102 102),Z2039,Z2039⟩,⟨(R u127 Z2837 127),Z6580,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3579,(R Z7522 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7550 u88 88),(R u65 Z20 65)⟩,⟨Z924,Z4898,Z924,Z924⟩,⟨Z2096,(R Z5978 u68 68),Z2096,Z2096⟩,⟨Z2886,Z6631,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z227 65),Z3829,Z7734,(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),(R (R Z5118 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2338,(R Z6115 u88 88),Z2338,Z2338⟩,⟨Z3082,(R (R Z6803 u68 68) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),Z4184,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1479,(R (R Z5434 u38 38) u102 102),Z1479,Z1479⟩,⟨(R u113 Z2527 113),Z6323,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3226,Z7067,Z3226,Z3226⟩⟩,⟨⟨Z684,(R Z4743 u76 76),Z684,Z684⟩,⟨Z1871,(R (R Z5674 u38 38) u102 102),Z1871,Z1871⟩,⟨Z2695,(R Z6490 u28 28),Z2695,Z2695⟩,⟨Z3392,(R Z7403 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,Z7590,(R u1 Z44 1)⟩,⟨(R Z966 u81 81),(R (R Z4956 u76 76) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6003 u68 68),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u49 Z2926 49),Z6692,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3873,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1242,Z5171,Z1242,Z1242⟩,⟨(R Z2371 u42 42),Z6156,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3112,(R (R Z6836 u30 30) u68 68),Z3112,Z3112⟩⟩,⟨⟨Z473,(R (R (R Z4388 u38 38) u90 90) u102 102),Z473,Z473⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5484,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6363 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),(R Z7119 u30 30),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z721,(R Z4774 u100 100),Z721,Z721⟩,⟨Z1923,(R Z5775 u100 100),Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R Z6526 u30 30),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3456,Z7444,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R Z7643 u28 28),(R u65 Z127 65)⟩,⟨(R Z1046 u22 22),(R (R Z5017 u76 76) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2189,Z6038,Z2189,Z2189⟩,⟨Z2966,(R (R Z6720 u30 30) u68 68),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),Z4000,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R Z5230 u90 90),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6251 u30 30),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3162 127),Z6900,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4555 u38 38) u100 100) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5546 u90 90) u100 100),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2610 49),(R Z6400 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7170,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4813 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2016,(R (R Z5804 u38 38) u102 102),Z2016,Z2016⟩,⟨Z2790,Z6558,Z2790,Z2790⟩,⟨Z3536,(R (R Z7508 u28 28) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z163,Z3767,(R Z7688 u30 30),Z163⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5056 u76 76),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6080,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u63 Z3023 63),(R Z6776 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z375,(R Z4092 u76 76),Z375,Z375⟩,⟨Z1390,(R (R Z5282 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2494,Z6287,Z2494,Z2494⟩,⟨Z3208,(R Z6972 u28 28),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z633 15),Z4688,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1812 u100 100),(R Z5576 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2665,(R Z6454 u28 28),Z2665,Z2665⟩,⟨Z3319,(R Z7319 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4864 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2049,Z5871,Z2049,Z2049⟩,⟨(R u127 Z2847 127),Z6591,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3595,(R Z7527 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7556 u88 88),(R u65 Z25 65)⟩,⟨Z948,Z4902,Z948,Z948⟩,⟨(R Z2108 u42 42),(R (R Z5986 u30 30) u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2897,Z6644,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z238 65),Z3842,Z7739,(R u65 Z238 65)⟩,⟨Z1189,(R Z5152 u100 100),Z1189,Z1189⟩,⟨Z2342,(R Z6124 u28 28),Z2342,Z2342⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R (R Z6818 u28 28) u30 30) u68 68),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4224,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1494,Z5451,Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z6340,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3232 63),(R (R Z7084 u30 30) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4749 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1892 u38 38),(R (R Z5679 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2699 u100 100),(R Z6495 u30 30),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3412,(R Z7408 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3697,Z7615,(R u82 (R u65 Z69 65) 82)⟩,⟨Z976,(R Z4963 u76 76),Z976,Z976⟩,⟨(R u106 Z2170 106),(R Z6015 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u49 Z2932 49),Z6700,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3879,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1260,(R Z5208 u90 90),Z1260,Z1260⟩,⟨Z2378,Z6164,Z2378,Z2378⟩,⟨(R u108 Z3117 108),(R Z6845 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4400 u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u32 (R (R Z1631 u28 28) u31 31) 32),Z5499,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u32 (R (R Z1631 u28 28) u31 31) 32)⟩,⟨(R u113 Z2572 113),(R Z6372 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3254 127),(R Z7125 u30 30),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4782,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1989,(R Z5784 u100 100),Z1989,Z1989⟩,⟨(R u113 Z2745 113),(R Z6532 u30 30),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3465,(R (R Z7490 u30 30) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3746,(R Z7650 u28 28),(R Z139 u68 68)⟩,⟨(R u86 Z1053 86),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2210 u44 44),(R Z6047 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2989 u42 42),(R (R Z6734 u68 68) u88 88),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z4036,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1356,Z5243,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6256,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3166 127),(R Z6932 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z567,(R Z4576 u100 100),Z567,Z567⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5551 u38 38) u90 90) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2624 113),(R Z6408 u30 30),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3272 63),(R Z7295 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4818 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2027,(R (R Z5808 u38 38) u102 102),Z2027,Z2027⟩,⟨(R Z2800 u102 102),Z6563,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3553,(R (R Z7512 u30 30) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z194,Z3794,(R Z7698 u30 30),Z194⟩,⟨(R (R u86 Z1126 86) u88 88),Z5069,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2303,Z6092,Z2303,Z2303⟩,⟨(R u127 Z3045 127),(R Z6783 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4112 u76 76),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5300,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),Z6292,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3213,(R Z6978 u28 28),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z647 79),Z4708,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,Z5594,Z1817,Z1817⟩,⟨Z2669,(R Z6459 u28 28),Z2669,Z2669⟩,⟨Z3324,(R Z7335 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4870 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2054 u38 38),(R Z5956 u68 68),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2855,Z6599,Z2855,Z2855⟩,⟨Z3615,(R Z7532 u88 88),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7539 u88 88),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4875 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5968 u68 68),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2872,Z6616,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z206 1),Z3814,(R Z7716 u30 30),(R u1 Z206 1)⟩,⟨(R Z1153 u31 31),Z5094,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2318,Z6099,Z2318,Z2318⟩,⟨(R u127 Z3057 127),(R (R (R Z6795 u30 30) u68 68) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4132,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5421 u90 90) u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2516 49),(R Z6306 u30 30),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3219,(R Z6989 u30 30),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z659 79),Z4732,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1825,(R (R Z5620 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2680,(R Z6472 u28 28),Z2680,Z2680⟩,⟨Z3351,(R Z7349 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3668,(R Z7565 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z953,(R Z4922 u76 76),Z953,Z953⟩,⟨(R u106 Z2115 106),(R Z5992 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2908 u88 88),Z6663,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z268 u22 22),Z3859,Z7767,(R Z268 u22 22)⟩,⟨(R u32 Z1200 32),(R (R Z5160 u38 38) u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2348,Z6136,Z2348,Z2348⟩,⟨(R u108 Z3105 108),(R (R Z6825 u28 28) u68 68),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4320,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1534 86),(R (R Z5473 u38 38) u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2541,Z6348,Z2541,Z2541⟩,⟨(R u63 Z3238 63),(R Z7093 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,Z4760,Z708,Z708⟩,⟨Z1911,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1911,Z1911⟩,⟨(R u49 Z2707 49),(R Z6507 u30 30),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3436,(R Z7424 u28 28),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R (R Z7634 u28 28) u30 30),(R u1 Z90 1)⟩,⟨(R u82 Z998 82),(R (R Z4981 u76 76) u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z6022 u68 68),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u113 Z2952 113),Z6708,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5216,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u106 Z2387 106),Z6236,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3127 63),(R Z6854 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4432 u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5507,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6388 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3259 127),Z7136,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4803 u100 100),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2003,(R (R Z5791 u38 38) u102 102),Z2003,Z2003⟩,⟨(R (R Z2776 u22 22) u38 38),Z6540,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3505,(R Z7500 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z152,Z3759,(R Z7658 u28 28),Z152⟩,⟨(R Z1075 u81 81),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2223 108),(R Z6060 u30 30),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3002,(R Z6745 u68 68),Z3002,Z3002⟩⟩,⟨⟨Z356,(R Z4064 u76 76),Z356,Z356⟩,⟨Z1369,(R Z5273 u100 100),Z1369,Z1369⟩,⟨(R Z2475 u44 44),Z6272,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3185,(R Z6952 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4612 u38 38) u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1787,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1787,Z1787⟩,⟨(R u113 Z2636 113),Z6438,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3293 127),(R Z7310 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4829 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2036,(R (R Z5813 u38 38) u102 102),Z2036,Z2036⟩,⟨(R u63 Z2826 63),Z6572,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3574,(R (R Z7519 u30 30) u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R Z7546 u88 88),(R u1 Z15 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4891,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z2081 u100 100),(R (R Z5974 u68 68) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2881,Z6623,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R Z7728 u30 30),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),Z5101,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2329,Z6108,Z2329,Z2329⟩,⟨Z3068,(R (R Z6799 u68 68) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),Z4169,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5427 u90 90),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2524 49),Z6312,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3223,Z7020,Z3223,Z3223⟩⟩,⟨⟨Z676,(R (R Z4737 u76 76) u90 90),Z676,Z676⟩,⟨Z1834,(R (R Z5624 u38 38) u102 102),Z1834,Z1834⟩,⟨Z2688,(R Z6486 u28 28),Z2688,Z2688⟩,⟨Z3372,(R (R Z7399 u28 28) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R Z7577 u28 28),(R u1 Z39 1)⟩,⟨Z963,(R Z4933 u76 76),Z963,Z963⟩,⟨Z2128,(R Z5998 u68 68),Z2128,Z2128⟩,⟨Z2912,Z6671,Z2912,Z2912⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3864,Z7795,(R (R Z272 u22 22) u38 38)⟩,⟨Z1236,(R (R Z5164 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2364,Z6144,Z2364,Z2364⟩,⟨(R u108 Z3109 108),(R (R Z6830 u30 30) u68 68),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z462,Z4356,Z462,Z462⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5478 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2546 49),(R (R Z6359 u30 30) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7111 u28 28),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z718,Z4769,Z718,Z718⟩,⟨(R Z1919 u102 102),(R (R (R Z5758 u38 38) u100 100) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2731 113),(R Z6520 u30 30),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3452,(R Z7432 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R (R Z7640 u28 28) u30 30),(R u1 Z103 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4998 u76 76),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u106 Z2181 106),(R Z6028 u68 68),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u113 Z2958 113),(R Z6715 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3984,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1287 u81 81),(R Z5222 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2401,(R Z6246 u28 28),Z2401,Z2401⟩,⟨(R u127 Z3152 127),(R Z6882 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4468,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5523 u38 38) u90 90) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6395 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3265 63),Z7155,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4810,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2009,(R (R Z5795 u38 38) u102 102),Z2009,Z2009⟩,⟨Z2781,Z6548,Z2781,Z2781⟩,⟨Z3519,(R (R Z7504 u28 28) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3763,(R Z7682 u28 28),Z159⟩,⟨(R u86 Z1110 86),(R Z5052 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6068,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3013 u90 90),(R (R Z6767 u28 28) u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z366,(R (R Z4084 u76 76) u100 100),Z366,Z366⟩,⟨Z1382,(R (R Z5279 u38 38) u102 102),Z1382,Z1382⟩,⟨(R Z2479 u44 44),Z6283,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3199 u30 30),(R Z6958 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4640,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,(R Z5563 u90 90),Z1808,Z1808⟩,⟨Z2660,Z6448,Z2660,Z2660⟩,⟨(R Z3316 u96 96),(R Z7316 u88 88),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z763 15),Z4846,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2040,Z5824,Z2040,Z2040⟩,⟨(R u127 Z2840 127),Z6587,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3589,(R Z7523 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R Z7551 u88 88),(R u65 Z21 65)⟩,⟨Z939,Z4899,Z939,Z939⟩,⟨(R Z2104 u42 42),(R Z5980 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2888,Z6639,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z232 65),Z3830,Z7735,(R u65 Z232 65)⟩,⟨Z1181,Z5123,Z1181,Z1181⟩,⟨Z2339,(R Z6116 u88 88),Z2339,Z2339⟩,⟨(R Z3093 u28 28),(R (R Z6804 u68 68) u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z434 65),Z4188,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1480,Z5440,Z1480,Z1480⟩,⟨(R u113 Z2528 113),Z6328,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3227,(R Z7068 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z686,(R Z4745 u76 76),Z686,Z686⟩,⟨Z1885,(R (R Z5676 u38 38) u102 102),Z1885,Z1885⟩,⟨(R Z2696 u100 100),(R Z6491 u28 28),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3393,(R Z7404 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3692,Z7596,(R u65 Z66 65)⟩,⟨(R Z967 u81 81),(R (R (R Z4957 u38 38) u76 76) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6004 u68 68),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u49 Z2927 49),Z6695,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3874,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1251,Z5179,Z1251,Z1251⟩,⟨(R (R Z2374 u38 38) u42 42),Z6159,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u108 Z3113 108),(R Z6839 u68 68),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4389 u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),Z5486,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32)⟩,⟨(R u113 Z2569 113),(R Z6364 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3251 127),(R Z7120 u30 30),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z722,(R (R Z4775 u38 38) u102 102),Z722,Z722⟩,⟨Z1977,(R Z5776 u100 100),Z1977,Z1977⟩,⟨(R u113 Z2739 113),(R Z6528 u30 30),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3458,Z7450,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R Z7645 u28 28),(R u65 Z128 65)⟩,⟨(R Z1048 u22 22),(R (R Z5018 u76 76) u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2203,Z6040,Z2203,Z2203⟩,⟨Z2972,(R Z6721 u68 68),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z340 79),(R Z4012 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5231 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6252 u30 30),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3163 127),(R Z6918 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1735 u38 38),(R (R Z5547 u90 90) u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2621 113),(R Z6402 u28 28),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3269 63),Z7171,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4814 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2019,(R (R Z5805 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u86 Z2792 86),Z6559,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3542,(R (R Z7509 u28 28) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z164,Z3773,(R Z7690 u30 30),Z164⟩,⟨(R u86 (R u82 Z1120 82) 86),Z5058,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2295,Z6087,Z2295,Z2295⟩,⟨(R u63 Z3024 63),(R Z6777 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z378,(R Z4100 u76 76),Z378,Z378⟩,⟨Z1392,(R (R Z5283 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u108 Z2497 108),Z6288,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3209,(R Z6973 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),Z4692,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1813 u100 100),(R Z5581 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2666,(R Z6455 u28 28),Z2666,Z2666⟩,⟨Z3320,Z7331,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z767 15),(R Z4865 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2050,Z5872,Z2050,Z2050⟩,⟨(R u127 Z2849 127),Z6592,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3596,(R Z7528 u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3654,(R Z7561 u88 88),(R u65 Z27 65)⟩,⟨Z949,Z4903,Z949,Z949⟩,⟨Z2109,(R (R Z5987 u30 30) u68 68),Z2109,Z2109⟩,⟨Z2899,Z6647,Z2899,Z2899⟩⟩,⟨⟨(R u65 Z239 65),Z3847,Z7740,(R u65 Z239 65)⟩,⟨(R u32 Z1190 32),(R Z5153 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2343,(R Z6128 u30 30),Z2343,Z2343⟩,⟨(R (R Z3097 u28 28) u44 44),(R (R Z6819 u28 28) u68 68),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1495,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z6342,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),(R Z7085 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4750 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1893 u38 38),Z5683,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,(R Z6496 u30 30),Z2700,Z2700⟩,⟨Z3420,(R Z7409 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,Z7617,(R u65 Z70 65)⟩,⟨Z977,(R Z4964 u76 76),Z977,Z977⟩,⟨(R u106 Z2171 106),(R Z6016 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2940 113),Z6702,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3880,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1273,Z5209,Z1273,Z1273⟩,⟨(R u106 Z2380 106),Z6166,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3119,(R Z6846 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u106 Z503 106),(R Z4404 u90 90),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1659,Z5503,Z1659,Z1659⟩,⟨(R u113 Z2573 113),(R Z6375 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3255 127),(R Z7126 u30 30),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4783,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1990,(R Z5785 u100 100),Z1990,Z1990⟩,⟨Z2750,Z6535,Z2750,Z2750⟩,⟨Z3467,(R Z7491 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z146,Z3747,(R Z7651 u28 28),Z146⟩,⟨(R u86 Z1057 86),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2212 u44 44),(R Z6048 u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2990 u42 42),(R (R Z6736 u28 28) u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z4040,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5249 u38 38) u102 102),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6260,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3175,(R Z6934 u28 28),Z3175,Z3175⟩⟩,⟨⟨Z576,(R Z4580 u100 100),Z576,Z576⟩,⟨Z1765,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7304,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4820 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2028,(R (R Z5809 u38 38) u102 102),Z2028,Z2028⟩,⟨Z2806,Z6564,Z2806,Z2806⟩,⟨Z3563,(R (R Z7513 u30 30) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3799,(R Z7702 u30 30),(R u1 Z195 1)⟩,⟨Z1129,Z5070,Z1129,Z1129⟩,⟨Z2304,Z6094,Z2304,Z2304⟩,⟨(R u127 Z3049 127),(R Z6784 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z401 u68 68),(R Z4116 u76 76),(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5307,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u49 Z2510 49),(R Z6296 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,(R Z6979 u28 28),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z648 79),Z4712,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1819,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1819,Z1819⟩,⟨Z2670,(R Z6460 u28 28),Z2670,Z2670⟩,⟨Z3325,(R Z7336 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4871 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2064,(R Z5959 u68 68),Z2064,Z2064⟩,⟨Z2859,Z6600,Z2859,Z2859⟩,⟨Z3616,(R Z7535 u88 88),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R Z7542 u88 88),(R u1 Z8 1)⟩,⟨(R u86 (R u82 Z902 82) 86),Z4877,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5970 u68 68),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2875,Z6618,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z207 1),Z3816,(R Z7717 u30 30),(R u1 Z207 1)⟩,⟨(R Z1154 u31 31),Z5098,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2319,Z6100,Z2319,Z2319⟩,⟨(R u127 Z3061 127),(R (R Z6796 u68 68) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R Z4136 u90 90),Z406,Z406⟩,⟨Z1447,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2517 49),(R Z6308 u30 30),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3220,Z6992,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z660 79),(R Z4733 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1828,(R (R Z5621 u38 38) u102 102),Z1828,Z1828⟩,⟨Z2682,(R Z6480 u28 28),Z2682,Z2682⟩,⟨Z3352,(R Z7350 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R Z7566 u88 88),Z35⟩,⟨Z960,(R (R Z4923 u76 76) u90 90),Z960,Z960⟩,⟨(R u106 Z2116 106),(R Z5994 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2909 u88 88),Z6664,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z269 u38 38),Z3860,Z7768,(R Z269 u38 38)⟩,⟨(R u32 Z1202 32),(R (R Z5161 u38 38) u102 102),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2351,Z6139,Z2351,Z2351⟩,⟨Z3106,(R (R Z6826 u28 28) u68 68),Z3106,Z3106⟩⟩,⟨⟨Z455,(R Z4332 u100 100),Z455,Z455⟩,⟨(R u86 Z1535 86),(R (R Z5475 u38 38) u102 102),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2542 49),(R (R Z6354 u28 28) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3239 63),(R Z7094 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z715,Z4764,Z715,Z715⟩,⟨Z1912,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1912,Z1912⟩,⟨(R u49 Z2712 49),(R Z6508 u30 30),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3437,(R Z7426 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R (R Z7635 u28 28) u30 30),(R u1 Z91 1)⟩,⟨(R u82 Z1000 82),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6023 u68 68),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u113 Z2953 113),Z6710,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3886,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5218,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2390,(R Z6238 u88 88),Z2390,Z2390⟩,⟨(R u63 Z3128 63),(R Z6855 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4436 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5508,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2594,(R Z6390 u88 88),Z2594,Z2594⟩,⟨(R u127 Z3260 127),Z7142,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4804 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2004,(R (R Z5792 u38 38) u102 102),Z2004,Z2004⟩,⟨(R (R Z2777 u22 22) u38 38),Z6543,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3506,(R (R (R Z7501 u28 28) u30 30) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z154,Z3760,(R Z7660 u28 28),Z154⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5032 u76 76),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u108 Z2224 108),Z6062,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u106 Z3003 106),(R Z6747 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z359,(R (R Z4068 u76 76) u90 90),Z359,Z359⟩,⟨Z1370,(R Z5274 u100 100),Z1370,Z1370⟩,⟨(R Z2476 u44 44),Z6278,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3188,(R Z6955 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z4616 u38 38) u102 102),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1788,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1788,Z1788⟩,⟨Z2645,Z6440,Z2645,Z2645⟩,⟨(R u127 Z3295 127),(R Z7311 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4832,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2037,(R (R Z5814 u38 38) u102 102),Z2037,Z2037⟩,⟨Z2829,Z6576,Z2829,Z2829⟩,⟨Z3575,(R (R Z7520 u30 30) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z7548 u88 88),(R u1 Z18 1)⟩,⟨Z917,Z4892,Z917,Z917⟩,⟨(R (R Z2082 u100 100) u102 102),(R (R Z5975 u68 68) u88 88),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z2883,Z6624,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z225 65),Z3826,(R Z7729 u30 30),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R (R Z5105 u90 90) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2330,Z6111,Z2330,Z2330⟩,⟨Z3071,(R (R Z6800 u68 68) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),Z4172,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5428 u90 90),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2525 113),Z6316,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3224,(R Z7054 u88 88),Z3224,Z3224⟩⟩,⟨⟨Z678,(R (R Z4741 u76 76) u100 100),Z678,Z678⟩,⟨Z1837,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1837,Z1837⟩,⟨Z2691,(R Z6487 u28 28),Z2691,Z2691⟩,⟨Z3378,(R (R Z7400 u30 30) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R Z7581 u30 30),(R u1 Z40 1)⟩,⟨(R Z964 u81 81),(R Z4934 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2135,(R Z5999 u68 68),Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z6672,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3866,Z7852,(R (R Z273 u22 22) u38 38)⟩,⟨Z1238,Z5166,Z1238,Z1238⟩,⟨(R (R Z2369 u38 38) u42 42),Z6148,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3110,(R (R Z6832 u30 30) u68 68),Z3110,Z3110⟩⟩,⟨⟨Z465,Z4360,Z465,Z465⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5479 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z6360 u30 30) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3248 127),(R Z7117 u28 28),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,(R Z4770 u90 90),Z719,Z719⟩,⟨(R Z1920 u102 102),(R (R (R Z5759 u38 38) u100 100) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2732 113),(R Z6522 u30 30),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3454,(R Z7433 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R (R Z7641 u28 28) u30 30),(R u1 Z104 1)⟩,⟨Z1023,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z1023,Z1023⟩,⟨(R u106 Z2182 106),Z6031,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2961,(R (R Z6717 u68 68) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z3992,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1298,(R (R Z5225 u90 90) u100 100),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6248 u28 28),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3153 127),(R Z6887 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4500,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2598 49),(R Z6396 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3266 63),Z7156,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4811,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2010,(R (R Z5802 u38 38) u102 102),Z2010,Z2010⟩,⟨(R u86 Z2783 86),Z6555,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3524,(R (R Z7505 u28 28) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3764,(R Z7683 u28 28),Z160⟩,⟨(R u86 Z1111 86),(R Z5054 u76 76),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u108 Z2274 108),Z6076,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3018,(R (R Z6768 u30 30) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z369,(R (R (R Z4087 u38 38) u76 76) u102 102),Z369,Z369⟩,⟨Z1388,(R (R Z5280 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u108 Z2491 108),Z6284,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R Z3200 u30 30),Z6970,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),Z4680,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,(R Z5565 u90 90),Z1809,Z1809⟩,⟨Z2661,(R (R Z6450 u28 28) u30 30),Z2661,Z2661⟩,⟨Z3317,(R Z7317 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2047,Z5828,Z2047,Z2047⟩,⟨(R u127 Z2841 127),Z6588,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3591,(R Z7524 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R Z7554 u88 88),(R u65 Z23 65)⟩,⟨Z940,Z4900,Z940,Z940⟩,⟨(R Z2105 u42 42),(R (R Z5982 u28 28) u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2891,Z6640,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z233 65),Z3831,Z7737,(R u65 Z233 65)⟩,⟨(R u32 Z1187 32),(R (R Z5129 u38 38) u102 102),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2340,Z6120,Z2340,Z2340⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6805 u68 68) u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4196,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,(R (R Z5445 u38 38) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2530 113),Z6336,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3228,Z7081,Z3228,Z3228⟩⟩,⟨⟨Z689,(R Z4747 u76 76),Z689,Z689⟩,⟨Z1886,(R (R Z5677 u38 38) u102 102),Z1886,Z1886⟩,⟨(R Z2697 u100 100),(R Z6492 u28 28),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3395,(R Z7405 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3694,Z7598,(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z969 u81 81),(R Z4958 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z6007 u68 68),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u49 Z2929 49),Z6696,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z284,Z3875,Z284,Z284⟩,⟨Z1254,Z5189,Z1254,Z1254⟩,⟨(R u106 Z2375 106),Z6160,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u108 Z3114 108),(R Z6841 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4392 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32),Z5495,(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32)⟩,⟨(R u113 Z2570 113),(R Z6367 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3252 127),(R Z7121 u30 30),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z723,Z4780,Z723,Z723⟩,⟨Z1978,(R Z5779 u100 100),Z1978,Z1978⟩,⟨(R u113 Z2743 113),(R Z6530 u30 30),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3460,Z7458,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R Z7648 u28 28),(R u65 Z129 65)⟩,⟨(R u86 Z1051 86),(R (R Z5020 u76 76) u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2204,Z6042,Z2204,Z2204⟩,⟨Z2978,(R Z6722 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z341 79),Z4020,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R Z5232 u90 90),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6254,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3164 127),(R Z6920 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4560 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u42 42),(R (R Z5548 u90 90) u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2622 113),(R Z6404 u28 28),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3270 63),Z7172,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4816 u90 90) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2024,(R (R Z5806 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u86 Z2794 86),Z6560,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3546,(R (R Z7510 u28 28) u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z165,Z3774,(R Z7693 u30 30),Z165⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5063 u100 100),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2300,Z6088,Z2300,Z2300⟩,⟨(R u63 Z3025 63),(R (R Z6779 u68 68) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z383,(R Z4104 u76 76),Z383,Z383⟩,⟨Z1393,(R (R Z5284 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u108 Z2498 108),Z6290,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3210,(R Z6974 u28 28),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z645 79),Z4696,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1814 u100 100),(R Z5585 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2667,(R Z6456 u28 28),Z2667,Z2667⟩,⟨Z3321,(R (R Z7332 u28 28) u30 30),Z3321,Z3321⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4866 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z2051 u38 38),Z5951,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z2850 127),Z6595,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3613,(R Z7529 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7562 u88 88),(R u65 Z28 65)⟩,⟨Z950,(R (R (R Z4912 u38 38) u76 76) u102 102),Z950,Z950⟩,⟨(R u106 Z2110 106),(R (R Z5988 u30 30) u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2902,Z6648,Z2902,Z2902⟩⟩,⟨⟨Z244,Z3848,Z7751,Z244⟩,⟨(R u32 Z1191 32),(R Z5154 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2344,Z6131,Z2344,Z2344⟩,⟨Z3099,(R (R Z6820 u28 28) u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z447 65),Z4240,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1496,(R Z5467 u100 100),Z1496,Z1496⟩,⟨(R u113 Z2535 113),Z6343,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3234 63),(R Z7088 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z697 u30 30),Z4753,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1894 u38 38),Z5694,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2701 49),(R Z6499 u30 30),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3432,(R Z7410 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3701,Z7631,(R u82 (R u65 Z71 65) 82)⟩,⟨Z980,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z980,Z980⟩,⟨(R u106 Z2172 106),(R Z6018 u68 68),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2943 113),Z6703,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3881,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1274,(R Z5212 u100 100),Z1274,Z1274⟩,⟨(R u106 Z2381 106),Z6167,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3124,(R Z6847 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4408 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5504,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6376 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3256 127),(R Z7127 u30 30),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4799 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1996,(R Z5787 u100 100),Z1996,Z1996⟩,⟨Z2753,Z6536,Z2753,Z2753⟩,⟨Z3498,(R Z7494 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z147,Z3749,(R Z7652 u28 28),Z147⟩,⟨(R u86 Z1058 86),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2214 u44 44),Z6052,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2992,(R (R Z6737 u30 30) u68 68),Z2992,Z2992⟩⟩,⟨⟨Z349,Z4044,Z349,Z349⟩,⟨(R (R Z1363 u28 28) u31 31),Z5254,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2454,Z6264,Z2454,Z2454⟩,⟨Z3177,(R (R Z6947 u28 28) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z586 u28 28),(R (R Z4592 u38 38) u102 102),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1770,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2633 113),Z6412,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7307 u88 88),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4822 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2029,(R (R Z5810 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z6566,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3564,(R (R Z7514 u30 30) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3810,(R Z7708 u30 30),(R u1 Z199 1)⟩,⟨Z1130,(R Z5088 u90 90),Z1130,Z1130⟩,⟨Z2313,Z6095,Z2313,Z2313⟩,⟨(R u127 Z3050 127),(R Z6790 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4120 u76 76),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5308,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2511 49),Z6298,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3215,(R Z6980 u28 28),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),Z4716,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1821,(R Z5611 u100 100),Z1821,Z1821⟩,⟨Z2671,(R Z6462 u28 28),Z2671,Z2671⟩,⟨Z3326,(R Z7340 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4872 u38 38) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2065,(R Z5960 u68 68),Z2065,Z2065⟩,⟨Z2860,Z6607,Z2860,Z2860⟩,⟨Z3617,(R Z7536 u88 88),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3633,(R Z7543 u88 88),(R u1 Z9 1)⟩,⟨(R u86 (R u82 Z903 82) 86),Z4881,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5971 u68 68),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2878,Z6619,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z211 1),Z3817,(R Z7719 u30 30),(R u1 Z211 1)⟩,⟨Z1167,Z5099,Z1167,Z1167⟩,⟨Z2326,Z6106,Z2326,Z2326⟩,⟨(R u127 Z3062 127),(R (R Z6797 u68 68) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4152 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1468 u30 30) u31 31),(R Z5423 u90 90),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R u49 Z2518 49),Z6310,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3221,Z6998,Z3221,Z3221⟩⟩,⟨⟨Z669,(R Z4734 u76 76),Z669,Z669⟩,⟨Z1830,(R (R Z5622 u38 38) u102 102),Z1830,Z1830⟩,⟨Z2684,(R Z6482 u28 28),Z2684,Z2684⟩,⟨Z3357,Z7359,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R (R Z7567 u28 28) u30 30),(R u1 Z36 1)⟩,⟨Z961,(R (R Z4927 u76 76) u100 100),Z961,Z961⟩,⟨Z2122,(R Z5995 u68 68),Z2122,Z2122⟩,⟨(R Z2910 u88 88),Z6667,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3861,Z7779,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1205 u22 22),(R (R Z5162 u38 38) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2352,Z6140,Z2352,Z2352⟩,⟨(R u108 Z3107 108),(R (R Z6827 u28 28) u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z459,Z4340,Z459,Z459⟩,⟨Z1536,(R (R Z5476 u38 38) u102 102),Z1536,Z1536⟩,⟨(R u49 Z2543 49),(R (R Z6356 u28 28) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3241 63),Z7106,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z716,Z4765,Z716,Z716⟩,⟨Z1917,(R (R (R Z5756 u38 38) u100 100) u102 102),Z1917,Z1917⟩,⟨(R u49 Z2719 49),(R Z6512 u30 30),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3439,(R Z7427 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,(R (R Z7636 u28 28) u30 30),(R u1 Z92 1)⟩,⟨Z1005,(R Z4987 u76 76),Z1005,Z1005⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z6024 u68 68),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u113 Z2955 113),Z6711,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3976 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5219,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u106 Z2393 106),(R Z6240 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3140 63),(R Z6866 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4456,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2595 49),(R Z6391 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3261 127),Z7144,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4807,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2006,(R (R Z5793 u38 38) u102 102),Z2006,Z2006⟩,⟨(R (R Z2778 u22 22) u38 38),Z6544,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3510,(R (R Z7502 u28 28) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z156,Z3761,(R Z7670 u28 28),Z156⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5043 u76 76),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2241,Z6063,Z2241,Z2241⟩,⟨(R u106 Z3005 106),(R Z6764 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z364,(R Z4072 u76 76),Z364,Z364⟩,⟨Z1371,(R Z5276 u100 100),Z1371,Z1371⟩,⟨(R Z2477 u44 44),Z6280,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3189,(R Z6956 u88 88),Z3189,Z3189⟩⟩,⟨⟨Z618,(R (R Z4617 u38 38) u102 102),Z618,Z618⟩,⟨Z1789,(R Z5560 u90 90),Z1789,Z1789⟩,⟨Z2647,Z6442,Z2647,Z2647⟩,⟨(R u127 Z3296 127),(R Z7313 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4835,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2038,(R (R Z5815 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u127 Z2834 127),Z6579,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3578,(R (R Z7521 u30 30) u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7549 u88 88),(R u65 Z19 65)⟩,⟨Z922,Z4893,Z922,Z922⟩,⟨Z2083,(R (R Z5976 u68 68) u88 88),Z2083,Z2083⟩,⟨Z2884,Z6628,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z226 65),Z3828,(R Z7730 u30 30),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z5106 u38 38) u90 90) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2331,Z6112,Z2331,Z2331⟩,⟨Z3073,(R (R Z6802 u68 68) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z423 1),Z4176,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1478,(R Z5430 u90 90),Z1478,Z1478⟩,⟨(R u113 Z2526 113),Z6320,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3225,(R Z7057 u30 30),Z3225,Z3225⟩⟩,⟨⟨Z682,(R (R (R Z4742 u38 38) u76 76) u102 102),Z682,Z682⟩,⟨(R Z1843 u44 44),(R Z5668 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2694 u100 100),(R Z6488 u28 28),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3380,(R Z7401 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R Z7587 u30 30),(R u1 Z42 1)⟩,⟨(R Z965 u81 81),(R (R Z4952 u76 76) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6000 u68 68),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u49 Z2921 49),Z6691,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z275,Z3868,Z275,Z275⟩,⟨Z1239,Z5168,Z1239,Z1239⟩,⟨(R (R Z2370 u38 38) u42 42),Z6155,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u108 Z3111 108),(R (R Z6835 u30 30) u68 68),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z471,(R (R Z4384 u90 90) u100 100),Z471,Z471⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5480 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6362 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3249 127),(R Z7118 u30 30),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z720,Z4771,Z720,Z720⟩,⟨(R Z1922 u102 102),(R (R (R Z5760 u38 38) u100 100) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2733 113),(R Z6524 u30 30),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3455,(R Z7436 u30 30),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R (R Z7642 u28 28) u30 30),(R u65 Z126 65)⟩,⟨Z1038,(R (R Z5015 u76 76) u100 100),Z1038,Z1038⟩,⟨(R u106 Z2187 106),Z6032,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2965,(R (R Z6719 u28 28) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),(R Z3996 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R (R Z1309 u18 18) u28 28) u30 30),(R (R (R Z5226 u38 38) u90 90) u102 102),(R (R (R Z1309 u18 18) u28 28) u30 30),(R (R (R Z1309 u18 18) u28 28) u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6250 u30 30),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3154 127),(R Z6890 u30 30),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4553 u38 38) u100 100) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5543 u90 90) u100 100),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2609 49),(R Z6399 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3267 63),Z7157,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4812,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2015,(R (R Z5803 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u86 Z2788 86),Z6556,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3525,(R (R Z7506 u28 28) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z161,Z3765,(R Z7685 u28 28),Z161⟩,⟨(R u86 Z1112 86),(R Z5055 u76 76),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6079,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3019 63),(R Z6769 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z372,(R (R (R Z4088 u38 38) u76 76) u102 102),Z372,Z372⟩,⟨Z1389,(R (R Z5281 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u108 Z2492 108),Z6286,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R Z3201 u30 30),(R (R Z6971 u28 28) u30 30),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z632 15),Z4684,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1810,(R Z5574 u90 90),Z1810,Z1810⟩,⟨Z2664,(R (R Z6452 u28 28) u30 30),Z2664,Z2664⟩,⟨Z3318,(R Z7318 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z765 15),(R Z4862 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2048,Z5853,Z2048,Z2048⟩,⟨(R u127 Z2846 127),Z6590,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3593,(R Z7525 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z7555 u88 88),(R u65 Z24 65)⟩,⟨Z941,Z4901,Z941,Z941⟩,⟨(R Z2107 u42 42),(R (R Z5984 u28 28) u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2896,Z6643,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z237 65),Z3832,Z7738,(R u65 Z237 65)⟩,⟨Z1188,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1188,Z1188⟩,⟨Z2341,(R Z6122 u28 28),Z2341,Z2341⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6817 u68 68),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4216 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,Z5450,Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6338,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3229,(R (R Z7083 u28 28) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R Z692 u30 30),(R Z4748 u76 76),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1891,(R (R Z5678 u38 38) u102 102),Z1891,Z1891⟩,⟨(R Z2698 u100 100),(R Z6494 u30 30),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3397,(R Z7407 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,Z7604,(R u65 Z68 65)⟩,⟨Z970,(R Z4962 u76 76),Z970,Z970⟩,⟨(R u106 Z2169 106),(R Z6008 u68 68),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u49 Z2930 49),Z6699,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3878,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1259,Z5190,Z1259,Z1259⟩,⟨Z2377,Z6163,Z2377,Z2377⟩,⟨(R u108 Z3116 108),(R Z6844 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4397 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),Z5496,(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6368 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3253 127),(R Z7124 u30 30),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4781,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1981,(R Z5783 u100 100),Z1981,Z1981⟩,⟨(R u113 Z2744 113),(R Z6531 u30 30),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3463,(R (R Z7489 u28 28) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R Z7649 u28 28),(R u65 Z130 65)⟩,⟨(R u86 Z1052 86),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2209,(R Z6046 u88 88),Z2209,Z2209⟩,⟨(R Z2986 u42 42),(R Z6728 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z4028,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R (R Z5238 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6255,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3165 127),Z6929,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4572 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5550 u90 90) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2623 113),(R Z6407 u30 30),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7293 u88 88),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2025,(R (R Z5807 u38 38) u102 102),Z2025,Z2025⟩,⟨(R u86 Z2797 86),Z6562,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3547,(R (R Z7511 u28 28) u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z167,Z3793,(R Z7694 u30 30),Z167⟩,⟨(R u86 Z1122 86),(R (R Z5064 u38 38) u102 102),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2302,Z6090,Z2302,Z2302⟩,⟨(R u63 Z3037 63),(R (R Z6781 u28 28) u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z394,(R Z4108 u76 76),Z394,Z394⟩,⟨Z1429,Z5289,Z1429,Z1429⟩,⟨Z2504,Z6291,Z2504,Z2504⟩,⟨Z3211,(R Z6975 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z646 79),Z4704,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1815 u100 100),(R (R Z5589 u38 38) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2668,(R Z6458 u28 28),Z2668,Z2668⟩,⟨Z3323,(R Z7333 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4868 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2052 u38 38),(R Z5954 u68 68),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z2852 127),Z6596,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3614,(R Z7530 u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3665,(R Z7563 u88 88),(R u65 Z30 65)⟩,⟨Z951,(R Z4915 u76 76),Z951,Z951⟩,⟨(R u106 Z2112 106),(R Z5990 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2906,Z6659,Z2906,Z2906⟩⟩,⟨⟨Z247,Z3854,Z7763,Z247⟩,⟨Z1192,(R (R Z5157 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2345,Z6132,Z2345,Z2345⟩,⟨(R u108 Z3100 108),(R (R Z6821 u28 28) u68 68),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4244,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1497,(R Z5469 u100 100),Z1497,Z1497⟩,⟨(R u113 Z2537 113),Z6344,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3235 63),(R Z7091 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z702,(R Z4758 u100 100),Z702,Z702⟩,⟨(R Z1896 u38 38),Z5700,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6500 u30 30),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3433,Z7422,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3703,Z7632,Z88⟩,⟨Z989,(R (R Z4976 u76 76) u90 90),Z989,Z989⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6019 u68 68),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u113 Z2946 113),Z6704,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1277,(R (R Z5213 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2384,Z6168,Z2384,Z2384⟩,⟨(R u63 Z3125 63),(R Z6849 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,(R Z4412 u90 90),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5505,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6379 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3257 127),Z7128,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4800,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2001,(R Z5788 u100 100),Z2001,Z2001⟩,⟨Z2755,Z6538,Z2755,Z2755⟩,⟨Z3500,(R Z7498 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z149,Z3756,(R Z7653 u28 28),Z149⟩,⟨(R u86 Z1059 86),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u108 Z2217 108),(R Z6054 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u106 Z2994 106),(R Z6738 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z353,(R Z4052 u76 76),Z353,Z353⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5268 u38 38) u100 100) u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2468,Z6268,Z2468,Z2468⟩,⟨Z3182,(R (R Z6948 u30 30) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4600 u38 38) u102 102),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1783,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2634 113),Z6416,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3291 127),(R (R Z7308 u28 28) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4823 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2030,(R (R Z5811 u38 38) u102 102),Z2030,Z2030⟩,⟨(R u63 Z2815 63),Z6567,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3566,(R (R Z7515 u30 30) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3811,(R Z7714 u30 30),(R u1 Z200 1)⟩,⟨Z1142,(R Z5092 u100 100),Z1142,Z1142⟩,⟨Z2314,Z6096,Z2314,Z2314⟩,⟨(R u127 Z3051 127),(R (R Z6793 u68 68) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4129,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5309,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2514 49),(R Z6302 u28 28),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3216,(R Z6982 u30 30),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z657 79),Z4720,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1822,(R Z5613 u100 100),Z1822,Z1822⟩,⟨Z2673,(R Z6467 u28 28),Z2673,Z2673⟩,⟨Z3327,(R Z7341 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4873 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2066,(R Z5966 u68 68),Z2066,Z2066⟩,⟨Z2870,Z6608,Z2870,Z2870⟩,⟨Z3618,(R Z7537 u88 88),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33906 ok33906)
