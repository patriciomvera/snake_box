import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s35104 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 1062930883168501780) (lf 57349)) (node (lf 7046750245) (lf 1135039058432458864) (lf 120953259130940) (lf 7046750245)) (node (lf 8486430125394151096454) (lf 113255335444524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 1004410481391730744) (lf 7315742795) (lf 7315742795))) (node (node (lf 1663115) (lf 3539297) (lf 7969903257133114802212) (lf 1663115)) (node (lf 92487031301390908245950482) (lf 9150485859658302554128) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583948817) (lf 1135006070466052148) (lf 7583948817) (lf 7583948817)) (node (lf 16577880243) (lf 1062972122370768988) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771907383428) (lf 981874338628845584) (lf 801734199140040746) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 109956800512024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1135017065582329928) (lf 5973401673) (lf 5973401673)) (node (lf 16980598971) (lf 882806686598234120) (lf 16980598971) (lf 16980598971))) (node (node (lf 516123) (lf 837768497676632116) (lf 990889781536456754) (lf 516123)) (node (lf 35738221977629) (lf 7896107269240841109532) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337443753328672) (lf 972882532805312532) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 17248952513) (lf 7969741118750436147220) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335431) (lf 3408193) (lf 6789167521225479897124) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 702640709660016656) (lf 945863680867319876) (lf 90068884478223274941366282)) (node (lf 48933166948361) (lf 1135039055815114796) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930605) (lf 122608834625596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301723147) (lf 3285391) (lf 90167738957860) (lf 5301723147)) (node (lf 33538930286643) (lf 85764859985944) (lf 33538930286643) (lf 33538930286643)) (node (lf 1089988771729391762) (lf 9298023804341949300790) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676543674628493180980) (lf 945837291111350280) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13745439023113) (lf 10939432984) (lf 7453367404769078444074) (lf 13745439023113)) (node (lf 35737953542169) (lf 981902372551442456) (lf 35737953542169) (lf 35737953542169)) (node (lf 136354006221000) (lf 1117010363385823316) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792889672658419772) (lf 129749620326408) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1564815) (lf 1080963977066709046) (lf 8117450199120411656248) (lf 1564815)) (node (lf 516143) (lf 9150666010240467468316) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 882810541331480612) (lf 1990887) (lf 1990887)) (node (lf 3227925) (lf 7231925398996240449556) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1613957) (lf 3162443) (lf 801730901410463780) (lf 1613957)) (node (lf 1351139265865949220) (lf 79170474704912) (lf 1062958371496099910) (lf 1351139265865949220)) (node (lf 12175328519691862294538) (lf 9298059828740921819182) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584211023) (lf 122608700686404) (lf 7584211023) (lf 7584211023))) (node (node (lf 1187983) (lf 3449251) (lf 8117396146029278461990) (lf 1187983)) (node (lf 33538661720085) (lf 117653515894808) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327403610181) (lf 9298059835337991585850) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 90166933094408) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644179) (lf 1080971123422527516) (lf 990885384295252010) (lf 3959644179)) (node (lf 136352328261814) (lf 85767544471580) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733439131) (lf 105014769303560) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 972892974139195400) (lf 974959) (lf 974959))) (node (node (lf 303139) (lf 963877535526600768) (lf 972878681561825336) (lf 303139)) (node (lf 581699) (lf 1116991671687872556) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1004403883113906214) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 891794094777925652) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1140924423) (lf 3408215) (lf 90166933291044) (lf 1140924423)) (node (lf 131403384971431) (lf 8855247882485865283600) (lf 1062968267100749912) (lf 131403384971431)) (node (lf 129757137682628) (lf 8855301945472603127860) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584194665) (lf 972892981051457618) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161436819) (lf 3506559) (lf 8707745999584586399782) (lf 14161436819)) (node (lf 1499191) (lf 100061195714584) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 1080969471202066496) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 93462515236872) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10478020867438799962132) (lf 136352529055788) (lf 97864319991858) (lf 10478020867438799962132)) (node (lf 855786745484361882) (lf 7084369465202851627036) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718605853) (lf 12818743304) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 6272631656766815633428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1026919682161262724) (lf 113255335444547) (lf 107759924707388) (lf 1026919682161262724)) (node (lf 1630279) (lf 1116994970222805036) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 122606955954218) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 891794097059708948) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548869) (lf 3522871) (lf 6567788577942053109796) (lf 548869)) (node (lf 3825508361) (lf 810727101253746704) (lf 7785480252) (lf 3825508361)) (node (lf 4899528773) (lf 1135020364117164076) (lf 4899528773) (lf 4899528773)) (node (lf 16846266603) (lf 1004418177973239864) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3260771) (lf 7969939285930133831716) (lf 13624500363)) (node (lf 100617462112403) (lf 9150512881256066826256) (lf 100617462112403) (lf 100617462112403)) (node (lf 925713) (lf 9150566944242804670516) (lf 925713) (lf 925713)) (node (lf 1126035163082014898) (lf 12818743400) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 98966516703364) (lf 1134996725959720976) (lf 7305739408983605051434) (lf 98966516703364)) (node (lf 9076653868811560468630) (lf 1117002666804314136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882073) (lf 9298239987019668127816) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250171) (lf 972878680487821320) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319067) (lf 963869287243235380) (lf 97864320352306) (lf 1319067)) (node (lf 68723839311901) (lf 9298059818845317169180) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 1062954525352886292) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 747678909788897300) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3522881) (lf 7453250307880231714852) (lf 1597579)) (node (lf 837765199679471754) (lf 7379400270195359711248) (lf 972885278631592004) (lf 837765199679471754)) (node (lf 7047028745) (lf 810743596075876398) (lf 7047028745) (lf 7047028745)) (node (lf 13429788193594314407980) (lf 12818645052) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9731956871) (lf 3457393) (lf 765703203097755686) (lf 9731956871)) (node (lf 33538661834789) (lf 85767544340504) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972369477) (lf 1080963973643927606) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 1062930883167813640) (lf 8121147495) (lf 8121147495))) (node (node (lf 48932092846101) (lf 131954482479128) (lf 8707746001783609655338) (lf 48932092846101)) (node (lf 66524279119897) (lf 1080983764853276696) (lf 66524279119897) (lf 66524279119897)) (node (lf 136354006221000) (lf 1135026961187029076) (lf 136354006221000) (lf 136354006221000)) (node (lf 139105067180253) (lf 945863679390810120) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214830097) (lf 878307492936286266) (lf 7969885253729721565240) (lf 2214830097)) (node (lf 1564847) (lf 864786790262095916) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 909832139095752740) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 8707664924895688933396) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3178833) (lf 7453313358275015016484) (lf 1105927)) (node (lf 61026049810447) (lf 1116971880478507024) (lf 8117540285406610391122) (lf 61026049810447)) (node (lf 15772377291) (lf 1080959575597416494) (lf 15772377291) (lf 15772377291)) (node (lf 16175194347) (lf 122608700784708) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812111379) (lf 3219847) (lf 882796790993616934) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 95663149137944) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 9298276008120105762874) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 801731996492808200) (lf 2039929) (lf 2039929))) (node (node (lf 12550643867) (lf 98966985670700) (lf 828760191998033970) (lf 12550643867)) (node (lf 33539064487963) (lf 1116978477548273692) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003407790235) (lf 107764957872136) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 115456506216456) (lf 2105583) (lf 2105583))) (node (node (lf 1351843) (lf 1080971125838446656) (lf 8707854095871248138296) (lf 1351843)) (node (lf 1630403) (lf 900819985864507436) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1004413778718703654) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 990873288056471572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4899086345) (lf 3391835) (lf 7748515306650433257508) (lf 4899086345)) (node (lf 16174817455) (lf 9150404794865009737744) (lf 129750157590632) (lf 16174817455)) (node (lf 131405532717255) (lf 900818887158333492) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952557) (lf 1062972121699680338) (lf 17248952557) (lf 17248952557))) (node (node (lf 46731190542357) (lf 89619861700624) (lf 909818391979180070) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 864793387331960856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415255) (lf 9150666030031676768320) (lf 135804250415255) (lf 135804250415255)) (node (lf 140754200477880) (lf 972870983906312200) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10478164998020038606868) (lf 810743601377476654) (lf 7969876243231931924530) (lf 10478164998020038606868)) (node (lf 9224227823600260169882) (lf 837755298235498524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 860280997248581652) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067521) (lf 7231862348601457147924) (lf 8658067521) (lf 8658067521))) (node (node (lf 56628540203047) (lf 1080977173353726030) (lf 108858631045180) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 105558753935404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 1004411580500721714) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 909808496374530068) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 7305658340891777351716) (lf 77978150488493595035746308)) (node (lf 1333122668064718884) (lf 900799095143333904) (lf 891820485338775620) (lf 1333122668064718884)) (node (lf 4899528713) (lf 136347495596076) (lf 4899528713) (lf 4899528713)) (node (lf 16040943787) (lf 101162049593400) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537279621) (lf 3211625) (lf 8117540260117842952228) (lf 10537279621)) (node (lf 102816619585683) (lf 1080943082922999824) (lf 102816619585683) (lf 102816619585683)) (node (lf 63228026216531) (lf 9298276004821570879540) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867093) (lf 738671705165299720) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838675991) (lf 95668450738200) (lf 882798990016872490) (lf 5838675991)) (node (lf 66524279136309) (lf 1080977167783411736) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 1117005965339295822) (lf 66526426865737) (lf 66526426865737)) (node (lf 68727732084845) (lf 101162854842376) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1826977) (lf 1116999922052169780) (lf 909828284765143096) (lf 1826977)) (node (lf 68723570745373) (lf 9298086840443081441308) (lf 68723570745373) (lf 68723570745373)) (node (lf 876611) (lf 860278799299035172) (lf 876611) (lf 876611)) (node (lf 3326211) (lf 7231889370199221420052) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 8707628904894762926116) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 8855139796094808195088) (lf 8707854102468317904964) (lf 8633913991695749628042)) (node (lf 118760746303684) (lf 837765193840148526) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175177963) (lf 14966227004) (lf 16175177963) (lf 16175177963))) (node (node (lf 13892706443) (lf 3178869) (lf 7231925408891845099558) (lf 13892706443)) (node (lf 64324987412517) (lf 1134992876326060056) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045651) (lf 7600923351756606799930) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986798679) (lf 801730896981164040) (lf 7986798679) (lf 7986798679))) (node (node (lf 84628054252200188107210772) (lf 783715955829489692) (lf 891806192492920874) (lf 84628054252200188107210772)) (node (lf 8120639513) (lf 1135043453861691416) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978131) (lf 9298239996915272777818) (lf 67626206978131) (lf 67626206978131)) (node (lf 140754468946140) (lf 1062957271447273480) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 4362346521) (lf 963872585778118714) (lf 909828286778523704) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 1116988373152940076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1597603) (lf 990896932388569124) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 7453313349478921994260) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617368583) (lf 3162451) (lf 8707691955289546227748) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 6715425569931664982032) (lf 990907374527807570) (lf 11142328850567594852366)) (node (lf 1663173) (lf 7084387492795500675124) (lf 1663173) (lf 1663173)) (node (lf 16040943823) (lf 108864469794886) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 3441021) (lf 91266444918822) (lf 10134659219)) (node (lf 99517816152213) (lf 927840484519739416) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 9150485886046581620800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528306077753) (lf 891803990382395400) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627467) (lf 109962102112300) (lf 882803388063383602) (lf 12550627467)) (node (lf 94902964506261946789871642) (lf 6862999529118679597084) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956933029609626) (lf 111063492804616) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 118755041148936) (lf 2056431) (lf 2056431))) (node (node (lf 1351717) (lf 927851485340483656) (lf 1062950674914705464) (lf 1351717)) (node (lf 11953940565910847266882) (lf 1080963973643681836) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 129757741613220) (lf 105014501376038) (lf 129757741613220) (lf 129757741613220)) (node (lf 3211559) (lf 7453367392674450538516) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885804043) (lf 3244381) (lf 8707745998485074772004) (lf 2885804043)) (node (lf 16107700398) (lf 7379562399781945344016) (lf 16107700398) (lf 16107700398)) (node (lf 999912930287337614) (lf 927840484922605620) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255348851) (lf 990910678095855704) (lf 8255348851) (lf 8255348851))) (node (node (lf 83418980732527781374738436) (lf 819744752043212816) (lf 972868786762481702) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 900825483422728216) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 8043708267617806041160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754200232120) (lf 828760191729549320) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10805813397) (lf 878307492130979886) (lf 882803391284674610) (lf 10805813397)) (node (lf 68723839311931) (lf 7379562406379015110684) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053766813) (lf 105013293056020) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056881) (lf 738671709728833556) (lf 1056881) (lf 1056881))) (node (node (lf 127005338427527) (lf 117660831105108) (lf 111058459639868) (lf 127005338427527)) (node (lf 113812943986823) (lf 1116998268757737516) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 97863514710066) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 945837293393559572) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 747687705076613156) (lf 1335429)) (node (lf 58827026571307) (lf 981863889643962384) (lf 8707773037675025088580) (lf 58827026571307)) (node (lf 5973286981) (lf 1135024762163740716) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 105015709433912) (lf 1941613) (lf 1941613))) (node (node (lf 85771571773572) (lf 3260781) (lf 990882084955062308) (lf 85771571773572)) (node (lf 8929043885775664726162) (lf 9298140877041540218896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133605361377491) (lf 7600923349557583544374) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389332) (lf 828743699054886920) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159239) (lf 107215269134360) (lf 990885382684377130) (lf 12282159239)) (node (lf 3825655833) (lf 119852807913496) (lf 3825655833) (lf 3825655833)) (node (lf 5973286937) (lf 9298239990318203011150) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366077) (lf 115454224334856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826971) (lf 878307492667850806) (lf 1062950674377441336) (lf 1826971)) (node (lf 95509714830349899516968988) (lf 1116978477548601372) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1990885) (lf 1004400584444756004) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 8707628896098669903892) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 7969795170742057713700) (lf 4630683653)) (node (lf 59927477723173) (lf 837748699420786704) (lf 1062957271984472132) (lf 59927477723173)) (node (lf 14497161412) (lf 7600959373956556062766) (lf 14497161412) (lf 14497161412)) (node (lf 16980517101) (lf 1004418178778546244) (lf 16980517101) (lf 16980517101))) (node (node (lf 7600842263877932630150) (lf 3342709) (lf 7231952430489609371686) (lf 7600842263877932630150)) (node (lf 64325524332597) (lf 105557411594264) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135158293) (lf 9298023806540972556346) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 891802890870751240) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 864780749122306076) (lf 8117540263416377835562) (lf 1269787)) (node (lf 136902151184565) (lf 837755296490553372) (lf 136902151184565) (lf 136902151184565)) (node (lf 12765696388745191374874) (lf 105014366601224) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056891) (lf 1062958370958917640) (lf 1056891) (lf 1056891))) (node (node (lf 10805813393) (lf 900827140743299136) (lf 945857083797553208) (lf 10805813393)) (node (lf 17248559289) (lf 900818886352863276) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 1062954526426628132) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 828743702276407316) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 909817289648865316) (lf 11208417415)) (node (lf 16040452267) (lf 7600869285471334072336) (lf 8707854113463434182744) (lf 16040452267)) (node (lf 15906611397) (lf 9297996781644673400884) (lf 15906611397) (lf 15906611397)) (node (lf 1974385) (lf 1004423676739420234) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 3359103) (lf 7748515307749944885286) (lf 12013723795)) (node (lf 101167217918100) (lf 1116991671687872536) (lf 101167217918100) (lf 101167217918100)) (node (lf 12617969311018801217558) (lf 9150512907644345892928) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 113643749955258445950943288) (lf 1062940778772611080) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 117658683621420) (lf 972875381952970802) (lf 1286173)) (node (lf 102816351084699) (lf 8855247889082935050268) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369947) (lf 122610311200776) (lf 8389369947) (lf 8389369947)) (node (lf 2023647) (lf 129749620686856) (lf 2023647) (lf 2023647))) (node (node (lf 88255274414894044026257412) (lf 981894683016511560) (lf 972885277557686332) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 900822184887795756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 882810541734133802) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 882786897804951572) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5033517067) (lf 3440993) (lf 891802893152731172) (lf 5033517067)) (node (lf 1466419) (lf 9298023783451228373008) (lf 1466419) (lf 1466419)) (node (lf 647241) (lf 963869282075836468) (lf 647241) (lf 647241)) (node (lf 8255332435) (lf 118755041148991) (lf 8255332435) (lf 8255332435))) (node (node (lf 83418980840616371656237060) (lf 878307490117713936) (lf 91267250585638) (lf 83418980840616371656237060)) (node (lf 135802102669479) (lf 1080969471201902616) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 963880277192114248) (lf 1777753) (lf 1777753)) (node (lf 8255135803) (lf 97863514603528) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 1080971124630487086) (lf 8707809056576439468082) (lf 270363)) (node (lf 33539064438813) (lf 9150449837458353291292) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 6789149498030877360148) (lf 17249050865) (lf 17249050865))) (node (node (lf 1035927981061849222) (lf 136352529055828) (lf 990910671452045372) (lf 1035927981061849222)) (node (lf 118211393151111) (lf 963880277192015916) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820872) (lf 122607492825138) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277107) (lf 972858891157831700) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 81371645935636) (lf 90117)) (node (lf 3825524745) (lf 702640708586242064) (lf 1062970465587003452) (lf 3825524745)) (node (lf 8486466154191170060422) (lf 963883575726948396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 1004411580903374904) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3162467) (lf 909817291662245924) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 9298059812248247402512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 925769) (lf 8855401024664405458996) (lf 925769) (lf 925769)) (node (lf 16846315731) (lf 122610311397468) (lf 16846315731) (lf 16846315731))) (node (node (lf 98966516703378) (lf 1080953530431176720) (lf 801734199945347114) (lf 98966516703378)) (node (lf 9076653869361651925158) (lf 963880277192015896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 9150548940839411433544) (lf 8120901719) (lf 8120901719)) (node (lf 16846315739) (lf 891813885987192840) (lf 16846315739) (lf 16846315739))) (node (node (lf 188431) (lf 900818886352986164) (lf 8707854092572713254962) (lf 188431)) (node (lf 68723839311925) (lf 8043681221830785957916) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 1004423673115541524) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 8117315071340380995604) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3440961) (lf 765702100633337892) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 6641530507245635469328) (lf 8707809066472044118084) (lf 90068884532266470469812234)) (node (lf 57729259970569) (lf 1135043453861691436) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314408036) (lf 118760074313788) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301723143) (lf 3375473) (lf 6789167522324991524902) (lf 5301723143)) (node (lf 31339638579237) (lf 837755296490422296) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089990970752647314) (lf 8855337975369133785142) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187076642734132) (lf 972858889278226440) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 18143619751945) (lf 13086916632) (lf 7748515309948968140842) (lf 18143619751945)) (node (lf 66524816023605) (lf 1080981565829988376) (lf 66524816023605) (lf 66524816023605)) (node (lf 14564376776) (lf 1135024762163740756) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672658288700) (lf 7785119752) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826959) (lf 1080971125167358006) (lf 882806689014251576) (lf 1826959)) (node (lf 1581247) (lf 9298239962830412316700) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1004410480049553444) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 7453286327881157722132) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 828752495416639524) (lf 11074183301)) (node (lf 1433647) (lf 963849490866208784) (lf 1062960569982451786) (lf 1433647)) (node (lf 14698537163) (lf 927837186387722286) (lf 14698537163) (lf 14698537163)) (node (lf 7584210991) (lf 1062957277017636932) (lf 7584210991) (lf 7584210991))) (node (node (lf 1319057) (lf 3506553) (lf 828753597881057318) (lf 1319057)) (node (lf 64325524299813) (lf 131948911886360) (lf 64325524299813) (lf 64325524299813)) (node (lf 48933972254741) (lf 9298086856935755857978) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 1062939679260966920) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 1116982328255512604) (lf 1062942977796407338) (lf 6107389979)) (node (lf 136352328261812) (lf 963856087935975452) (lf 136352328261812) (lf 136352328261812)) (node (lf 138003407855819) (lf 122606955347976) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889000144529899582) (lf 990907372917112840) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 319523) (lf 981890282822516800) (lf 8707836081472738623544) (lf 319523)) (node (lf 614467) (lf 1135006070465789996) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 122606687060006) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 909808493555843092) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1677795335) (lf 3424599) (lf 1062939679261163556) (lf 1677795335)) (node (lf 131403384971407) (lf 9150395787665754980368) (lf 1062970465587101788) (lf 131403384971407)) (node (lf 1695823) (lf 9150449850652492824628) (lf 1695823) (lf 1695823)) (node (lf 8657969261) (lf 115461539561554) (lf 8657969261) (lf 8657969261))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 882796794214907942) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 1080963973643681816) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 1116998268757901376) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 882798990016725000) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10478164982626875818004) (lf 138546786959395) (lf 7305793456577180106802) (lf 10478164982626875818004)) (node (lf 1126004372998078634) (lf 7084387479601361141788) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369941) (lf 860277698713649172) (lf 8389369941) (lf 8389369941)) (node (lf 8658067577) (lf 6567779561946705330196) (lf 8658067577) (lf 8658067577))) (node (node (lf 1026919682161262724) (lf 963883580894396494) (lf 909835981346619452) (lf 1026919682161262724)) (node (lf 47834058006599) (lf 1135009369000722476) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 860288695843356722) (lf 16577781927) (lf 16577781927)) (node (lf 3440941) (lf 7748542319452104507412) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 90119) (lf 3359035) (lf 6789149506826970382372) (lf 90119)) (node (lf 7046897701) (lf 819734300642705424) (lf 129750157590588) (lf 7046897701)) (node (lf 57729259987013) (lf 117653516222508) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 972882535221231672) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537279627) (lf 3309923) (lf 8117513238520078680100) (lf 10537279627)) (node (lf 133602945179827) (lf 9298086833846011674640) (lf 133602945179827) (lf 133602945179827)) (node (lf 1513271052682723344) (lf 9298140896832749518900) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 68727597867123) (lf 14966227048) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237015) (lf 89620666875928) (lf 7969822195638356869162) (lf 1237015)) (node (lf 1515577) (lf 1135017065582231576) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 963883575726997582) (lf 5973385289) (lf 5973385289)) (node (lf 16846119099) (lf 990893079265738760) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319063) (lf 981883685752750132) (lf 1062947376379822130) (lf 1319063)) (node (lf 33538661785629) (lf 927827290783072284) (lf 33538661785629) (lf 33538661785629)) (node (lf 942183) (lf 1062972117538930708) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 6567806583544469602324) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3547567) (lf 7969759141945038684196) (lf 1335443)) (node (lf 1053944579064422562) (lf 7600761199080276983824) (lf 8707836088069808390212) (lf 1053944579064422562)) (node (lf 57730333745161) (lf 9150395804158429397038) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788191944845590572) (lf 14966128700) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745239183) (lf 3482023) (lf 8707628905994274553894) (lf 11745239183)) (node (lf 33538661834773) (lf 963856087935844376) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610195) (lf 9150666024534118629430) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 81371645247496) (lf 8121147479) (lf 8121147479))) (node (node (lf 48932092846089) (lf 136352529055768) (lf 882798993238163498) (lf 48932092846089)) (node (lf 4362543129) (lf 1135026961187029016) (lf 4362543129) (lf 4362543129)) (node (lf 16644776136) (lf 1117024657037197396) (lf 16644776136) (lf 16644776136)) (node (lf 141304224653533) (lf 972885277557686280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4362346525) (lf 900827140340645946) (lf 891813888269008952) (lf 4362346525)) (node (lf 1581121) (lf 900815587817930796) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1004413778584485924) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 801722105317441556) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3211601) (lf 7969822192339821985828) (lf 1006706695)) (node (lf 61026049777679) (lf 1134986279256424464) (lf 8707836095766389784658) (lf 61026049777679)) (node (lf 14698504331) (lf 1116988373153251374) (lf 14698504331) (lf 14698504331)) (node (lf 16175194343) (lf 1004418178912763974) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 3375485) (lf 891803990382575654) (lf 3422724115)) (node (lf 93091568025198314593337364) (lf 819754091852234776) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045589) (lf 7600959383852160712768) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528440393833) (lf 828753594659684360) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127515) (lf 100066497314860) (lf 7969822200036403380274) (lf 14698127515)) (node (lf 67624059232307) (lf 1134992876326191132) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956933029675210) (lf 122608700391432) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 990910671452045320) (lf 2105567) (lf 2105567))) (node (node (lf 1368227) (lf 1116999922857476160) (lf 990893080876646456) (lf 1368227)) (node (lf 1663171) (lf 927841584031383596) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1004418176765280294) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 81370840268820) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899151881) (lf 3440987) (lf 7969876235535350530084) (lf 4899151881)) (node (lf 16174669969) (lf 7084387473004291375120) (lf 16174669969) (lf 16174669969)) (node (lf 113813078204559) (lf 7896107282434980642868) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541484) (lf 115456506216511) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 46732801155093) (lf 783715955024183312) (lf 945847188192903206) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 102260219002904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 9298239982621621616704) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315055288) (lf 93465468026888) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10478164998020239958036) (lf 819750800632234030) (lf 8117450195821876772914) (lf 10478164998020239958036)) (node (lf 35738222026805) (lf 8855274910680699322396) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492372788973043740) (lf 1004396185324437524) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8658034801) (lf 7453223277486374420500) (lf 8658034801) (lf 8658034801))) (node (node (lf 88859811120685952352403462) (lf 1117005968225271886) (lf 1062958370958917692) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 963875879145439276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032807) (lf 1004418177570586674) (lf 8121032807) (lf 8121032807)) (node (lf 3408175) (lf 7969939277134040809492) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 7453232293481722200100) (lf 1106053)) (node (lf 1333122668064702472) (lf 927820693310210064) (lf 8707755023276515573828) (lf 1333122668064702472)) (node (lf 57730333745223) (lf 138546787287084) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250187) (lf 122607895380024) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187973) (lf 3178861) (lf 972867686445547556) (lf 1187973)) (node (lf 133603213631667) (lf 1116971880478834704) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222141603906) (lf 7084387493895012302902) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867061) (lf 747678904554258440) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 98966985670680) (lf 891806189405831210) (lf 5838921751)) (node (lf 4362543159) (lf 1117005965339246616) (lf 4362543159) (lf 4362543159)) (node (lf 48933972287513) (lf 1135020364117213262) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926889558125) (lf 107756703416328) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269911) (lf 1135006073083625524) (lf 972878680487854136) (lf 1269911)) (node (lf 95509714830349899919687724) (lf 963856087936303132) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 106994141370981130044981282) (lf 1004393987374891044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 7453250299084138692628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 6789203550022498926628) (lf 2483101701)) (node (lf 33538124898341) (lf 9297861653864642740240) (lf 990899677946413124) (lf 33538124898341)) (node (lf 13490503876) (lf 9297996778346138517550) (lf 13490503876) (lf 13490503876)) (node (lf 16980484331) (lf 1004411581708681284) (lf 16980484331) (lf 16980484331))) (node (node (lf 11745222791) (lf 3228021) (lf 8707664934791293583398) (lf 11745222791)) (node (lf 64324987412501) (lf 95660598984728) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995624981) (lf 864793388674187322) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 828752495148040200) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054252196339615170568) (lf 810737553593761820) (lf 909820591002435626) (lf 84628054252196339615170568)) (node (lf 106115288719541) (lf 783712100156801052) (lf 106115288719541) (lf 106115288719541)) (node (lf 50033349713947) (lf 9298276025712291807322) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910172) (lf 107759924707336) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270361) (lf 1080966176089964602) (lf 8707773031077955321912) (lf 270361)) (node (lf 11806492703664705601568) (lf 1135002771930857516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 1004423674189283364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 7748461254658811691028) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3227987) (lf 828752499174735908) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 6862999522521609830416) (lf 1062964968028962898) (lf 11142328850567594819598)) (node (lf 15906611403) (lf 837768492375031860) (lf 15906611403) (lf 15906611403)) (node (lf 16040911055) (lf 1062972120894373958) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3473789) (lf 1062940778772791334) (lf 10403094675)) (node (lf 101716973625493) (lf 98961684070424) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 9298059838636526469184) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 972868784883023880) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 109964249595948) (lf 891810587452342322) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 7084360458003596869660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 122609103093768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 120953259130888) (lf 2056415) (lf 2056415))) (node (node (lf 3557138469) (lf 927851487487967304) (lf 891820483057057852) (lf 3557138469)) (node (lf 11953868501719538221060) (lf 1116992771199516716) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 1062972118746890278) (lf 1892455) (lf 1892455)) (node (lf 3375401) (lf 7748515297854340235284) (lf 3375401) (lf 3375401)))) (node (node (node (lf 5033287691) (lf 3318163) (lf 882795694703280164) (lf 5033287691)) (node (lf 16107552912) (lf 7600923328666862616592) (lf 16107552912) (lf 16107552912)) (node (lf 1071978770998050958) (lf 8855364995867386429492) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7852679251) (lf 118760074444888) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371656237074) (lf 878301992559493136) (lf 990883184466690086) (lf 83418980840616371656237074)) (node (lf 101717107957911) (lf 927847081589604376) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 8855365006862502707272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 97860561813512) (lf 2056315) (lf 2056315))) (node (node (lf 14832378013) (lf 900827139535339566) (lf 8707755013380910923826) (lf 14832378013)) (node (lf 33539064504365) (lf 7600923335263932383260) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353181) (lf 122605479100436) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 8707601874500905631764) (lf 8657969217) (lf 8657969217))) (node (node (lf 819750800901554310) (lf 131948912214051) (lf 972892974139195452) (lf 819750800901554310)) (node (lf 127008023060679) (lf 1135012667535654956) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121098345) (lf 122607492726834) (lf 8121098345) (lf 8121098345)) (node (lf 3522863) (lf 8117540251321749930004) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 8707610890496253411364) (lf 1597573)) (node (lf 32438613270539) (lf 1080943082922508304) (lf 909834884653596740) (lf 32438613270539)) (node (lf 7047028805) (lf 1080983764853276716) (lf 7047028805) (lf 7047028805)) (node (lf 62129722712109) (lf 122607895478328) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1171471) (lf 3309933) (lf 8707854084876131860516) (lf 1171471)) (node (lf 8929061900174174208146) (lf 9150666003643397701648) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410953375891) (lf 864791189650931766) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389300) (lf 81367887151112) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642887) (lf 109964249595928) (lf 93465468174378) (lf 14429642887)) (node (lf 8120639543) (lf 131948912214040) (lf 8120639543) (lf 8120639543)) (node (lf 8120901657) (lf 9298276019115222040654) (lf 8120901657) (lf 8120901657)) (node (lf 68727329235005) (lf 118753161871368) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237135) (lf 900827140072210486) (lf 101162854875192) (lf 1237135)) (node (lf 532543) (lf 1134992876326518812) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 860288694903832612) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 765693308298412052) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 8117369123332002562084) (lf 4630814725)) (node (lf 1351112876580225060) (lf 864770297587662864) (lf 972886378143219782) (lf 1351112876580225060)) (node (lf 1663051) (lf 900815588623450158) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 1004423676336767044) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 3252619) (lf 7305739406784581795878) (lf 1187857)) (node (lf 31339638464533) (lf 109955994976280) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076869) (lf 7600959380553625829434) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130775) (lf 909817289648668680) (lf 16712130775) (lf 16712130775))) (node (node (lf 1946378251) (lf 878307490923020316) (lf 972870984980430890) (lf 1946378251)) (node (lf 105565532897460) (lf 864776894657429532) (lf 105565532897460) (lf 105565532897460)) (node (lf 12765696388745191309338) (lf 122606552645640) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1056887) (lf 108859436351496) (lf 1056887) (lf 1056887))) (node (node (lf 12953329821) (lf 927847087293972544) (lf 8707809059874974351416) (lf 12953329821)) (node (lf 17248559265) (lf 98961684070444) (lf 17248559265) (lf 17248559265)) (node (lf 7047258181) (lf 105014367256612) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 8707691946493453205524) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 945846087204700196) (lf 13355901063)) (node (lf 11745419407) (lf 810727103401459728) (lf 990910673062690904) (lf 11745419407)) (node (lf 1810629) (lf 7379562419573154644020) (lf 1810629) (lf 1810629)) (node (lf 62129856946281) (lf 111063493050442) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 3383707) (lf 7969876236634862157862) (lf 14161207443)) (node (lf 828761849185206420) (lf 1135006070465789976) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12618104419557713788950) (lf 9298086860234290741312) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 113643749955258445950812216) (lf 91267250044936) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537051025429) (lf 119857706909740) (lf 990889780730888242) (lf 33537051025429)) (node (lf 138001260109995) (lf 9150395794262824747036) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869853) (lf 12818645000) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 7785480200) (lf 2023615) (lf 2023615))) (node (node (lf 125906229436549) (lf 1080973872671359048) (lf 990899676335603772) (lf 125906229436549)) (node (lf 15369576645) (lf 927843783054671916) (lf 15369576645) (lf 15369576645)) (node (lf 6912794663) (lf 972882534281707562) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 8707745989688981749780) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1171595) (lf 3473761) (lf 8707755005684329529380) (lf 1171595)) (node (lf 32439284441139) (lf 7600959357463881646096) (lf 32439284441139) (lf 32439284441139)) (node (lf 5302198289) (lf 981883680853753908) (lf 5302198289) (lf 5302198289)) (node (lf 8255332403) (lf 118760074543192) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516339626131) (lf 900827137522073616) (lf 1062940779310055462) (lf 99516339626131)) (node (lf 100617327796375) (lf 1116998268757737496) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401685) (lf 981894675970031688) (lf 5973401685) (lf 5973401685)) (node (lf 16980599027) (lf 1062947375842476040) (lf 16980599027) (lf 16980599027))) (node (node (lf 270359) (lf 1116988376039227438) (lf 8117540267814424346674) (lf 270359)) (node (lf 68723570860077) (lf 9298023790048298139676) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 1004413777510744084) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 747678906030800916) (lf 17249050817) (lf 17249050817))) (node (node (lf 8486322024707295297670) (lf 1080981571400237142) (lf 118754235842620) (lf 8486322024707295297670)) (node (lf 127008023044231) (lf 1080973869248479276) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 105015708975160) (lf 1925227) (lf 1925227)) (node (lf 3309875) (lf 990873288862040084) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 1062930883705405460) (lf 155653)) (node (lf 7046897703) (lf 79167790186512) (lf 120954064437308) (lf 7046897703)) (node (lf 8486466157489704943750) (lf 1080977167783411756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 1004413779926663224) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3195235) (lf 8707773020082839044132) (lf 11476885643)) (node (lf 92487031319406406267060242) (lf 927820693713305616) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 598033) (lf 9150548929844295155764) (lf 598033) (lf 598033)) (node (lf 16846315699) (lf 129755190755432) (lf 16846315699) (lf 16846315699))) (node (node (lf 98966046916740) (lf 1080971122617221136) (lf 828755793951522858) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 981894675969933336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401625) (lf 9298122893429356281928) (lf 5973401625) (lf 5973401625)) (node (lf 16846315707) (lf 909828284765110280) (lf 16846315707) (lf 16846315707))) (node (node (lf 516111) (lf 900827139937992756) (lf 990889782341763122) (lf 516111)) (node (lf 35738221912093) (lf 8855337961075482624028) (lf 35738221912093) (lf 35738221912093)) (node (lf 876645) (lf 105013293416468) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 747678908983590932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3473729) (lf 7231889378995314442276) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 6862891436130552741904) (lf 945863681672626244) (lf 90068884532267569981440010)) (node (lf 7047159881) (lf 7379508373079091216430) (lf 7047159881) (lf 7047159881)) (node (lf 110016824881924623630630956) (lf 122610311200828) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301985295) (lf 3408241) (lf 765703200144965670) (lf 5301985295)) (node (lf 31339638579221) (lf 864776894657298456) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206034056095482002) (lf 9150485880549023481910) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 990873288056143880) (lf 2023543) (lf 2023543))) (node (node (lf 31337759285257) (lf 117658683621400) (lf 8117450191423830261802) (lf 31337759285257)) (node (lf 3825639449) (lf 1117010363385823256) (lf 3825639449) (lf 3825639449)) (node (lf 16644776150) (lf 1080983764853276756) (lf 16644776150) (lf 16644776150)) (node (lf 114852675792889672121417788) (lf 891820483057057800) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627507527822) (lf 1135007172595253302) (lf 8707746009480191049784) (lf 8191210140627507527822)) (node (lf 1564859) (lf 9298275991627431346204) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 891817740586237988) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 8117369114535909539860) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 7231952429390097743908) (lf 13221666949)) (node (lf 25841409253391) (lf 981863889644126224) (lf 111058459885642) (lf 25841409253391)) (node (lf 15772278987) (lf 963865983540953134) (lf 15772278987) (lf 15772278987)) (node (lf 7449731119) (lf 1062972120760156228) (lf 7449731119) (lf 7449731119))) (node (node (lf 1204243) (lf 3539321) (lf 8707691956389057855526) (lf 1204243)) (node (lf 64325524299797) (lf 136347495268376) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327403610133) (lf 1080966172667183162) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 90167738400776) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 1134996726765027356) (lf 93466273841194) (lf 10537361555)) (node (lf 1531963) (lf 981870486713892892) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 105015306240008) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 115455700910088) (lf 2105595) (lf 2105595))) (node (node (lf 352291) (lf 981891934036115520) (lf 972878682367131704) (lf 352291)) (node (lf 680003) (lf 837769590141796396) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1004410480183771174) (lf 7852564549) (lf 7852564549)) (node (lf 3522847) (lf 945837291111677972) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1677795333) (lf 3490135) (lf 90167738597412) (lf 1677795333)) (node (lf 8781505959233624260750) (lf 9297969740255699828752) (lf 120954064535644) (lf 8781505959233624260750)) (node (lf 5302214727) (lf 9298023803242437673012) (lf 5302214727) (lf 5302214727)) (node (lf 13577380161132323242088) (lf 122609640210514) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1220629) (lf 107212047581200) (lf 891803992664358950) (lf 1220629)) (node (lf 30239992635415) (lf 1116992771199516696) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 1135012667535818816) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956054201) (lf 891806189405683720) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127663781805736280084) (lf 138549404860460) (lf 7453367409167124955186) (lf 85837127663781805736280084)) (node (lf 1126004372998078618) (lf 7379535384781250838556) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241820701) (lf 1004392886789505044) (lf 6241820701) (lf 6241820701)) (node (lf 8658067569) (lf 6789140490831622602772) (lf 8658067569) (lf 8658067569))) (node (node (lf 1368103) (lf 1080977167783411747) (lf 972886377069330492) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 900825483422728236) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 122607492366386) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 909808495569223700) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 747687702123823140) (lf 155655)) (node (lf 7046733833) (lf 837748699420622864) (lf 7453376426261984362564) (lf 7046733833)) (node (lf 40136939708425) (lf 119852807913516) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 1004421476508172344) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187979) (lf 3342691) (lf 945846088681275428) (lf 1187979)) (node (lf 102816485367955) (lf 963849490866536464) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728595) (lf 9150666023434607001652) (lf 1728595) (lf 1728595)) (node (lf 66528306159701) (lf 129755190820972) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1677910035) (lf 10939105304) (lf 828755796904312874) (lf 1677910035)) (node (lf 3825655861) (lf 113255335444504) (lf 3825655861) (lf 3825655861)) (node (lf 8120901717) (lf 981897974504915022) (lf 8120901717) (lf 8120901717)) (node (lf 9298289549712696230074) (lf 101162049536008) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319055) (lf 1080971125033140276) (lf 882806686598266936) (lf 1319055)) (node (lf 68723570810925) (lf 8043708243428550230044) (lf 68723570810925) (lf 68723570810925)) (node (lf 843843) (lf 105013293514772) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 6789167512429386874900) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3178821) (lf 8117333094534983532580) (lf 1597587)) (node (lf 1053937981793255562) (lf 702640712344371216) (lf 972885279436898372) (lf 1053937981793255562)) (node (lf 119310502125765) (lf 819750795330633774) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788193594314358828) (lf 129755190755388) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892722831) (lf 3506545) (lf 765703203903062054) (lf 13892722831)) (node (lf 64325524299827) (lf 1080949679992307736) (lf 64325524299827) (lf 64325524299827)) (node (lf 48933972369429) (lf 9298276005921082507318) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 747687700647411720) (lf 8121147447) (lf 8121147447))) (node (node (lf 84626873552489231146975240) (lf 138549404860440) (lf 891806191687614506) (lf 84626873552489231146975240)) (node (lf 8120705081) (lf 1117024657037197336) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 1135039055815114836) (lf 1794139) (lf 1794139)) (node (lf 1153060609606910172) (lf 990899676335603720) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 270365) (lf 927843788759089210) (lf 8707755016679445807160) (lf 270365)) (node (lf 11806208975238779568160) (lf 95663149137964) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 945860936114782244) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 828743699323617300) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617319431) (lf 3244369) (lf 8117396144929766834212) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 6641611572038928285712) (lf 972892976018292818) (lf 11142112669538808283150)) (node (lf 8634058124478159274122) (lf 1135002771931168814) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 1004421477447696454) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570207763) (lf 3391869) (lf 909818389160493094) (lf 5570207763)) (node (lf 101716973740197) (lf 864790088797028376) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 900825484228100160) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621122665) (lf 91263491948552) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550627475) (lf 102265520603180) (lf 8707691962986127622194) (lf 12550627475)) (node (lf 67624059232299) (lf 7600842270470639566876) (lf 67624059232299) (lf 67624059232299)) (node (lf 8191345281055680184474) (lf 108864469516296) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 118754235842568) (lf 2105535) (lf 2105535))) (node (node (lf 1400995) (lf 1135012670153392192) (lf 1062950674377801784) (lf 1400995)) (node (lf 1728707) (lf 100061195714604) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 1004421475300212774) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 1062930883168141332) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760533807327459983364) (lf 3490139) (lf 8117450188125295378468) (lf 79791760533807327459983364)) (node (lf 16174817425) (lf 837748701165731856) (lf 16174817425) (lf 16174817425)) (node (lf 131405532684431) (lf 8855337974269622157364) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990771) (lf 115461539659858) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 878297594512916496) (lf 945847188998209574) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 1116994970222805016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 9298276011418640646208) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905708208312) (lf 1062942977795899400) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10537361557) (lf 837765199141748782) (lf 882803390479368242) (lf 10537361557)) (node (lf 35738222026797) (lf 9150422815860589019164) (lf 35738222026797) (lf 35738222026797)) (node (lf 16980353243) (lf 1004400583371014164) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 7748371182666264117268) (lf 1056889) (lf 1056889))) (node (node (lf 100617059360903) (lf 117653516222499) (lf 108859436351548) (lf 100617059360903)) (node (lf 118211393167559) (lf 981890277923356716) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047274569) (lf 972882534818578482) (lf 7047274569) (lf 7047274569)) (node (lf 3440943) (lf 8117513229723985657876) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 7969741127546529169444) (lf 1138821)) (node (lf 1400875) (lf 79170474541072) (lf 891820486144081988) (lf 1400875)) (node (lf 48933166964745) (lf 1080981565829988396) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846250155) (lf 1062954527768805432) (lf 16846250155) (lf 16846250155))) (node (node (lf 1286289) (lf 3195245) (lf 8707836070477622345764) (lf 1286289)) (node (lf 6863008549520194945170) (lf 1134986279256752144) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102158438002440724053245970) (lf 9297996782744185028662) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 765693303332175880) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159251) (lf 100066497314840) (lf 909820588183748650) (lf 12282159251)) (node (lf 35737953558553) (lf 1135020364117164056) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426865689) (lf 9298140911126400680014) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926889492541) (lf 108856349261832) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1269903) (lf 837769597188259894) (lf 990893079265771576) (lf 1269903)) (node (lf 95509714830349899919687708) (lf 981870486714220572) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1892581) (lf 860280998322323492) (lf 1892581) (lf 1892581)) (node (lf 3244303) (lf 8117333085738890510356) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 801730897652367396) (lf 4630585349)) (node (lf 59926403964965) (lf 810727101253910544) (lf 1062957271447568452) (lf 59926403964965)) (node (lf 118760746303684) (lf 864786791604420654) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104396091621) (lf 1004413780731969604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706439) (lf 3277173) (lf 801732000922091558) (lf 13892706439)) (node (lf 33538930286629) (lf 98959536521240) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135158341) (lf 8855301948771138011194) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 90163980304392) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107210760) (lf 819744752848519196) (lf 8707809052178392956970) (lf 84628054252200188107210760)) (node (lf 136901614297269) (lf 810733698323677212) (lf 136901614297269) (lf 136901614297269)) (node (lf 12765696388745191374922) (lf 14966128703) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139105000063196) (lf 972886377069330440) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 270353) (lf 1116994973108994106) (lf 7969939296925250109496) (lf 270353)) (node (lf 11806492703664705568800) (lf 837768490630152236) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 105014367158308) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 7969822183543728963604) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 882795691481989156) (lf 11208351879)) (node (lf 11745452199) (lf 7084360451406527102992) (lf 115456506396754) (lf 11745452199)) (node (lf 1810635) (lf 8855274923874838855732) (lf 1810635) (lf 1810635)) (node (lf 16040714415) (lf 122608835002438) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 3506557) (lf 91267250225190) (lf 12013707411)) (node (lf 828761849185206420) (lf 963869282075574296) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 47834326425623) (lf 927847081992372288) (lf 47834326425623) (lf 47834326425623)) (node (lf 66527500640313) (lf 990883183660941320) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698373275) (lf 113260637044780) (lf 909824986230259762) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 7379508363183486566428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 118760074313736) (lf 1810525) (lf 1810525)) (node (lf 2056383) (lf 1062970465587003400) (lf 2056383) (lf 2056383))) (node (node (lf 3020201989) (lf 109964249694280) (lf 909834881834975292) (lf 3020201989)) (node (lf 11953940559313576148996) (lf 1135007169977434156) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 122606687518758) (lf 7449944167) (lf 7449944167)) (node (lf 3424553) (lf 7969876226739257507860) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2885902347) (lf 3375457) (lf 7748524313849688014884) (lf 2885902347)) (node (lf 131954281660560) (lf 864770298930003984) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998018190) (lf 9150512901047276126260) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 122610042863704) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840614172431630340) (lf 837759150552727568) (lf 990883185271996454) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 105558753935384) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061472918) (lf 9150512912042392404040) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389615707) (lf 882803388063301640) (lf 8389615707) (lf 8389615707))) (node (node (lf 14832345237) (lf 95668451049518) (lf 8707773027779420438578) (lf 14832345237)) (node (lf 33539064504349) (lf 864776895999770652) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553297944732) (lf 882810540257738772) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056833) (lf 738671710534139924) (lf 1056833) (lf 1056833))) (node (node (lf 1035927981531652258) (lf 131948912214083) (lf 115455700910140) (lf 1035927981531652258)) (node (lf 118210990497927) (lf 927851479636181036) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584161865) (lf 1062947375842582578) (lf 7584161865) (lf 7584161865)) (node (lf 3162419) (lf 972858890352525332) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 747687705881919524) (lf 1138823)) (node (lf 58827831877675) (lf 1116971880478343184) (lf 7969939303522319876164) (lf 58827831877675)) (node (lf 4899512329) (lf 1135026961187029036) (lf 4899512329) (lf 4899512329)) (node (lf 68726792478765) (lf 107764957872188) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3154255887) (lf 3342701) (lf 990882085760368676) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 9298239956233342550032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970954113218) (lf 8855301946572114755638) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582258228) (lf 882786895388639240) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14429905047) (lf 113260637044760) (lf 1062942977796046890) (lf 14429905047)) (node (lf 66524279136281) (lf 136347495596056) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426767385) (lf 981902372551442516) (lf 66526426767385) (lf 66526426767385)) (node (lf 68726792364093) (lf 120952453562376) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564823) (lf 927841589735833654) (lf 7748515317645549535288) (lf 1564823)) (node (lf 516155) (lf 8855419025868775440412) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 105014366797860) (lf 1876131) (lf 1876131)) (node (lf 3490065) (lf 6789203541226405904404) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1220741) (lf 3227975) (lf 801730900605157412) (lf 1220741)) (node (lf 11068532865973856059428) (lf 900799095143497744) (lf 1062958370959196230) (lf 11068532865973856059428)) (node (lf 12175328519692063694914) (lf 8855337970971087274030) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135039063399416036) (lf 107759119401023) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1140973577) (lf 3375481) (lf 7748461264554416341030) (lf 1140973577)) (node (lf 64325255864357) (lf 113254932512792) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672078421) (lf 900822185693216826) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130743) (lf 972867685371379720) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959660571) (lf 981874339434151964) (lf 8707836073776157229098) (lf 3959660571)) (node (lf 1116998273120780468) (lf 900805692213264412) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 121510733439179) (lf 105014500835336) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 1062960569982205960) (lf 1007735) (lf 1007735))) (node (node (lf 12953329809) (lf 927848738507571264) (lf 945857084602859576) (lf 12953329809)) (node (lf 1153027620231119008) (lf 963869282075574316) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258149) (lf 122606553301028) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 828743703081713684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 972867685371576356) (lf 13356032135)) (node (lf 16040452263) (lf 7896017190651223769104) (lf 1062968266563846232) (lf 16040452263)) (node (lf 1941701) (lf 7600923348458071916596) (lf 1941701) (lf 1941701)) (node (lf 7584211053) (lf 122609103339594) (lf 7584211053) (lf 7584211053))) (node (node (lf 12013756563) (lf 3408255) (lf 8117450189224807006246) (lf 12013756563)) (node (lf 99517749035156) (lf 864791188308672536) (lf 99517749035156) (lf 99517749035156)) (node (lf 12618104419557713690646) (lf 963875879145603136) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 113643491687329514818043960) (lf 801734195516096520) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237069845) (lf 131952334995500) (lf 97863514685490) (lf 51129237069845)) (node (lf 138001260109979) (lf 9297969746852769595420) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605909) (lf 14966128648) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 129750157590536) (lf 1958111) (lf 1958111))) (node (node (lf 98967120789636) (lf 1080973874818842696) (lf 107759119401020) (lf 98967120789636)) (node (lf 13490495621) (lf 102260219002924) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 1004423674591936554) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 882786898610257940) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1269899) (lf 3490145) (lf 891802893958037540) (lf 1269899)) (node (lf 92484965266054652776169490) (lf 900799095949033488) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 925775) (lf 1080962874132299828) (lf 925775) (lf 925775)) (node (lf 7718199347) (lf 122610042962008) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339626117) (lf 927831143100301328) (lf 801734196187250730) (lf 99516339626117)) (node (lf 135801968418983) (lf 1135012667535654936) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882133) (lf 1080973869248577608) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980599019) (lf 97864319909896) (lf 16980599019) (lf 16980599019))) (node (node (lf 221207) (lf 1135002774548742190) (lf 8707836078174203740210) (lf 221207)) (node (lf 68723570860061) (lf 7600959364060951412764) (lf 68723570860061) (lf 68723570860061)) (node (lf 761945) (lf 945860935041040404) (lf 761945) (lf 761945)) (node (lf 17249018097) (lf 7231871355800711905300) (lf 17249018097) (lf 17249018097))) (node (node (lf 3825524773) (lf 1080983770423492698) (lf 1062968266563715132) (lf 3825524773)) (node (lf 8486466157489772093634) (lf 1117002666804314156) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 122607895019576) (lf 7449976939) (lf 7449976939)) (node (lf 3326259) (lf 8707854076080038838292) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 6272640672762163413028) (lf 286725)) (node (lf 7046750217) (lf 783705503086870544) (lf 129749620686908) (lf 7046750217)) (node (lf 1646665) (lf 1117005965339246636) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 945860937456959544) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624369291) (lf 3228003) (lf 909817292467552292) (lf 13624369291)) (node (lf 102816619602099) (lf 8855364976076177129488) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583899665) (lf 8855419039062914973748) (lf 7583899665) (lf 7583899665)) (node (lf 16309182643) (lf 129757338239080) (lf 16309182643) (lf 16309182643))) (node (node (lf 810733704834072708) (lf 1116982327450206224) (lf 7231952432688632627242) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 1080973869248479256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106505241) (lf 9150666034429723279432) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846250203) (lf 945857082320945160) (lf 16846250203) (lf 16846250203))) (node (node (lf 10551816850932691550222) (lf 107214463991860) (lf 1062947375842918450) (lf 10551816850932691550222)) (node (lf 68723839311917) (lf 9150485866255372320796) (lf 68723839311917) (lf 68723839311917)) (node (lf 942181) (lf 122605479460884) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 8707610881700160389140) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3506497) (lf 7305676355290286866468) (lf 1335435)) (node (lf 102816082649227) (lf 7084252365015470014480) (lf 8117540277710028996676) (lf 102816082649227)) (node (lf 5973286921) (lf 7600869301964008489006) (lf 5973286921) (lf 5973286921)) (node (lf 13429734148749317144620) (lf 6979838012) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 81605370723237347941498886) (lf 3441009) (lf 7305676356389798494246) (lf 81605370723237347941498886)) (node (lf 64325255864371) (lf 900805692213133336) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133264076883) (lf 9150512902146787754038) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147507) (lf 81370839941128) (lf 8121147507) (lf 8121147507))) (node (node (lf 48929945329673) (lf 117660831105048) (lf 882798992432857130) (lf 48929945329673)) (node (lf 8120639541) (lf 1135024762163740696) (lf 8120639541) (lf 8120639541)) (node (lf 136354006221000) (lf 1117012562409111636) (lf 136354006221000) (lf 136354006221000)) (node (lf 114852675792886373586534460) (lf 909834881834975240) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 2214830105) (lf 864793393975787578) (lf 882806689819557944) (lf 2214830105)) (node (lf 1564855) (lf 837765192095219756) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 1004411579561197604) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 801722104512135188) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221798021) (lf 3293515) (lf 7305739405685070168100) (lf 13221798021)) (node (lf 61026049810471) (lf 1080943082922672144) (lf 1062960570519355466) (lf 61026049810471)) (node (lf 13893197963) (lf 981880382318870574) (lf 13893197963) (lf 13893197963)) (node (lf 110620845065368920025317422) (lf 107764958265412) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 3187075) (lf 828753598686363686) (lf 1543675923)) (node (lf 64324987297813) (lf 138546786959384) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045637) (lf 1135009369000935482) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 765703198936973320) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 95668450738220) (lf 1062942978333311018) (lf 10537361547)) (node (lf 33539064487979) (lf 1080949679992438812) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 12818284552) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 1062964968028782600) (lf 2105591) (lf 2105591))) (node (node (lf 417827) (lf 1080969474624847936) (lf 990893080071340088) (lf 417827)) (node (lf 1614019) (lf 864791188308672556) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1004411579695415334) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 972858889278554132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1677860873) (lf 3359067) (lf 7305793448880598712356) (lf 1677860873)) (node (lf 12953444497) (lf 819734302656217104) (lf 1062970466124005468) (lf 12953444497)) (node (lf 5302181903) (lf 7600959377255090946100) (lf 5302181903) (lf 5302181903)) (node (lf 16175194349) (lf 1062964973599031378) (lf 16175194349) (lf 16175194349))) (node (node (lf 29139004497941) (lf 734172510832263184) (lf 909818391173873702) (lf 29139004497941)) (node (lf 65424633258023) (lf 1135007169977434136) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 9298140903429819285568) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200477912) (lf 909820588183601160) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10478164998020239958042) (lf 138546787147820) (lf 7748515314347014651954) (lf 10478164998020239958042)) (node (lf 1126004372998013082) (lf 7600896313666168111132) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8389369885) (lf 1004393986301149204) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 738671706776043540) (lf 1056893) (lf 1056893))) (node (node (lf 3691372583) (lf 1080977171206242382) (lf 990900775847247932) (lf 3691372583)) (node (lf 98530627489893313900199942) (lf 927847081589604396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 882810542271004722) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522861) (lf 8707773011286746021908) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3440955) (lf 7231871364596804927524) (lf 155659)) (node (lf 7046897673) (lf 864770297587499024) (lf 7969885260326791331908) (lf 7046897673)) (node (lf 7047028807) (lf 131948912214060) (lf 7047028807) (lf 7047028807)) (node (lf 16040943819) (lf 1004423675531460664) (lf 16040943819) (lf 16040943819))) (node (node (lf 1286283) (lf 3178857) (lf 945846089486581796) (lf 1286283)) (node (lf 133603213615283) (lf 981863889644453904) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033618231379) (lf 9298239976024551850036) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867109) (lf 129757338304620) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691192343) (lf 13086588952) (lf 8707691958588081111082) (lf 3691192343)) (node (lf 31339772813337) (lf 963883575726948376) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973385241) (lf 1080977167783460942) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 1062950674377408520) (lf 2072701) (lf 2072701))) (node (node (lf 1564833) (lf 1116991674574110772) (lf 891813885987225656) (lf 1564833)) (node (lf 68723570810909) (lf 8855364982673246896156) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 122605479559188) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 765693304540315668) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 765702103586127908) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 8043483056850111528976) (lf 990899677141106756) (lf 1053944578863022218)) (node (lf 118760746303684) (lf 9297978763947629002798) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104396091627) (lf 129757338239036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222795) (lf 3539313) (lf 801731997163995174) (lf 11745222795)) (node (lf 29140480991253) (lf 1116978477548142616) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995625029) (lf 7379562422871689527354) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896983) (lf 765702099425329160) (lf 7986896983) (lf 7986896983))) (node (node (lf 84628054144109948558278664) (lf 89620667007004) (lf 8707755008982864412714) (lf 84628054144109948558278664)) (node (lf 66524816023577) (lf 1135039055815114776) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398278219) (lf 1135043453861691476) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468946156) (lf 107759119400968) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 2214797329) (lf 102265520816186) (lf 7969903268128231079992) (lf 2214797329)) (node (lf 11806492703664705601592) (lf 963865983540641836) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 972882533879054372) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 7231952420594004721684) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764803079) (lf 3293521) (lf 828752498369429540) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 783705505637187600) (lf 990907373722501202) (lf 11142328850567594852390)) (node (lf 15906463941) (lf 7379517383576880857140) (lf 15906463941) (lf 15906463941)) (node (lf 16175194287) (lf 1004423676470984774) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 3416479) (lf 990883183661121574) (lf 5570453523)) (node (lf 101716973740181) (lf 900818886352863256) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 8855337980866691924032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306077785) (lf 882796790993436680) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111123) (lf 105564055535660) (lf 828760195756130354) (lf 14698111123)) (node (lf 67623924949035) (lf 783712102706954268) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675162) (lf 122608834625544) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 1062968266563715080) (lf 2056439) (lf 2056439))) (node (node (lf 1466531) (lf 1135014321366990912) (lf 101162855235640) (lf 1466531)) (node (lf 1613893) (lf 963870381587218476) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1004423674323501094) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 81371645575188) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1138699) (lf 3539291) (lf 882795693897973796) (lf 1138699)) (node (lf 12886327440) (lf 9297996761853464100880) (lf 12886327440) (lf 12886327440)) (node (lf 1071978770998051014) (lf 9150485879449511854132) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986913395) (lf 122609640308818) (lf 7986913395) (lf 7986913395))) (node (node (lf 83417800140907063963435012) (lf 810737552788455440) (lf 972868785957175334) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 1135009369000722456) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571270) (lf 927851480038883400) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315055288) (lf 93466273333256) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14832345243) (lf 864786796906020910) (lf 8707746006181656166450) (lf 14832345243)) (node (lf 35738222026781) (lf 9297996768450533867548) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853149) (lf 860288693830090772) (lf 14832853149) (lf 14832853149)) (node (lf 8658034753) (lf 8117306064141126238228) (lf 8658034753) (lf 8658034753))) (node (node (lf 127005875364007) (lf 117653516222531) (lf 111057654333500) (lf 127005875364007)) (node (lf 127007486189767) (lf 1080969471201902636) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032805) (lf 1004423675128807474) (lf 8121032805) (lf 8121032805)) (node (lf 3457327) (lf 945837292588253204) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 8117315080136474017828) (lf 1204357)) (node (lf 32438747504683) (lf 963849490866044944) (lf 909834883848290372) (lf 32438747504683)) (node (lf 57729259986953) (lf 1117010363385823276) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772246187) (lf 1062972119954849848) (lf 15772246187) (lf 15772246187))) (node (node (lf 1286277) (lf 3244397) (lf 972867687250853924) (lf 1286277)) (node (lf 8929061901273753084066) (lf 9150548910053085855760) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102158438020455122562727954) (lf 7379562420672666271798) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 801722100888010760) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642899) (lf 102265520603160) (lf 972870983906459690) (lf 14429642899)) (node (lf 66524816023607) (lf 117653516222488) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 9150666037728258162766) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366109) (lf 111055640952840) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564827) (lf 864791194952532022) (lf 101162049568824) (lf 1564827)) (node (lf 95509714816837451367415836) (lf 1080949679992766492) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925349) (lf 860285396368900132) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 765693307493105684) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 7453286336677250744356) (lf 2483200005)) (node (lf 59927477723179) (lf 819734300642869264) (lf 107759925002308) (lf 59927477723179)) (node (lf 14497161414) (lf 9298023799943902789678) (lf 14497161414) (lf 14497161414)) (node (lf 16175177957) (lf 945863686705791044) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892968591) (lf 3309941) (lf 828753594928267302) (lf 13892968591)) (node (lf 33538930286613) (lf 100059182366744) (lf 33538930286613) (lf 33538930286613)) (node (lf 46734814781461) (lf 9150449853951027707962) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 882795691481792520) (lf 16712130803) (lf 16712130803))) (node (node (lf 84628054252200188107194376) (lf 837759151358033948) (lf 945849388021465130) (lf 84628054252200188107194376)) (node (lf 136902151184567) (lf 819740897712635932) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765561280206010400794) (lf 122605478772744) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 140754468831452) (lf 108858631045128) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 532513) (lf 1135009371618508858) (lf 8117513249515194957880) (lf 532513)) (node (lf 12953526433) (lf 864790088797028396) (lf 12953526433) (lf 12953526433)) (node (lf 7315726437) (lf 122606553202724) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 8117396136133673811988) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 891802890870947876) (lf 13355835527)) (node (lf 11745452175) (lf 7379508356586416799760) (lf 1062964968565866578) (lf 11745452175)) (node (lf 1941707) (lf 9150422829054728552500) (lf 1941707) (lf 1941707)) (node (lf 8855513644349823500462) (lf 972888583004946506) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 3539325) (lf 7453367402570055188518) (lf 14161191059)) (node (lf 101167217918116) (lf 1080962874132037656) (lf 101167217918116) (lf 101167217918116)) (node (lf 12618104419557713788998) (lf 8855365002464456196160) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 113643749955258445950943320) (lf 91266444738568) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8043618171440365453450) (lf 10939433004) (lf 945853783786094642) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 810733700471226396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869909) (lf 122610042732552) (lf 6241869909) (lf 6241869909)) (node (lf 2023663) (lf 120954064437256) (lf 2023663) (lf 2023663))) (node (node (lf 6778363941) (lf 963880284506996808) (lf 945863679390810172) (lf 6778363941)) (node (lf 97926681115941660810297348) (lf 864793387331960876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 1004403883382341674) (lf 7047274567) (lf 7047274567)) (node (lf 3522857) (lf 8117450179329202356244) (lf 3522857) (lf 3522857)))) (node (node (node (lf 5033385995) (lf 3408225) (lf 8117459195324550135844) (lf 5033385995)) (node (lf 16107700368) (lf 9150449830861283524624) (lf 16107700368) (lf 16107700368)) (node (lf 8781650092016033906830) (lf 9298086853637220974644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 1062968272133914712) (lf 7986896947) (lf 7986896947))) (node (node (lf 83418980840616371454885892) (lf 864780748316999696) (lf 1062940778773151782) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 963875879145439256) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 9298086864632337252424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 972875381952888840) (lf 8389615675) (lf 8389615675))) (node (node (lf 990879889489084564) (lf 1080959579020197934) (lf 945853785262669874) (lf 990879889489084564)) (node (lf 68723570860085) (lf 8855301932278463594524) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 1004410478975811604) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 6567788569145960087572) (lf 17249050873) (lf 17249050873))) (node (node (lf 1035923583015338118) (lf 131954482479188) (lf 115456506216508) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 109956800512044) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032777) (lf 105015306780722) (lf 8121032777) (lf 8121032777)) (node (lf 3227955) (lf 8707836061681529323540) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 6567806592340562624548) (lf 1204359)) (node (lf 58827831894059) (lf 1134986279256260624) (lf 8117513256112264724548) (lf 58827831894059)) (node (lf 57730333745221) (lf 1117024657037197356) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722662957) (lf 122608700391484) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5301739535) (lf 3211631) (lf 1062939679261524004) (lf 5301739535)) (node (lf 1482805) (lf 9298275985030361579536) (lf 1482805) (lf 1482805)) (node (lf 981902380672499858) (lf 9150449851752004452406) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434528969722038816768052) (lf 909808493555515400) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 963870385950048390) (lf 113262784528408) (lf 93466273480746) (lf 963870385950048390)) (node (lf 4362543157) (lf 138546787287064) (lf 4362543157) (lf 4362543157)) (node (lf 136903762043081) (lf 1080981565829988436) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852675792889672658419804) (lf 6979813384) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826967) (lf 981884785264377910) (lf 7969876246530466807864) (lf 1826967)) (node (lf 516151) (lf 9298140883638609985564) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 122606552842276) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 801722101559345172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1351813) (lf 3260743) (lf 8707664933691781955620) (lf 1351813)) (node (lf 1351139265865949226) (lf 927820693310373904) (lf 108859436630086) (lf 1351139265865949226)) (node (lf 12175328513094792527882) (lf 9150485876150976970798) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 107764958167108) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971784712) (lf 3424633) (lf 7969822193439333613606) (lf 1224996691971784712)) (node (lf 64325255864341) (lf 5637505048) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076821) (lf 8855337977568157040698) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880279) (lf 990882084149297160) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 1080953531236483100) (lf 8707854088174666743850) (lf 6107144219)) (node (lf 136351858475188) (lf 927827290380140572) (lf 136351858475188) (lf 136351858475188)) (node (lf 138003542139091) (lf 122606686879752) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 111058459639816) (lf 1007727) (lf 1007727))) (node (node (lf 105563922071696) (lf 107215269298240) (lf 8117540271112959230008) (lf 105563922071696)) (node (lf 565315) (lf 1080962874132037676) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1004400584578973734) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 882786895388966932) (lf 3408159) (lf 3408159)))) (node (node (node (lf 891803995751956615) (lf 3359063) (lf 990882084149493796) (lf 891803995751956615)) (node (lf 96218744414351) (lf 8043591143241168617488) (lf 118755041280088) (lf 96218744414351)) (node (lf 1941725) (lf 864790090139303988) (lf 1941725) (lf 1941725)) (node (lf 7584211049) (lf 122609103437898) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161240211) (lf 3441023) (lf 882796793409601574) (lf 14161240211)) (node (lf 101167217803412) (lf 927841584031383576) (lf 101167217803412) (lf 101167217803412)) (node (lf 119311441748167) (lf 981890277923520576) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 828755793682972680) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51131384569877) (lf 136350381572140) (lf 1062947375842558002) (lf 51131384569877)) (node (lf 138001260044443) (lf 6863008536317934354460) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398294557) (lf 129755190755336) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 6125057704176870785044) (lf 1958079) (lf 1958079))) (node (node (lf 125355399856260) (lf 1117002671837872200) (lf 1062957271447273532) (lf 125355399856260)) (node (lf 1026930679425286276) (lf 1080966172666970156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 105014769811498) (lf 16040911015) (lf 16040911015)) (node (lf 3375405) (lf 8117459186528457113620) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1400971) (lf 3514795) (lf 7748542328248197529636) (lf 1400971)) (node (lf 92487031319406406334308386) (lf 8855337954478412857360) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 647185) (lf 1116991671688134708) (lf 647185) (lf 647185)) (node (lf 16577880275) (lf 122610311299164) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 89619862028304) (lf 7231925411090868355114) (lf 810733704834072708)) (node (lf 135801968320663) (lf 927851479636181016) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 1117002666804412488) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599003) (lf 101159096745992) (lf 16980599003) (lf 16980599003))) (node (node (lf 221199) (lf 819754099167117364) (lf 972875383832248370) (lf 221199)) (node (lf 35738221977645) (lf 900805693018800156) (lf 35738221977645) (lf 35738221977645)) (node (lf 1056861) (lf 1004418175557320724) (lf 1056861) (lf 1056861)) (node (lf 17249018049) (lf 7748380189865518874644) (lf 17249018049) (lf 17249018049))) (node (node (lf 2617548809) (lf 1117024657037197347) (lf 118755041148988) (lf 2617548809)) (node (lf 7896134315035445444742) (lf 1135017065582231596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 882810542673657912) (lf 8255283307) (lf 8255283307)) (node (lf 3375413) (lf 990873289667346452) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p35104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5a250c6870941327e64f9346a6b32f845bc8b6d06da2d229abcf8921da12dc87153559b1e39bc25b8e48a6a73f3c8fb84b723c1128607084a0a6a32c240338a80a69f2bec576836d15894d363ba8581259a49ea99dc13f091e14da5f0d33b17e20dbc5f0534b807a18a29a4c5a3004607e21b2c3a506c9327e1958319193d4d1e572831315f54d1606b84a2a68715e42925341853a00bc113815106cd4cfe2bb857909394cf62f185df0ec10a060e38280a6770de41c28cb6a6730f3406b84a0a66f1c041b253358ef60ef2999c3cd09414a862e681dea42b4854232921a8fd34a843f45331813a094a1b3c3a506cd4cbe1d2870106cd4cb630b8089045d07ae0e1804d03d50f4e1df83d2a41f4cb49148417241d4cb6211840d24754cae21185bb07ad442e76f8f8d024e442a994c7650e454a3e1e18605251e4c9e0e280790445078e0e481e2a64b17041ec483590e620d20f0c5cf008e07823d2c8730f49078e01f81e2a64720dc3d3c81d0f4d4c863a887450b9a19aa98fc04703bd3d0e7a18f57096a3cb298ed31d099612cc7a4531d9e8612e47ab531b8b3e1684386527f8bca49fa98cc0ed02c94c5e3aa87510e9e07bc184819b04c94c563aa875103e20992989c50d0b014c463bd8732914b233446788a487671d9c1cd81b7070e0eca987c76907614c361df85c107a94c2e2df87190c554c2637e87770ec14c1e1e4857b0af21012982c127098a03d2981c07904414aa633a84c501961a8495482828feb231c3fa530183920b4c02181e0a5ff41c42df9072a5fb038425242ed873e0bb297dc03507aa01b43c5c78b105d47161cd91c4a5f300d41ea52f78792015c05b840483ef072c02e825d03ed4bd6178927ea5e713ec2828b1ea5e315e4942802f028a0692977c81f25d3236c3f452e390ee1ece46787b28dfb1bf437d85b2a5c3183c32b52df839607da93fc1cb24fd2ebe5218267175d4b5e09f853a88e715ec05b8472a59b209c43ec87f10f94b2e01f81dea57f0e7c18991c5836e0ed28e1c03d255600ba8dac6f902860d528a5c3a50e1219243b04fb58aee0e943858760912f164c971862a8f270acc26680cb01ed1e2e46487928f0b1e148e04789858608e40ec47859e124afc78492cd236a46bc1e185b50b9e17348cf91c308460f54416878511061e243c58207217e225c8a591a90bae3ed4970514b8b36165402e843908053ed62ce85970b2a07140e3910b22960954115828703e9225e8e2859b0b3219cc96f92ca8f1716740ee47898b3a1e240eec03f03b91e268e28f09259a46d48d783c30b9e467c21185b50b9a470c1ea92d710661e2c45a88310f12225c300829f05a2464c7da8719099a188c2f986a2a5af3c242e7919f08464b348da91af078616d42e691c307aa20b43c28883238a16742ca8e0b22964b040e3867525c2175c2ec91a924fe42fa378c7010ec11bb637887470dd94b3601a8033259a467a8dad1b5077e11448cf51b59e1246d48cf85cf257d46fe96787c8a36b3c248e285b50b3a108c974883110661e243c58897116a46d422a91bf25de17348e187170cc200fc311858f25ae1a82977d2bf1e114bb609892eb90be236c3d452bf841a412a8dac4cd098e12d47da91bf236a035c95f52e98b6a0f52973c83910594afe2cd8599096a4afa972c59325c7224c4638882a5c30f0c3008592a5bf19cc33a91b501c2452a96ec71709961a8296dc6010c4d4b660e082c30466076296bc29f03b94b5604c816d02e20692969c3d50c564b4641892cf9176225a966c5cf20954b2e25091b4a59316742cb822ca58f0b0c962c7190d414b0e3c588b50d414b06363811d06094afe8da853d0945210642088c710594af62e28039099a0f6295dc4b9019a03da95cc5c7058e076295bc6c7023a13ca95ac1ad030e16043de88db10e91e8e45087a2a567044435581350dbe18b63d7887f118504261cf810f0d5a0bbc36f880111b622f2081c109002e040a314c07f0131161631685850c514ac695580fea54b18043154007800e001495252af80fe095411652ad81fe009495580c301314aae06980d103494aa63fa88c7116111ce32a8472a05b15ec32a8476a05308dc8164737a05208dc82c47358e6a1d1439b52a780b600ba949c00900064a4a952c67505014a8e2bd8472a517095413947d9a5161f62950c8db11454a7e463884090731e1441c5295800e00141569294a53b231c3ec529b9076210a94cc6030c02448242ac78b10a94a5e00480011123175c1f447878f0e224294ac3470cea0a0a3fcc78b0ff120ee3c3883aa527180421f529183920b4c0ee4853908a22ec42943df878e0f7a947c43f0f1f1e3c3ee528d90824a2e46388928fa323243e852898b9e173491a484783920772083c0d5020d1e3e3c7884683bf07240ef47db8fee22ec3ed52878392078a3cdc8ab0f354a1608b811b005d4a0e08c8115005d4a0637f814b0a9d49fe02e81f8a4fb15dc2218472830b06140bf86f706ae1c9440588db119549ee1cd83b2a4f30b3c06a8298a4ef143c28684fb164949ce1b98cb2a4e3131c25791bca4df49c4937927320ca0a8c8b05271a4e20ae415082b5208149d63a6874502920d92939c2a7057a40d2937d26f24e349c415682c3206549c682982a9229d49be82191490562466a936d1970cc24662935c03d020d) (ReplayFast.packedGroup 6 0x4dae37b86190aaa15bc2298725191231fc23788d507da20749b58c84a7ab044409a53d38ed249ea9e8c5cd03c54f3e0a585508807179420153cd903a23529e5c4430aa14f262878ad8a78f110c23941858dee1c940c288cb25d209429e2c443278705543858550a7830fb423853bf81d205929dec06715b14eee327866aa77318fc12853b78eea49ea9dac47304e54ece9718166a76306b43b8847d18ea02b422a816708e21ecc1f68877190a13ec2c053af815a4ea29d6c56518fd1eae3d987aaa71b1ebc4135371827e1bd49b4535f8c8a094a9aec6f50a714d062c087252663228443b532b906a1f02992c88710e94c4e041808925451e363c687c0a61f061c44553058c9a11d2981c5c5272d4bee44f8592a5f3193433552dd87da13d296cc76725ab159c2c052d381c21a1c14d52c7839e4d02956c03d25594afe01e92d4a5730efc96952b38d564dc2954c1c725514abe1df92faa51f14249594c9f83964e32471d0db26b92386018930491bf1db49894109863a042246ec5bf25b9236e2e392c691b306a405f48cf806a4caa466c079251d23261d09330918f4d7c64f48c187364c3a45dc3bf264922d61df92f89157181498148918782224243fc037257121ce2e392d890db1dd495f479380721e4a415c1cd255d09f60e3827c876b0e6c1da425187420942111c1c5044508960e282248443071411043e587820f921f5c3c107d50bbe1cf82ee84a70e84129424d8742093221fc3c3087d0bae1cf82ea85d30e7c1744353873a0d4a127c3a1049d07660e081d8850b071c1424283838e0a0a13fc1c704fd0ec61cd83b0875f0e6c1d743ad87360eb21eac3bf07a90f461df83d087b30efc1ec4495878a12521f3c3c107cd0fa61e083e889270f1424947bd90561ef2414c82b105120564158814901320ac40447f390561fca3f3c82b0fcd1f5e41587d6830f21fc0c3485d90fe21723dcc87f0f71207643f886c8f3b21fc3ce47af90fe1eba008c81d00211f3e40e87ce8ffb20743fe478d90e61e32427c873109d215e4398856915322ac45447ef91561fba3f2c8ab0fc9216e460885a90c7230443148a1919e2332434c8cf10d121664678858901b233c40647e1919e1f82443c8db110d1e4646d879090cf236c433485f91b6217a405c8db1015200646d8800913f228445a481991422062053c8bb014d21c645d8870909b22ec426484591762112323c8c90c8d212e464884a8f8b231c3e24783918e1e0a428c8c710a11d0e4718742911b23743a1488b91c21d0a444c8df0e85221e46c87428c8f227c32345939112164a442c8870b25220e44285928f8b220c2c947c3911a164a3e0c88b0b25061e3e181868f7b1f140c347958f82061a3c8c7bd030d029e3ca80a680231e44008478d8f1a00423c1c78300211e260e085bf0f110d461ce835086ab0e741aa4357873a0d5a220c3c3088110f61e1843c892f0f1424b5391839a4e429bfc1b726fd4d9e1d29366a66b0e8c99a5337874a4cda9a2c3cd26894bd62f292f483bb07240ee53ab8eea4712993c605264d4c560599314a5fb1a1c97e52bd877e4af28dac39d23694a062b89280a523010c94842658752099223bc57b08ed08a60e68228845b0734116422b839a08aa2a5c5770a9511361e5844ca4f3073c93c44718af611c2237c57b08dd11d62bd847486070e9c1814307874e0c1a184c3a7061112761e6849c86d30e941b44363874a0d8a1b0c3a506c107e60e581f883eb072c0fa41fb839607ea117c1cd045d0a560e782948533073c14c44a5879a129224fc3cd093d07ce0e581f288070f2420144f78af213da27ac57909e913ce2bc84f286030e9c1804305874e0c1214ec1cf05390a5e0e782968537073c14d4231839a08c2202c3c9080910061e4840087fb0f241fe43ff87920ffa251c3cd094513be2bc84ee89e315e427843bd87460ef29d4c64d24f9154e2bb85528a9f15dc2a7454d8aee15322a8c5770aa14e2e1e4938aa6931734965533f879a4cfa996c1cd265916c62d8934883c307240f052b78af24ada960c3a725814e9e09893a590f21eb646087aca74749fc21a41f78bca07da3dfc7bf030d4e8601c83d6a73f03dc9ced32307ad1f5646087d4a737019c759486590fe2192401c8c110054e661c38bc0a72f1a7c9cac3d7272720d445b535781964d1a7bfcf7f26ad4e4612b808304591f4e97487d2a71f1e9445b538d80aa4e1c96f538b80ba17942025389839e1c0437d829ca70f02cc057802ea70b4b8c9b043d7877e0f5a9c1c01b0b36077a9c0c5a300464b7a9bfc7750b014de63ba850f0aca03a49b092e326f11926324866aa1b7436c25584c509823f4a86dd0db097212d47ea50db9fd6133490e50d98dfe15c439844a1879a12827c0d0d921b613347c050d9898a13047be4f7fa6fe3dfc26690d8a6ff12e425a8f7ca6fb0e142b2934ca6f716540ef537983560dbc9bbc13d02c94dd625c921ea6e7133425c9220a6e31db49b5848f10ce21a446d88cf10ea2184989936f82f6136a9b6c1650f7720ac3dd534d836e4d329b5c1430df24da62478538a6cf1c041b153658392095496f801d0451192632586490b654d8e43c88bf918222fa9b0c1ad0aca16029afc33106360cb456e531f8b9e4c7a9aecfdd245a12b4912535b9ffe48cc25b9250a68f0efc01c80f52646)) (q (ReplayFast.packedGroup 6 0x526e5a98b5106e22d72a4cc4170bae013c1f5549789be4ce2a4ac0d70209524e03f8228a9230e941d38297052a166400b9286a91f19d434f548d874e0e8c19d547b8a1251eaa45c39d0dee221a53dd48b091211f453d548b94fe11fc67946818d0a1a02a44c6f70e491e2e3c583d2a54f069406f92a6a90f0554385854e99231d9c6485485827a1bdc1aa54838d8a0c22a40c6b502260bbaa3fc391042e5002a3ec56702cd51ee08886ab09b551e6401880ea8ef09e416e547588fa2af256cc37d15b151cea34947190122202a37d283005e0a2418251c380fe07348e1544ba896120c23e8cf4a8db120c23c8b8ea8d711f45c253b3835a04fc2ad93b30b012f060d68bc0a8d30c7408786ad05dd519ea3391cd0da649a2a33c6cf0daa4742a32c5f302115156a2a8b1d0a162c22a2dd45b1a055186a309463983a156c5a554618ab2159c5a2545b8a32516aa2fc11d09ed51760d981349a075174681851b1605517628185051611516e28b85011649516635586da979f043c0888bce81bf037c06d81a4a8af14642878cfea8ab145c2868b00a8a72afc2b28aa0a6531bd42ae9328a8a30e940a481a4a84b02d43269424a89f05241b34449829611242a8544d8ac6143c9a6544b9a0e11e468b54498ee2188437a85590e49511e08986b527ea208aa01c22d0ca2500a544ca89153611fc68b4a89891211f454454458caa02dc23a4c638226318aa02c2d12809510e0228104a76f085c1b686f902864edc1ab880d1041510603f943f8c1a08b2a1ec1b7276d4f5e37c93d6a7e715b49f9543ba8762a2423c8a80a877121423f8cf4a873112c0aa93df06cd50de0ca939106cd2f0609e86f90ab60d5c5e08166a86b066c184543182fa0d5aa11c6f50e49507e5e08164a7db1d3c36086c72672153a9edc111030d4ec613d91b4a663158c0d99330a75b035414a5399823a13d2998c50f192316049988722991b20243a14185842e0612642c3cd0796153263ac14902ed318e35a82ec8897112c0a9855094c7298c09a4c578d2e03b47ff41618f560582615c8d702cd2f063dc881295b304f437b93db02cd298e3d68794932300f404c498f827e14e23dbc1950aa11e6e3c3882e8e671e6c64687b70e66298c1368c6317820e1c1b68c9118ae1de4a0947338f6e1ccc9d88c91131e06ec615498f8e661e6c646847f18ea15ec3db8991131e2b6462b83a5029205dc04b808f17820e1c631878104d20ef4a1181a5016a00bc06a836506c21c241164ad98f6e0dec5e047b7990a32345318ad90f6e324263fc50f26fd2b663cd8a6315b231fc03385631e3932366468489190a298a9b5c0ad0c9a0fb423a4c89a7da0ed23cdc79b190b02543994c6fa55604123cdcc890e6615cc648879b18574e64631479b8e66298c2448c8d090a31bc0da857319221d9c63f855504d230ac04e845526d6321427d858115b221ec033879b017d322663f85551912507a9b5c48908fe323463a864d07da11ba644c7330ae632442b78c890dea31fc2aa93ad191a09b43c08a6308fe31d4326936b0cd54f268ff8fc7099a47629b5c55518fe15cc648856f19121bd49d68c8d04da298c23f8c750c9a121463787671322263c318863708a64dac951846f18ae06549c883ef06ce1c142d953ad8ece4f245e08ad90c4206cc9a051c5a66216025adcf1d219e07fc82f473396b64eb43998c630eea4712a16c3852831507e63193c9269950463d688230769471663f8b5b0e66318c0d593c90b02220441494112389500e30b92a2a7971de431c941ea77b1bfc9e553b1891232343dbc77928591cce5ad93bd04da32340de83a31322263c0d68771090611f46378c75012602342bd80ad178250c4648877b266a099ca1181dd1856069409c93b128061edc1bc8c570e020534399802f08ae50ce1f88470a80726444c7855b2806322422b814f08e20fc401747b78c86059c78e905f0f621edc10681ff25d222a412782350cc94ec609c8bc108fa31d4056808d0126120c6378991131e155422a847118fe0fc49d8802f06f2053462b543184da32345e0847d18ea02b42b383910c4250c4901845726923c74951847120be07fc0fb90cea86309b4646847d18ea02b42418c6f08aa117c23992a308e2194c1f892df03ba50be79090d303fe418aa05c1ad0a1e03a4a059360a77b298c5ad8489191a1e04a178c9117820e442b39431277a3c72a18ca6308fe31d4326845f0cd550be2448c8d0f0250b623f8c7528571934a14c6390cd54f7e11682290c2e4f7aa13c84703c60054964542587e211d2a11d283067d50861f6842ea83f1ccc3a8866aa83b03a40b1541b90d221daa0cd27b02ce505e3dc8826a82b4fbc1eb54138e021cc2048c09125e1051e0a28147005d50461958ad8a81f043c09a540d834a0bec132540ba74a04daa04c6bf0ec11a063408760a80f1914128540580864a1a9e9c38927a54f9e1be93e6a80715542ad87330dfe3222a00c13d0dee0d5a9ffc60d04554ff63b493fba4f64fe639293f7914220829fac86309b94fce37f93f182964f2a9f7c7cf106d4fb69c68134a7c34a0c183453ba7c214ea9f5c70b0aa54fa635a811309b94f9e09e8567035a4eca9f2c7b302cd4f8e2cc8298a7c3219c3d853df82aa15429eec7b30f7d4f6e39288d78f76235a9ecc1430df20d5a9ebc1430a75) (q (ReplayFast.packedGroup 6 0x32ea42ac49710aa22426c4c2f103f13616380872e9afb0bc414c4d758f4e03d26b8c74f0e8e1cba6b7c6c728bd35a621c83fc9ac700ec0ec4d5f819e0aa41418d5f03b13586141879306fa1a826afc7f50f8d1e360d59418843b086c10e878c8f6b22fc3da4d5b819e19f424b4d51a98a222a69ec15f168132ce0078282992b20a44624c93913e226262cc0e505b91ff614187fd0f852e9e0f38ba697c70e245f14051838601c40288010986f00f45afc0d70201214e1d283a70746324c64a838916bd087e150821f10a636ea5f0c37d1965214e15094b3043e35445f0829f1b42214ca6b8d631b5a12d43398c371b361a7a429d4b31b5a12d433985a71a7a365462c8db91ab6117c22b8db11b5201e4302852f092e214c2204d5b98b236e4a598dad096a19cc14f80051b3a356c419889f0d421c6c22f8db09ab736b425a83d898b3169c69e8d950c0652cc6d684b50ce60a7c6ce8719046e1a8445992cf26152f86a5983a5074e0a549d680c51b7636b46d08d63031e065c6ce82c518b22f846dc845f1b6205dc38d815f16b931663aa874d185f1cbc22f8730843f087ca484be1899a00e41d283a3058a1c646a28c5918ca22dc1b794c8843f2f846af8d5129660a7c1668d5b043e37fc6b78e071b1237ea10fcd5b059a0a7c5f08d5f1aa252cc00081c3043e38dc6ba8e1d29520f143398d451bb222c430187c50bb238fa10fc29f0002070c1df821f1afa35c433984b529521c646b486a10c0622c43e285d91b09087e1df874d0c321d54397829f074e1d6c01c84cd1ac2398c33980cd29521ba46ef8e29046e1c646a28c2f1162308c10f831717a936266a28c37916e20d495e4c2f874e0ea41d18c37294230ba6b0c2050001356e166829f1abe3544a598e471b1a39b470c94e9096e3a246b081251ab52f865f093491d192f866af8d5129660e943a6875b074653349a48d891cce00e426680cd0ce6369470a82bf1c5a1ba45f08e849b4b0b34a484d5f874a0e9c16893ac9ab7108c9a34be18da22f8434f938f01ed35466a885b90b8a38fa6a8ce470b763a226a6c6030c4d0a86150800103fe356a6a4c6030c560df49934d45897219cc962421f8002070c1d283a707462f1c5eb81e9043e1f1269ec3a5075208aa150c201000108c6368869e800308c415080011a7a0834a6c8d449a8f106c1ea4d41804a0a7269cd1bf0c4d32ee027883a846308c422e875f0e9a19aca774c3990720fa2118cc3900020a841068cbb0462000415085bd1a7207641548d469a73000415085bd1a7a52fc3e6883529aa0f5265dc231187234f46e88001054216f4a5f94d507aa20b494f8cbb1a9a350411a8d5f08ae354403c860508ca10fa65dc001041a0a8261cc00129b60a82118c001007600cc6a4845d000200cc01d82a11a7a52fc6a48d4d1abe103c22882311aa120ee23283e8854334f4a5f8e51000207443aa83a50ebe06840cb83a90746356c019929710763a1422e845f08ae0a8471f855108ee396c20e84331b4a119461c8cf1199632ec41b81b70f9e4edc0ec483b800234f441d82351b6920ee6ad9297107638fc6d28831259e34e41d483a30c4e1964138483b9a7234f4a5f8e511ab6013c2288e5b082211949498ddf00f210fc69e83a70752210c41d94e107d14a5e00081d129ca170c22e8e84a527374469e4db59ba2377a6d2c001006610741ea4d398c0618046ef94d11cb51f6e1a387da800353cc000423188ca4a4c94d9296800308c40008d3d297e36d46d28d3929d6105c6d094f11ba23652a66d3491c8508c6a668d3d297e0e941d383a903e607d4024801d0b3e08c4a798db51b4a34e46ca8da1082e53c6228845d1b5236e4300846500f2224494d843ea99b34f4a7894cd1b6953c6a7894f3a99a34f2a78c3a91a7a0e9c0fa85d30b7652fca6a83d5105e1e1ca7786590bf2366e3648d9aa9df0ea41d18270a5731c5c95c54ed8e3a3642a75c03b006a34e2a74c0cd296639b241fd2c3107d53361d383a9299a0e9c1d481f329cf004c0ef4dd1874a0e9c1d4822b1ba208a2a72d4e50b7a16ec6d054e59c7e17246da54e390061e52a70c5d303e953760678782a9af0e941d3935781aa0a726fbc62d0261378e21985269b370e9c1d188c70682366a6cbc89f0d3d0a8e266935685430a7ca6b82a31b2e0a84a468d9a85430a846ce42a3853e378c6fb82a329b9537e009801f02095376a468e189bef535c6fb4de3853e535c15882bd291a378aa6dc20d1a9153661d283a7075207cc00f829d0b4207d2a6bc3a5074e0ea414b82950b42007c0fd54d58816108c6a654d3868e2f62a68c3a50752533e30b8089046153362ca81f4a983530424a54cb8c061f12a64c7a501ed531e302843ea98716e415994c290ab215441f4a97952e141450e54c5814a061aa61c675296d530642b87cca97f0e9c1d494bd8bca01740fd4dd18b3e00740fd4d918b8607648df92a49a7b3744a538d91041a34f2a5dc6c90a5552e603c86050881331e1b78389198d52de36784c50d3d52d61be8bd6a9670e941d394b181c21a1c14e54afa59e18923edc003000a088c3ed8282a95b33a418e8c9ca957190c12787f38fe61d0aa54c3a50752524aa53c75f0e9a0ea41d18271269219aaa52c3a507524ffaa51c34717c5528618b831501ea4e3c34f549f86de3162a4ec17524d5) (ReplayFast.packedGroup 6 0x22143e092cf106a188c34883d09a2f15e42bb86730cea35fc7318d6c93ff2a7c22f8051153e346c9488e85007e27fc20d8d171cd23a3c25a867307a220cc44f8e6f108d345e0288a9f252227fc20d875d0e9619ac3ac86e926861d2c3ac86e9153e116c01f80510af215ec71b8d17085e4dec6b44d178cc2341a4ffc75d0e9619ac22d845500a2346c74287590af639147198e011c7238d433083c50c021ba472486d10ce627fc68b87c508f2223c2fc4d1b8b6e16e47474ce78c021f12656c1c50b6e532a54fc7530e964d243969349153e32b47478e830e3a38c2656ccad0e2e1c6c7174cad9d021c647124a9f9d164d24028874b0eb24a443748a9f1d023a0c70786d1184632b496585971056377411b8e24995b383c0cf8759060e373c65682e31bde035416893e328092a7e3a5875925221ba40288e8719ce3a146eb8a9f1cba155c6974a9f80a215ec2978d331c621b4468d809508fe2a7a699c0510eba1d2c6fe8e8f1cbe2cac6998de09bfb1b442588d2e9baf37f47048dd70a5e38126ebce1700a21d743a58b2b1bae34ce33582370cc23082673c19125221d2c1de85771a66339c7428e5d065a386c2588d289d0f0644948874b077a15dc7439401173e34cc6738385280e37f2a00ce8703224a443a583bd2802385c6fe82371bae2cac702852f1d0a3822a00c55b2801501e3688e30a8032dec1968ba4a7ef04c49dbd38d07613a2e6c193491b16363c38b87530e961cb46c18d8b00a21d743a58191033215dc0bb866b0cc234c66988ba29d0f15dca314e7f819e19f43fe4e7d804a00540804e7588fe30223ddc7bb0e851e6e3cd83d49cdf0a7c169869f0da2385a736c043108d34c62ad8d3080a711940294e659be620ba729c4231169351e2dd8d469ba7394c9c58dd29cbb39bc3688e089cab18341174da78bb2175c6c9cd932716369a727c1b70eea0ed4966937e9c9b19843114d37884634da720c5790af617642eb8d671af34e2c6bc4d279a4e156c5cc4e379c6e1b443678e0c9c6f39f436a8e1a9c6715e42bd85d90bae37166e2938b1c6537362bc857b1b9a4e2c7264dd58af215ec6ea938b1ca938ae6e7938b1c9d384e306863c9be71e1c2fc4d638b92358a6dbc6d71b0f22fc4444d5d8a3615e42828d209a6b143c685405380a6176c1f44b2781021132435c67325264aea028c0511c82116c73f886b1d161d743a9874b0af61174743872d0cd61c5c689847d1a592c3e2bc8577093e4cfc00f85a1260d21ae7458b0f1b0e132c4354b0f9d163a1473284b110d7116c73f40519d164edc028886b164e384a435c86b1cea1d2c3ac830b1cd921ae028803b1b6e00e46c38e8b0b8a1d2c3ac84f91aba1b9c1e88833113e2c9c70986d328321a7c399867505a237ca34cc1b309271db42c093630dbd014658780510d924d0c28d8e7480a33a2c0288673092617141ec8833113e1a644358d351d0e1c647154d3588be39fa435c52f0e2e397422b8e8680a3124c74585c507b220cc44f882d0fea20dc5878d350af215dc73283cd25fa37cc9fb86750f4e17141df82b30f26032c350869f034e04fc71b82830502158429c837d021e21ac4378803102a1ef4a3480512801124e74585c507b220cc44f88370f4e15e42bb84931cca0f3497e8df30cea501c73f8e851b0e0acc3c985670d41501e7458833113e20dc3d385c5280e1c3c2bc8577079a4bf46f98e850aea361c0ac8792a80f3a2c2bc8577079a4bf46f986750d321b2468e8525280d51b608881b30a0a1d9c6add3a70b01124e74585c507b220b44288673092e03346c380c50926356c6f9874b0eb2501c9a186e9059e51ae08180970209517e2cb822ea76f133425a93b71b0d4b0e9618832a8330ae471554078aee1d2c3ac8e750dce140c69353fb87b24fbc6b153f79d0a361a6bacd75106d46fe2bb8b9b0ab634a2595c5770af6022430b844c9643007404c4b0f964239942bb91bf161e1c3c2ba845b02ea2cac72084b71b0d2c868df8e851b0e116c5958b211c812cae8df875d0e96117c3358b2aa76f3a147324d5d88423572587d3b7237e1d743a58b0f1b0e19ac5958b2108b63902595c57b01472c3423e8b1a814302840518782961f4edc58785771d0a39949fb8b2b091e2c7a9fbc7530e961cba9dbc45f237d4b169fb8720a537035408252978ea61d2c3985293a71e1a828dfc7530e961cc473f91bf1cfe15dc5958563163146fe2ac8557163d3a260529406964f00ec01c8db72522361a590c4cd1d152c3e2bc857b161e2b04590847d16452c862bc857b161e15dc590875d0e9619ac23f86190c72285c593826d0ab22bdc0db83871c7d3a162bc85771ccd39b637493429ccf035c24f4da98af236a49cb4e63879a4bf2393c7670e4d396e5cd8b958ab22e52728c70b02aa0d9a723c38906fa2ba271fc7690dea4fea71bc67b0dee0a0a201c05d080538b62b1869111be4d8c36d4e29a8da51ac5be4e198efa1bba378c7790de12a5e28d8a969c2b16e4a5b4e07868a08ba42bc7a510ae03d428484949bff37fc15882b31d2137fe74b82c71d6137ee2d3822e9bbf1d442a54dd190ae1fea6ddc77d0dce36d63ab866a9b631bfc2a54dad84aa50fa6d4c6c90a4936962cf92de9b3b14ac6cd877d0ec1366e29586bb0a45365630086610c4d36362eb8417009e0fa265dc5d7082e)))) (q (q (ReplayFast.packedGroup 6 0x11e466b53fb80b24feaa48cdff1d8952160d883b1192a1b7aa3ec69501d614547fc54638a36143458d54578d5a381aa2acf3b1eb6102c79954398a32146c6834e539ca65152a16c7ad100622fc702813105661b6a68bc51b1a2d50667ec8de12005501e3b186930db55016356810f261d2c860098b20a803140c5604c17958a141460b53fb85ee07e29f8c80329014f4e0188eb6a77b03ac09852eda5da13729ccc0d505314e5e94e88aaa6f7105c2119212a59b4dfc9668e2ea6e32eec609869318214d1e0128098a68703ac5a0533f8d5a1b7a99dd32b25794cc623f8c04a60f146455c530582920d9297ecd870dbd4ae645f88a684c3098432b52b38d2e1a5461152a980721334952c67526054a0633a80cb0505483e16683649e6f032c6bb4e8f803a08b2745c08504593a1e2cc859505e2362400f829c9cff0f1473f486b897221aa6afc67d1abd08c62dc82309c0314647004d45858a3512703c7631c0d3a160d6947c9d071d9c9984e818e1650e262bc56918ad39be28192b29cd30acc9544927835a249a6e3c5c91b8d362e2ad8d8a9adb16ec6b646f1874a1bc272fc5c1254936562db8d949cbb0e84a624e538a36515a726c55f26e1392e2af933a9c4317247104e4186fa5212224c56f089138e60d593d29c6f15b49de4e338ade4fc2467c3bf119d22ae0e288aa90ff070443f4e2f8eea0eba4ffc0e513fd38b605693049c4b15dc9404e2180760f5270dd01d1ebe13348074e178b76394a63fc55718fd383e22380b108e1382636393989c0f14347164e058d5a0bb253dca8714f5380e0a5854e9c0301ac18c945c89331c0c24c4dfda41e3cd42048f2a8933052c24c856f0a9d37ce307844c950f12142418479150d37be2b784a29bd7015c0d24de1898e13347fd4ddd9bc237ac6ee840f1e5d37ae6f58de1883a37826f5cddd1e4937a619a81f49bc310a420892109bbb106c2048f369baf0b3c0bb4dd58d020a6a6e9c57b015a06926e7c1b1026137360e583c90bca1bf2493c55b0b01249649289270b65360e2818d829b97372c6e68c5f01ce2bd26e6c0ed01d22b326e5caa516a603ac5ba42cb84f60b2a328c6510b6537260d687752859371e01d93fa9b8b01fc1174dc38e921d443964dbf8eee1b9a6d4c1bb0779362e09f81ad02cd360e3b694589aef19d41404d6d88164e821f2c46507c935a623e8bf49acf03340658dea9a9f217c45e4d178eda4eca587cd0f08fe2a424c3c20d1ab117b62f685bb1b4e16dc22e8da88bdb35b46c989e5161e261c2f68d831b4d17b64f28d8b1b9a371c3a585790eb235ac6c58dcd1baa12e46bb933f0b4217b24c3cd6d1b264c7c5878d6d1b26279469f8da70846261c6e68435024e2c024c3cd3f084635b46c989e500621d2c2bc87590a4a1b246ea86e9130e0a7c16693970cea353a4c3c987058a35a24c3d397130e345a587cdd5161e35dc6b68d9313ca12e41e48d17161e35dc2bd8579271634fc6b68d93041e359c6df93071b8316549654dbf878a34fc6b68d930b0615dc2bd8013003a4a846d492cb0b2e173c2268da71b92233c300882d0f8a071c6a782cd108d364e2bc857b1b2536a62bc857b1ba5369e2bc857b1b89362e2628dd49adb083469f4d178af215dc33986751aee4bf46a74b2589721a7a2e9c7f5038e1f1414185fb1c0d160e2c185d70bb237542e989e51a2e0b0c6b445d38bae17646ea8b250b060a7c2e982c70566345c6a78d6d0026211a6b6d3071b12371a6a7c5790af635b22c1c5d70bb234fc2c1820d1a2d17b60f085790aee127c00f81f9066a14922c1cd4f0bae17642f685831b0713346ea45838bae17642c18dd49abb007c0fc45838bae17642c184231a7d160e2f680390bae17646ae8dcd0b06162c6d44d7980720f5c41687f501960a04a3493468bdb175c2ec85830b1627943e08d171d0a00ec6bb8dd5096a17b42f593969abb35742eb85d91baa1b3c27c87590e961b9c6bc8b1c9abb1d6427c874b0dce35e46ae4d7f90624b3c3114d7b82ea040a6bcc5d70bb237542eb85d9095613146bc8d76964b17642eb8d67164a27941058d169af33a143e04d6d9bd24e2c6df4b259ada175c2ec8dcd1ace04a43ac874b0dde1b542bc8b2509f62c726bbc5790af6372c9c58e4a9a9f4c7c7194d3f8af215ec6a7938b1a7d35b63a585790eb235ae37485249ad338842bc857b2716370a6b3c5790af6380c9c58dc09a6f0b3c94d4d338402083469f4d1b859e0354a354d178af215ec6d34d1580fe08b2595c60d10552b5668685631a292216281851b15a91f0602887c11b16221469b8b2a910b363c3e08d8b00a227946b28885165711746bb48859a2e115c6bd83c30b7a0704720803b07aa20b43e285fb0c0a34cc6b547c180a227946b285bd1a36363c3e08d7b165611446b584551aee08d46c1841b00764ae23e0cd8f1a2e346c02889e51aca16f40e08e410786221496787c11a6e35dc22d8d830e2e39323e0c9e51aca070402885bd1a3639046c78d170786221496788830f0e19842fc86230f821c5c6bb845b1b0534ce100882b1acd2c9e2bb857b164d346e30086031af62cac6b54a9f80820f7a4f2c9ff1b1e27fc68b80510b72390454f875d0e96115422d845f1af635dc6c5866b08360f0c300866113ca220c3e08df293cb15e42bd81c313ca359c2328d788f83) (ReplayFast.packedGroup 6 0xdc74e50e788ca439aaf9d019046a42a2af8cf21240e083483155ef9dbe08d47595107a20e08d482255edabda2dc45f28379195d57b6af6838506de2f62af6cb3d06da2d92af5c31d1931578640887ef1d1152fea5f851b2bc132563b78c950769575e06f849e96d7575c5a3836d16d5335e10b8e889997335c6658cce99af120c66b55e98ee60ed2af3c4f528b5579606a8100abc710748934ccb88fa332aaf0c50d15e9577e17795c3049d4ae695c8664abbb22a433255db8e921d5c3744d219a42141458e55d9888611c2aebc38506de2f7aaeac51b0a1a564aae9c08d01264a0aabad3672aea4cdaad7c4332b5e10e2a81c3c9078e10c246bc751029a540c1b4472591ae1c9240ac29d05b91b8627c86e09013289453c4743873a1ab4188827b0e86202440a8e059c0a05f41aa55d18d2214342b18c90ab9f296423c8a56ab9b11fc6654c95992a1b729dfd2d31add4b562b493be944f1d8c28d92d4944b2894513837d14d5572e194851b2aa957261f684f6ab8f0dd41bb8b7aab8b0fd427b55c38fde2012370c6e128b505ae073816a944b0dc41c48a24ab83228438f55bf81c2128aaded5bd2b7e29dc1948a0eab7f0c841918a1cab7b1ccc52a832f141156ee44387110dad5646143959106c956e623c8a8aab6f0a2c34455478ea21d5caa355878906561a8e2c5672389540e3af875d01b2540aadac37116c956ce26f8432ab63177420255af87da1492ad6c0ad08e102a6054805eaa472b8c18b8af8a95b548ca5654858ede521291dd23b0852103c79a523b9e9a104491d55ab836e06b40d98aa4ab53156c2b28cfaab4f3824a2d55a58bba0ff2ad0c5952b41568e0768b1caaf71a54aa28b1e8dc3555c370541786d60e041c18b6e82d70e04abd941702d556862cb8656ab3f01f403d81a4ab3b010404c559b80ae1002accc6110459565e13d8c62ab2b02140d255938a062c5aac8c193060937de18e8df6aac703a42b487670a1e558aac7c32f0a2a5382ac6c10b06114b8e2ad813f25693a162b392e31d09562e308822aaab7044435585150652556a6fbc7631bed562628a955a9bef069c28a80e90d2237daac3c47d15fd561601f8628ab071d443a48c2ea60b0a3c982542d821e1ab4a1655818aca558a285c50f0a162aea6adc7671ab555fe242954aaafb0354a4e557b83560e041d8553f8ac654faabcc5a10b4e195aa70c0e903620e242b488c11046209c3d687b929c137de08786ad1bed2ed609e8e5c96732ce459a836f17692ce61c0836b167155de182830302324b7a745c3631d160d92abac151045955563b380e70ace558aaa1c5692a855416aaa9505158955ce08793a69cff071c73f5319827a0dd498c4d5b8366143c07585631ab555c69d28580aadf06cc703556d8c0e18f2ab5c149050e0d92ab4c1cb039e0c0aab3c6111a2955969b186dcaac7069c2c0887910ee1eb43d994e1a9c204c2a0fce4106fa04f4a0f46518ca61942ab0c28f06c9557e5a38389184155763b186910db54fde19093f68a270e3c59d45118a222ff4562851318211446288851d0a2a2fda288cabb0a222afa9fbc1b127ed556e07586951bed4fde073838127ed556601e8100aaaf0f341e484eeaaab1434a828abe921f243448785b292c3257c4b085b2a74f143c0d980e9274e4d82aa9c6f9028614e2aa8d079081a41ba9a1d343156a2afc0768aa08dc34a1427a46dd8dc21cec36e554f8ada1542aa6c69701da1342aa5ca3f08f228f2a8fc4f52a3e13baaa4c0830459551e2a9819309ed38060878e00a5d74baca2e55458d221a4c56955438e46235e46b8164aa831a5c39951c5a38a5222a9fc38325993a0e0d98e070d221cf4741553d81d205a2a9dc14b0ade15422b8c571279d37de6fb86daaa73009400f80b8aa6f0a1c9605535823a0c22a99c1a70ec6159c28d91c50e4d54c608984daaa5f54c4a978b58aa63039c0748c7caa5f03ac5cb5343aa5e4d0c59a552f81ce03a45dd549189125242a96c3370dd1524623e8a3ea5c74b8c2c04dff9bfe5242a95c0e7026154a61cf86b5191a5202a93c7670ac61602a92c48f09b5548e1978315195554862b38389259918b6087831d0c5a4cfaa8fc117094554761439336aa370a1c99b951983260c22a8bc10f1c0954562a8854b029e4ccaa89c6ab09b95446087813082c3069c0b08130a5f74bec35054eba9d61ea2a87c80305dd419e211841720cd54362828d1eaa1700ec1ec550986b20692a83c6ad063a1b7aa82c50f0a3630429dbc1b101ce0e049db8132aa0703740d2462d8c5a04d2a80c71d0e32472aa7fc55508c153f62698528a9f705540a684a2a9f3146c3b681350c5a1b6aa7bc11d060d53d620e8f58a9e7144434886e0a9e33d6491a840d247952bea5787c88213147408454ef8a36305aa75c80105dd53a60d58389118153964348820985704fc61594229bff07446ff8eab055e3bf20b4c16902f205aa3ddc7bb1d0904de3a887490e5d04ce09b817b026553860be8164a9b712342684dc7858e13346e354d78aa615d2a6acc7308fe2982534ca6929aa28241888a0aa9ab0c741948a5094d329a4399830f143953361988af8a99701640fc54c9a13e3b0c2119070a98b0acc7b048af8ada1cb23f3c7e7115d518ea318b2d0a1e34aaa5fcafb0a1e338aa5bc15506d1528602e92de99af)) (q (ReplayFast.packedGroup 6 0x1041f783de82d70c840b552dd8d76147c96e56e7886614aa0a7c14f005d5b960ca846b0aa55b8e27884ef03361d5c23a53f9a7f20ec2b70c46f08e21d5cb6fc19b09ed1ede23784710ea21eda9f5c15527d51c1e19c83bc8e071c0c38385b2adbb193495156db8b8e12c438d82c32c295b6637f8730adaf02b423a56d5808a0f7ab69c4070a555b4600c802b02015b3e12a94a0ad9b00fc04c484d909a20f2b65c6670ec15b26168929aad8f137c291484b8b12188a421c84b10855b1632696c38efa19aab60c77d0d761b9ab5fc01f02015af611c930aad77137c24e56b982ea2642b5bc24304e55ad603d8081254501d694e8075044605043c156b38cfa0a02220c60108814c4e3269313287d533eac594cf25451f5e0f3933f04221f5c46256b1874e1af43b056af80ba5ac2aa8c6bb0dd1419eb5790672aa15ac62f28400ad5f3b0475b840b1d715ab6035806914115aae3408296ad53019c55355418d22550233fc6830cfe1d8235fc6bf0ec21a0c27b5069896241a2845c4b521155a9e4268830a71b06a41c881669ba319d40678d771ba212529afc6f50aba1c7a93dc38724f5383607d80fd270d382e1b280e30e161c1424e48c9814a4d7a42ace0d1c16069233cc64503ce232232fc775036e0ed441188bf0d561b7cb4c8111271a17c419786ab0eea06dc1cd847d0cbe393c1da8823103e1eb443188871b9e544ca3d86790a6203340278854a71b0cbc9c656a58d721adc2d9569b86565a6ab51c60d1b895a863bf83391b515a7e35585090dbd5a7635d83ed25ba066c23a569b80ce4e36a2e938d27555a6608886ab0ede0ed441187ad10c622fc6e7947b09721b6aa89c1110a12544ab4bc74f0a3e36fab4ac3ed2889531619793aaa03f531480f5693815a1934951864d0ef2115c33556918ef219aa438c6bb09e915ae26592bd10e215aab47c5c50f2619d494953b786424edab46c5e10ec15a2e2e583dead13173c1ef5687895e131c92a568583960992939c05707fd1fa63f482528fe70e8432287f304a52f76939968517760dac5ee568586fe0db4629527397d249cc62f561bac3648da4a8c95112a600bab41c5950b3e18f2b40c1d30be6427cb3fd02f046e418264ac32d192930ae0d48391185504262fb8108acfb182431e567b8ea21d1433540f986864b02079c0f9000a03cab3cc7710ece33aa6a2c5bf1a8939be2ab8e6e84c3184413056298b9258a261bc175186d545e18e9516a60b1c1498245718dfe15c2a7bc6c729ed52862f294a088931c1c22452a787924a9a3fec1c70ff9215e06688569a9308dc6a454ab874252aaa06c3a9281953be32a864d04e1325ea77831b065a325aa77cca506263342a00c32b065a2c7260bcc1729de5002b3bc76d0b0159d63119673a5a20f42b38c6231096225280bc2050416405a93bd0c1238e08048264d21a4ee3484ac9c51b2b2559be55f851917ed59b655f8505181559ae5e681e7175959a627d850f1581599e2d9890f0a0a25624edc47d13b5599623e8d110a362c32b31c3ed1c11598647190db098612a47f8565f96ea156c66f565d826a596e9c683ac90e321c4418561ba4aa12dc8014f6d9eda586c7ba4f6d896a13347b65659a41243541009064acaf432482a820123b959567b48f7d04023f629cac5c5007213349ca86a2aca70b341844ed59daa58c6b18820d03fe43ca2efc5df03e95436a868b1b09f62c8aa86c50f2a19327664e831915f15946143936684c3177c130537d8a1a4df26b4cd6917f543de77582051d8d3b6687b8f59040a3b6287bc20f040643dab27cf0f218a081c8e6564d9e9a3b4c1008ebca037406c87b909f03fe3d6280dd01b1d86080476c501b841a406ab25ceff2c9342dc1039196ac8f103c7755645ab0e2c1ab21c5f70bea34aaa63c079298d590625684bf24a158fe26284bd09563fb2b1ecb6b17dd58ee5f48b4106de2f72b1cc4c7095e3d2276aced51d7e08047a9563788fa2cfab1ac1bd266958ce3a887490e6158c684c8207202d58be607847d1801583e7bf81ff2c1d58b61e483c7086550566b185c90076505280cd019068158ae2e290a0a027420c1039012a037406c103909e9f673ebc7de84b51f654fbe6b193ef1c414a9601a92a4ac430b7caf282d6a1870b7c80cc2f105b9402e80590191d823ab41028eb2a033406410581fd1dad4066b108f0ca017402c107820304124062805d0c32016081c82750c3841a07fc86156298b8216ec84f56279ee212dc84656258b7a170c2e49234ac47177c96f562184023b2a981c0352605587eb0f84cd096e46f2b0fd1a709724672b0ed61d1d3a3a8425a8eaaac3b587426684b71e91587679984b91e51586e25b908eac3319d4350500fa0de403c1038eb6ac2f3bac1008ec6ac2b19cc3505611ac223c7c75a82011d995846b089613a0c2081c806561183fe08348684841908210fab07cf7f040e42849b98f70ac1b41a47b484b920e532562f98c94ac173c2482581ff217d5826578850f1999581e85f91c1040e3c22a32c1e728c9581667e847d19dd580e7ec841d1d4d5806b008207041a401ab00d02f03fe42a2af1d5e31dc6106c77555e38852578aaffd5ff1e3e106c78955ff885210748ee55fd862e2b7a970c46925c157ee83891290466477aafcc23323f957de01c84cd260556fe34395beabeb) (q (ReplayFast.packedGroup 6 0x9460858aa90ace2afc1c8876302fe28540d483e107da2c5cac986ab0b023a1443c817d27e908f60bf9304842b1c14ab0417f957e099c1288b1d047a08540858aa91592085c575826d1ca22c6c58c876b0c8605fc1758b1f0fe60e44310942311a617ccaee42eb84da2c6c3218251163a1dac11e8215037a1decb28870126ce4cd457082790616079c356872f0be60bac30c95dd100905fe1368b1b047a2b2410b8aeb04a22c740858aa915a60e2c0bf81d30be61c043bd872f27a241820bfc10b15522b4c1c5826d1636094458e957b02fd09460de877f0e0e099c5698251163e2afc0e9810b15520e2c11e8215037a2b2410b8aeb265e4d9c99a814d066e0a6457085a10b32079c0fa81e32019094655f87eb15a6074c0858aa9071e0944310876515a6042c554838f0fe608f410a948928462bac7288b188fa71dfc36cc1bd0779094631088d30fca090211ecabf04ce2b241368b1b0c86094458f87650fe61f4c0de810b15520e44310818515d61b641de877f163a06b42f98665047a22b40e9887d15a659dca9b95928db30ccc19b8ad3163a074c2f9823c84a3099c3e981bd04a20cdc99a422b845208ac0128e3a86a30fb4ad64251963a1f4c3bd826d163617cc3b58ac90c862afc0de810b15524cd41998ad30716074c11e86191b0a2afc3e9810b155206f499a833315a60e2c0e9810315d604f411d8abf15a6074c1938aeb0be61dac56486430fc61f7c45f92e910160944744835706a2026c586873d04f21b64a6781dd203d08f611e87e70cc91f4e3e987eb84da2c6a3e9c7eb163e2afc3bd8ae1037a501c3838ad3061a074ca40914b0d4a1d0435a8b17294e50c40f3824f0fa60842a53c5f51602147c37354818ef606f43838ad304f209ec5758701266e4d9c0428267287e1cba8a5c7eb163e501c570877b037a1c1c569830d229650c61338ac8a297190c0f3914b049d501e58e87eb163e1dac57086ad0ef6099c564864303ce17cc12792e92956228c37986650c321cba3f5c7eb157d1fce085856715511fae1368b1b0c42042c55483910eca2b840de82671592079c321824f0fd64ba43f088a3047a19940e985f315a62c743f4c77f0e0d042e3f48b1b04d2042c58e96a115a62afc0e987f3163e0e34564877f28222b840f394070c32077480685df0cd53a3e0fa81f30b3e3a3aa03cac915c2079c5698abf03a60774831900d08ba5284aff843316014f163bf8da88217042c6d4878116361fa624480951429042e3f4833315c24f14134810aa78b1fa458d833315c2042c1339305891228523f4cabf0fe6501a0bfc5f3241103c61bb80f082170c2c35687f3163e1d8c5648abf0fd22c6c136810b142a2c5cac981e7036a52040bf880715d621f423f8581161a15542ac93c516311fa655f830b0fe62c7c3b18ac90c42190c0f385f3260a1fa433254118efe5bc2982c6ad03ce060c04e82ef142a201413688a91636190cb77417f86f61bdc10b930502fe060c1ab947905dd1fce3f9826704d228542448b1a8fe7025413987098c7219e62b98734849b08a4041959482172c7c55f82690fe6042c569954503a60e34832884703c63c8c00992090b2a081c96f90d482171e046d4830b04d22b241368a15013a2afc0dd85790d920ccc57086ad03ce4c145758149021620143f78253049a19e431f8215161a513c72883610e9e56fcb6f410b82920bac177827902160d941b094510e124e423f9c7811b520c2c58f876304d22b241368a15013a2afc0dd83a3280e0ccc57086ad03ce1fcc575930586f6085c37b824d0fda1fac401880d28620bba3f9c09d02921fcc3a7944f06ca085413c824d2297570c17547f3829202742bc914b0fe608549c8824d034a1fb4085950e8fe74c1404e944f1ca21bcca8f87f3161a0fb42428b00a80f2c7c569954503a60e340ee9064a5cf0ccca7b427f8cea0d1c13f524b86721bb27d9c53f093939667dd84b72349390eb0f8fb28213079c0844e3b8b3e169c14d95769c570c9419887329c3b56fc6b74e058266379e0d894109bb3033cb594db3ab7e0b5a6d0c5c10b7617149344d598b7658aa6a3c32d299933a6596832b19d12f16247924a974f0734b424b27a56e49fa4c3ce09294253da420c6bd06091ffe3ff821f1bce52a46ec83471c391ffe4208001074a0ea43ff8ba690830e9c1d28bc50fff3874a538da1047208cc72194a51bb11c8e1d283a7059e0a52390c51b06ab0444b4d43538c0618aa118c3d1272608c2164cd590ffe38ec1648db313ca00c4391805106a6081c96585ed0b2e0d5439047ff85924c7c6d94353880e0b246d983531c761d0e02396888e4715e42bd804d009e38aa390cb271cb10d562328d4725ce22421a9c41b00a10b2e4208e208593261c02841418ce6125a078c31104f61ab437b87630d2638143ff88bd11960b2c16494070db21c8c3908037097e16dcb7a880f1c820d541a981410c0608d43a1865b0a3603c43d092cf0c4d5bd634986f70ec609ec1888e050d5a22f436c87ff0592200c10082eaade71e043354e059002202c7024c918ace06b4648498f8abe263a39cc73b0e72123c26d853910d221820a7c153029d5b7e295852507da5b7ab72c46f2dca4a8ab6fd6df08e95bc619b8da8addf17cc33256e387da5b8ab75c15527d61284b7556ed82aa5bae3858364add3) (ReplayFast.packedGroup 6 0x3cac1e39229041a4e0c835436baa0626a44a989bd130a0daca81832512350dae4d483cd21120f2c8408985137e27041b58e4f0a5e26aa4e0d593270240541039092937f26a482e49bd9d7a254ea81898503a6254a4d4c59b00364a1a4ccc5c1116925c60d8832b2bd124ee1d5827692330f1c1e690db245a23e67fc84b72499222e47c959312e20e844e489bd014a39344458095127606b44d489c1133226fc9ee89189353222c4d488751fbd222e44589cf11f2272c4e2855b1b613f7e48c85050222393444589cf139627142c08739137d26a647c89c91c9a564c4b889bd014a0e844d487909c9b222c4e789cb138a23e409f8db1812a24ea4e5c56d1b6127261e483cb2b5926a6088891891f326a447c49b989f259824d4c48908fe2724b4289bc911726a44e4888b12765a144de847f012a23e20c2c37b030926a64d483c9079611f4b2849a9891223e24ccc3c9079a35bc4cc810f1231222e72689a913961d8caca959312e20e841e583cd035a159c4dc858110ea21f4445948b2af53936ac9897107920f2c31f864508de26f24dcc51b123126a62b381ad0ece0f2c1e689bf1c9a4fac4d4813d06fa26e44e084fb0b0221dc3d992d493730f341e583c90d76551c27b95570336147c23b89b908f226f2726c9bf0ace0564387802d078e006c1e489c50aea39344e086bb2aae2464080851f01d23f7c7eb8409137139362b381ad0ece13ec726941b0b015a161e483cb2a695946ad689bcab27564c1339561137a564c135847d13915076439885293b30be40fc49ab87960f344d593eb13b14f769ee941ca9131884a44562583120ef2ac9d6252b2558ae80d8ed50e3a5842b14c1bb266958961349561078e0f242198a7a9b630f2c1e68db0a5ab4b5448c55cb8a3e571e35d9556ab2b0f241e686ad0d5626646b789c0ab2755844de847f11f1550e07686972a85558632a9560aaf726a437a93eb138955861e483cb016e11daaa2c193031605da901c3c90796193423b513fa492489c25a925aa13740a49019119046a417a814d13f2052426a89fc233047244fa642c14b190954d6326846e93f3146c282953513f21aec4f8553589f21414aab89f0a05b02dc816550f86ce0d843a28dd71b5154261438840a0730b0c81c54e3828a03ec0bb54d18d061272a67c51f2d81527e0dd8176a8e306cc51394712a2d06761c4819ca82f0674a0b949ea99b0cc41968afca9670cd4a9b54aba9560b0c42954aba9563dd41568f62a9570aac1629040a94f1d842a18ad8a9371cac3948760a903145c28d8acea8f3114c9515431ad4e122aa07cfb9234612dc8dc5409850e0d0aa03c37129114fd6043844c8c0f181c3048760a793146c087831d28b94efe1c795ca85f70beca8453b1aa5e2ab40768ad6a73b2e5c67095211a592c5e2398b16a6634cc4523532789f654fa982c1171cc14bfeb12962925fd4bae84986d1212d4a569e492951f7e13047e75295898613148f0514b8d761b1c19f4d858ef6361280fd19d0956469a7fbcfdd097a3f5a73dce7b1fee13048024e7b898613349304e77845a08a430a83649ce7163c1414e71ace61612730c6bb09e5388e7118e61098213347fa4e61a006130c92f4e2385a6388a72bcf71055640f271dc03907a9388e8e084c1239d37b633a828295eb042c57a4857895a215a659c3471966088a6edc47f162136be281833102224baca894da58c9a56c26c0c0ad2db9229645286649aab4e740794c6398c601a40358a0498c728f40338aba98671b1ca9a4c2b87da5b5a593c27b276251e46314b17964e4e2a575c6c90bf10226044861704592b6633f84a290e70ac416182c71f3d214e42982af05824582429cfcf05523eaa3ecd205099a476a3e4c10f29c6545a1fcc2370c561f6499342e3827a0df40b342a18c9a0fe423a421fa77e4b020f4c315281d0676a4d94172b8e2d8a0c7c18f054236ba0c7c18f263e1ffa0c7c18f1cee4d240ce41a1818a128a0cece7b1b5e388c0c78e77075251046ed821f1bda00ec1198873068e1f1c94e932708ae395a0c7ce7b1c46063c6d7803b15b212d473094b31bda2bac33a85c10c320efc00081c30eaa0e943a683a90e3208e43c4872f0f8e1f243fa92cf1cbe395ca688ddb0c060d1c13f87c503d230ca0c7cad9096a3984a598ded099a360406b84c71ce21864000819d0eaa06843a6818f032e1cbc71194a9293a05d46ed82d3068e2154171885295d70ab47114ad995b252a46ed4ad995d62b647304aeba96637b433a86030b820efc00081c31ce617646568593105a1fe41ec92951c45087e1e7821e95b319cc73983bf00021764656882d1c2e3552490c5792811234e19981f890b31a0414e480584b64b7a3f9c3ed08621144ad647eba95a2cb23f3c2551b4a20aa3f2c39f021e1ef2383c19306c9094642c8876847b1da409f85610f1905fe360830706120a2c1a1410b82fe2854085847f1619042e085823d1636094458e877f2855042e0bf8a15157e042c554823d1636094458e877f035224844918b1f0ece159c23f8b0d0c9a19ac30c86370c6230ac56c96a516323ed4575453ba63e10ca128c2510ef605fc50a848908fe2c6ca158b0c85d7080c10386de84a32c7c55f823d1636042c554839102fe28542b3847f090a2c34580864d04a211bc21d8443163204fc37a853b1b15))))) (q (q (q (ReplayFast.packedGroup 6 0x24e41bc89a6924b2494497836f129924961b68385126d247e4a789cd06f6269a48dc1cf039a0d841b181950ea22e9a480c90106d223d2488c0b70caa2e9a445c201223504b64768947025a25bc1b6838712da222c4be490580ce04ca47dc1cf039223e6902905f0562456a475ceeb068e3be2439d6292da104b60e781c9025a49bc16b8968825b0c2c476887312da073c0e481cb039a23e44b482dd06720ccc072897b122225ac4ba8515025a09b44bb876b0be64cfc46188bd0f5e20040999517068e5802096c911021e07240e688eb00ce04b43d488012a2e51a41a38eaf04023baa096c1af00ce04b247cc8ed10e625b41b9894691e7019c75a48ed8392072cb0848e58be64182471c02700320262447c765291121ce0e781cd0b6224c4439836103120d8c3a283bd1222072c0c9874f061225ac445897d067225ec6fb897490e7073c0e685b1126225a49b3836112fa06240ca8199071e21cc44781cf0392214c832488f874600649584873926225a41c781cf0056072400c891101fe039c4398f6686d305541b4488b839e07349b347edab0630aa35ac3331b5119260d685672ced16b60d38e410ace204ca0f887d02523d022d4c74f0e8e58941b245a3821e1eb440181312a2e0394a3b459b89be100a299c6151a29145e103820d202912ae00d877d0c91129eb4f8d4f2a25105e28289ce881b09541384409899212dc8db43eb8912296a1f1c7570e921b9a1ebd0db11c626e447c43cd840e3dfa1e5c4c10956487a1e4c4bd0976129c9124369839e07343858368878f0f1c1c1838117350f1e640838916ad0dae2958e08822709b41a0402d805a3c4c20b91dc805b10342058f1e803758b400d40298b8a0f5a00dc9a9003626f44fc4023ac1e587200dd62d022600b4014801b004626a41e4899b11f638b413589d312e6029432281e704a64ba440f886c8047222c011826d11f5008e44595930046168c0fc83c7079209b447988ed03ce3b4476b840b1d9d044e08989dd005a27a448241138036268c0148ff90a2e42044fd89290d6a044ca2e87a90f5a200441182ef03ce25e44369592805b58b44d489f0805358b401480230036168c0fc83c91352277448d899b04d6018c4b981e7005a43941069383202100b600d899b13ba09ac4b981e7079238b44e983cb06d6439c2dd802c86d70f1c1e5846521ad00b60f38ff906d61b242eb85f9111e232441c87ed27e20faa014c9bf11ca246a00dc36b07c6166c00d8335250e0cdc44583c9079a35bc7fc85172c5a247c0d8802913f626344ee811100d604d4492965a80530f1c1e480291bba2612014c59b00364a1c44583c7079216b4716826b0812377401485a9045a4e040d88ff9005a008c00d83cb079a275c4a8897313a65804088837f03a6085c1d689ab104e207c72e92e91192081c8468533210510260d88ff90a2e00b40118029003626a44eb8951022210222d6c88b0362166c00d92871ff2145c1e383c90b5a208c3d689bf026a04cc08889d720ce0b1ca2a45ad8b5a222a492c3c70792419c1619454923f58b41e383c91bba246a2d6cff9275510261bf965c87c70f241e68d6f1ff2145c7f683e3125227ec08889f70eea393c9d385550aae250464289fc87c74c041b583e31fbe4e04ab0962d081216b403588e580d223922d6cff9078e0f2496a8f008813102448d43e387920f346b78ff90b5a166c2d485a30336480cb168409124a239448f891b00d20f8a204c409137f01ac03388fa88133fe41e383c907963c047818f05081226fa980d38304d64e0480549e987920f2c4f443e387c63c0a96ac4091e053fb61b58fed111546beaf78f0e9b631ad46d84ff993523fe24f4d5ad13d146a62b293189ff33fe4b16891aa17f5544844c5230dd94206ae5836aa0d71ddc3744fed8efe564c7f6501f83160ef27fccff927064e04185900a9ff30cacac94fed877a062c9c08fdf8d7a0c1a7a0c7670b013cd67f68fd7096a4d6a726c7471c993a1624784db02fa4d72347c68f0d164cea717c6ad1c5d0c5e35683170db50dae28b836b07920f1cb734e4d8e9e1cc2717c31d2add36c624795309adb06ec0a4950e9aa318649fe4c898b7635b42eb932a93f323ec4f8c47f0912274cb4289dc93d311e424189e893bf1db4493483f8b7220fc44849d587060c8c71749cf8222373a4e5c7811b5127261be9376938b19146a849c1ab8221da4dec3c9079611f4ad689d293530f1c1e48ddc92570e2411e4923a03e130425491bc8a2f248c4d484f92b8e145c49595030a36277a495c3c7079210bc48d45178a3213e4ae38517125526a64f885ad0b3616a42d189a8924713ec4fc89229353143c492495383321d8248cc6bd060516c60a48360833b0674a0b44d58ece3a121b5c3c7079237f41b54301850e0c0c180874f0e0d0dae4a9836b2a0613542d889bd123243bc10181ff1352424a48cc20d041e081c85f8919202926f6a818ed31e9a08041028ebd12323c2226ac9bd09aa3d3410593831d7913561e48f352a060f346b789d71e8213541b58f0906660cd4445891b13be06c43b78c88937b540c1e483cd1ade275c1b59383137a270419983351116246c4ef81b12d3227524e0d503137a0f241e591af2352582c9c09561137f11944e949bd8412083c84949198b364c0448c89d49353388c4ea4953878e) (ReplayFast.packedGroup 6 0x257c0fe81ff04024a3a11fc26d129e50f44738826847b079c4a54027ad6e026a00cc16911da073c0e6802b26ce026c10b8937004e00641c2886d0466269c47e8917136a1db428d8099039e0734015936711fa26d404d963504da0c2c19989b30be61f5c4ca4169847e05a411e802b04da23a43bd847f2856255211ec23f02d2073c0e6802b26ce026c121827312ba06f43219335047a21b44b6423d8616026c47e8333121a257c11e894a847f05a40e781cd00564d9c4a78925047d05a60e781cd00564d9c0b482e7134e24944b642e7804e006404c81cf039a00ac9b3809b04da06f44d993350ee225b443688fd0666245c4da89950a3651920b4c16906f225b211fc1c92046072c44590a482d3238c0e781cd00564d9c04d8169127e190c4b6836d10da24e447e96350666242c4a1830b126a08f60f3810f0d5a577a0b4c1cf039a00ac9b381c9039609b449c892512d500ae11f823d128a00ac2b189ae805700ac04d824302d20254137423f8f3a247c04d8217047e25120b4c23d123e25143ce809b02d224dc10b823f9252240a0b4c23d123e25143ce802b013607340b489a7042e04f4a3f91191026204440587b90fde232c9c6888f11ee271c1b482e682d308f448f89450f3a026c0e48e39104e207c41087b925d2202c3f0947f047e1c9c11a816920be116c4d7905509864d32393c79d0136251471c881f1042202ca3f88a1104e1ee448f87270f1a247c11e88fb12de26023c6c91f12c208f448f81c9039611644d7934d0982595a11fc23d123e1e7404d81cd22323a244d6823f047a25143ce8027003218844d9809906d311546c042e79d1226ea11ec91f128a073c0e6836906c225440a482e70f1a267c11e89348f1b073c0e6836102920da44a2878d0ace24f23c6c1cf039a0d840a4879d01360b9c4a2876902720d8c379891f0392072c3c6894703ce25a24a3d3fd0362242a49ec55912790b9e01581cd12a2265c48f879d0392072c17389470f77079c04d42e7839e07341b08149005624e44a28369138615844a8899702720d8c379891f01360e840e5845f22b6446486782e7048e1d9c3dd491f928a1e7401581cf039a0e1c1c8891f0b6224e24a2c79d0056073c0e689cd11da0db41c289b70b6225124b7c1cf039231640b44965908a531a4a0c09b123b090c137479d8f3a00ac4a78965129a0dc447649078d4a5632473c09b0742073c0e581e7048a252c619895927b62432452c09b048609c23cec965039e07341b08149125e00ac3ce8389129d1f6e33e87db1abd1e760e781cd06c205241b4802b129e256c11e892e8057026c0e7802b0396073400c8941114a239c4b281e70eca1e742d88363125e1bcc48e890712920e3c07380ff1ef51e764a088e712ca1d9404d88a503ce073c0e5894d0dee24743ce894904f642ba48ec09b03ce190c1d088fd12be24343568c8d28d1239e452859d0b56239c136863d013607240e581cd03ce24744a34969a14a08d4806491d81362294473859d0b5609b431e81e7039a07240e58909203608dcb0048a581362504321859d0b56239c136863d039e07240e581cd123a0da42d88951133e24d44d2894b0ac20e443b2862121a6418c10088a4923b25042ce85ab11ce09b431e8969134a252c48e862112c124660e781cb123125b60e481cb039a25ae852888b204525a647681cf03921e7419982d692c307240e5942e928316742d588e704da18f404d8a0112ba25040f389a112a226cc1bd88ec92a3073c0e581cd06c60d843a795189283073c0e481cb039a25044d985b1127e0e444a3d0a5201a08d486949418136072c0e6821706f64292499c37b042e4472452c8a5284524b609e954291cf026c121827301360e840e781c903960734473892d12ca23a44838767013a06d447689331296079c0878ead1d923b1c15483471292253447e83690b62257c4ad892f0a364b8a499c01b0b5e073c2ce85ab0396169461989592cce24c44b08919866e2462498c1110ece0cc435594f928ba1c6cab8492d91da239c3c0809b125a1e7447186b51212079c48ec9a506f62652484c1c90396073475682331d8d239e0e781cd123a23a448488ed07220dec473492d839e009c0e680190b62026248ec067120e23b448e892c925307240e581cd214a07fc811491d87220dec48581cf039a16c448b491b8392072c0e682332c01241e2d7859d0b5616944874903813607341bd82171dc1239e47a85b111cd23ae0e781cd11d52406101901491fb5a8447e48ff9866149247ec1cf03920ce4b6882d490db21b447e894d071624da47ec37306ea24ba436c94913020de4499479d8f3a25244c0837b13251e763ce8377071a25323cec96506e626da172c34f05ca0b9c987412d8aca255a04dc12d11fa193c134826b013623dc47481b70eea1e743be866b0e421864484838707662084450886d0ac623fa3cec26b0c9e1c843ce890890db501c71f89008f3b09ac13488f7036e241c19693ab104e21f447f80bf8a1a549a04dc1cb039a04b447e864f04ca066c04d8269122211fc05f47218ef250a205fc9bb039e072c05f8c330612278c35e89eb0e42247205fc9bb133a247443688270f3a06d403380be91fb246c481812d1222122447e4903825a246c488890308fe279a47ec47d11f9246e096826711da025448d8925129e)) (q (ReplayFast.packedGroup 6 0x268606a829f12d25274164499f933a1f0414f896905920b0c1628d992afa35924cec29f03b9265e012822e8f830a7c4cb82ab12d20b246bd87c0932f265c1598e309337285c2818a1c932f0a7c6b989691af60b224cac01325bd0a8e15982a293274af441687f5019619d479b85c5257a25e4419831d1b2d263e11a8352931b004c0fc497b92f62c2a3edc3470fb5262e01c8d54931300e407b932307a526162e382b12c312606350858f261525fe159968e92fb28cc2ac8a2e92bb25745c4497b8a0a14646824979a57a00e46ba497583ca34cc1038d3a92d31d2c3a985550e6225a44bc8975237d25e62ab857712ef15942b18b9e92eb25a42bb8567172925ce23f8cd4893f15e42bb80c5093e359a4b7c015004a04124b6cc130ab230324b5c5630aae30724b4c969012a15ec4b585570ab2344c23f8a9492d715dc2bd896b08fe2b524b5ca8f0ac62a624b4c555252d17b6026804f0bd9258628693608df7128c37d873092bf3544335495dab6a2dc24adce4715460dc455248d191aa207446888631d0916a619985a92b220c143a2901e90831dfc80f884092b319a4b6549578c6218dc2d9472d8aee560c3bb86ff0e5a1d844aac6330c76241a4a9c50508fa34d24a8c3392c69253e1d187810cfd253613688c692975284704494999ea146c57f49478cea16fc38c86030d4222c494e87f51965251606684b70929250e2e284c70e2e250696188ba927f394414e493d858e3e7249cc353251a52e249bc2172bc251fa49ad6692cd924b602d8dea92530554385948709420d920a1d56b050e23ac0a14925a1fa40d411a915e923f41941599034923b1dec86c491b816a00ba48cc1b52ba1245e37b892c90df04fc1c4935d122e21bc094936c922f04fc9ae94e529d12456a5084732d5d244e7a7841d2455243e37f872e921b521c22a93ea92170114a4a49098bba5a32381c4fd0d56155c247936f11bd006e00d8702829f006c0a74091803602420a3c01b028d241e00d96a49207006c70648fd80364f8247dc01b2ba5194600d865091ef006ca3748f58036470a479c01b193d23c600d92c691df006c98448ed80364bc237ec01b0df923ae00d928291d3006c942402f803600ba2d9c01b0b65239e28793bc91cb305c0e98885910a1cca471c7170b09232e33e8c88914b110c015487393b627423fdc8730ff5223e2e092ae9117156c6e44873909e122a436c0cb0cea1ff2408d6012c2e3aba3f7d5830e411f860d8965c8faf5b041a047c9832e254a3ddc525086d0b9e0d682e689ab06b426a479d835a46a21e5c4bd079506761d5819c8f1b02b4a3c427f855a09fa393c51f2d391c8e19a95088b5f1a0c7d942a1816a0a822d2c6ff2a9d168e2e48d5886d31dd4b3c434f81aa1c8a1a6c01b0486026c9c342e9873e5012173c76723890b96188942c82d706c40b5427b865e5212124c4072afd091e1c79554847f1d8ca79423d898a59020c1c1a7144d05967aa81271ff9050e3a78308804f1704311401991da009c04a8018805702b495140278136247411f802b004e1de400c809b0392072c0e6814311d2085c1b988ef0d6a23c40f39007123624220a1c0190056009c3bc90d92c5208fc04d81c9039607340b2818303ce050c10b9007047218e4855414392be256c0a1809b013a0e8411e890c8307026c04e830b0742073c0e5824712be256c4a58143186625640c1890c848f0dcc04d82170392072c0e682470d6a24540338ec71d5e080447542478136027418583a1039e072c19f898b0e66244c6198143035e019c4c485090222298a0b2c019047e23f4a08816512960dcc4bf41658136073c0e581e702ca2524486827b00ce3b220b2c09b042e0dcc0b28912847f00640e781cd00564d9c04d81c9039623d411f89b5128223f4a08894d122e26044ca81d300ce079c756423f839e07340159367122e1db412481cf039a00ac9b388f5004e08fc1238994849300640e781cd00564d9c185832f2c52269a123c1cf039a00ac9b381cb186626c435581110a3606bc3bc8019048e260435a89a72d3226ba123c1af039e073401593672b1226ba11fc1cf039a00ac9b388f50136019c0f38909129908f60d787c9068e05920c1c509022206bc0338a6282d3570c17441658136072c0e681e700ce3b1a096d43d25de094a00cc169003204b449781ad039e07340159367129a04f404d83a1039221b44928347069a253c47e890d12be1db428d816506160ccc4a586ad0b461f24124888882cb00ac0e781c910e60b52096c019125e06b40e781cd00564d9c4a6813d02d2026c1d081c9039604b48069035048e09140b2895d0ee20b944a588a5123223944af4165839e07340159367129a072481a834f0136072c8068245048e1eec4a58165129e09b447488f31219059604d83a1039e072c3ba943d104e207c0c38907110d04b600c892f035a073c0e6802b26ce253409e81690136072c471823d215e0d3c11f826d037a257499a86430ee20c2c09681650fe2094c0c185af0b3a16ac2d28957274e243a0b2c81d0f7221f43b881ad039e07340159367129a04f40e590cf02ca16042b6895712b612b44c7423f925e026c4a7943d104e207c40e92e91192255405688a51b0210ec11f93a912b508fe2ad92d6847b026c11e81cf039630cc4ac823f12ba1dc44528919121a) (q (ReplayFast.packedGroup 6 0x10647985141920e1b9a88ec6070c79446638594b6a1cf181c38645ab8c7618cc54b459d8b56167431e50e589ca14a286dc67f266542aea9793b116354236272852493631dfc4d85081a5961654abb506780b207ca823ca970bd940d619a86e8a067414c81982b31ec9407e21984390a3e56c280cc6bd066a41aa80ac77712d1355e42381e30026355a7fcc56728d93fb6327824301360ea43be89070bd93f7e27c95a69fa71d740fc4fb385f217b27cec1bf06820bdc0d24f55899a3dc279bc4c9099a45026f2cde524cd3cd626489b49daf26d4266935a9da3182438285b29243248436185b29d9314acaa885228af715ec57a850519b93b1e2cc849c9d130fcc2f3457b8a1e15ea48cc1b512321cf47034e858366283a72ec47d1509392606f93329c8f338458d83151951391672284c90996469a722d1a1099a472a71fc4c71f6d38d626684cb244d2a4e28d8a929c63130c26284bf246524264848400952f1b1436085b293372a5c4cd4e1f9dd608d47604e0d803637e60a785509bd7184c2f64de5899a132c9184dd58d0249e2274c4e9023d36f637186e50bd936ae68a85972595369e1c88afc9b47560cab64d9f8c0e18f4ac18d52996b2ddc1bc8cb49aef35dc6cf92090da647ea6cfc6d10daa47fa6ced29301ed2d861c88b60881753c49bd8f3108163ce26bdc45d08ae00ac6bd4d939b3a364c78f4d9d9b2610448f44d99938646626cbd5a916fd364e20784291e2931be48386e8805b00b463791d29b1f4a8c6bdd6af1bb935de8cd91970d9e464a535ca6b06f629e26a5cecd219242bc7bd8d4b21a935ce21984e7087135ae6a1874f20d5359e3808d429acb01fc73b4d5f80fa0262644c4cd0cea32226acc5cd1c25355e2ca81f893b3178c4ec4d55898e48226a9cb9f0c7935460f280010d020bf430385b29387270c9034d4f8d8e04744ba88f69a9700d44dc4d438eee1cba69fc1f9028e23ac0d2416b8eea05aa69dc5c1286222d2539c47914e534d60ca818d02ed34ce3a787450dd134166828eb7085241ba682c41b083a3b02585cd0516162dc2682c387070a2e22653c17302de069264fcc9f070e0e145cd4c9f99ca0e445ba43eb87d631f2648c07f0c2e4cb4486844c991b40641a14c8588ca31ce6c6884d909a122a637d1e908463c5262cd19b058e3eb23fdc7fb1aed30762959294974f49fc2194b9f920e1d625cac17f06812d5e82c846520ad2c2e1c88cd29607139c1ff4af78ace342256cc2bf20c92b5606a802e8a73030c06081a489af21e443a886310ce135c26c873d0a712a8e37a8f4110f221d4431886709b214e60be853894e329c45518a0901da280a551c0e901d6288a538ca1514b6039c5164a63832a066c07142498492552a517d4810e65289e47484f69403053c2a749ff803e12922a5c01b0a9527f606c811e8fd752b4a9187ea93f7336418a8ca68493092423f8bf493f31a0414c49e593ca11e44f2848318e515262a486130899151e2a387c893ef0d7c11743f98c060fe24f8d5cd14e127ae24295b893d3006c2a849e7811a00ba4f2cc6d08fa319a4f1c235208d27762b38559170505460a889db829a00ba4ebce512b7d247ea0e891f1ecd274e28780eb06421dd41c095808b530a1c2d449d1a8464f349ae45c98b92542a4e7c34d04c9273612a808880b3016402a81a4938f19cc4a249c3841e3c824dfc359034926f62e293a093770acc79b49b9899a1e4c9918028936f05b40d249b59e6a26d47f884c71fa526d625784b11fb926ce04281a493631af4a9649af8be60cc436e46f78dee0df464846ef8d76147c377494f929e04ac0938f64929f3acc0948e9080a301444a7492d80a224b2484c051121125660288958935b0144b55460780a2181a4d5c051294d26a60288ad8934f0144a4d42fb80a20bea4d2c05118dd0936028824c90b3014442c49a380a2575a35fc0510d7d267e0288dd492eb0144acf467f80a219fa4b4c0512d611bc602886f091eb01446ce468180a21a02477c051254d215602894509077014447a40df80a2037a3e0c05128191d8602892be8ebb014499e475980a223ba3a9c05125611d2e02892aa8cbf014495645ed80a21d820d2c0510349160e196850d1c9d15ee27d8af68af311cca01457780a224b4200449f8b1210fa248c58f0b1610fc00583e88593163c35042a3865e197a0c8c4910d5e136a028c2c903220a8c6a98dab041a0142164c96908aa0b22151c9690592116c0288191093e34ec1518da2893f160c0c885bd093e106c01d83d5105a08344ba8d3310724a7c69f846507d2531c02487e71a85127e0c88d4b041a368a249c1b30d56124a151c41b0b06064470b85ed105a20e410689751076364a0d1c4fb0a1e2c0a0cfccf90a0a2c020ccc5c5054506462bc8191033214946908d57041e01420ccc49f0e961d643744191893e1d2c2bc87591ad6127c0d1819f0e9615e40c881990eb21bac6908854893f127c9a4805112d20b243ae87530e9615ec22d8e451c3e352c3978e490e3211543358e350cc2267c68c449fa692279402887530e961cbc1e789ff0f8225a416485790aee15d40ac81dd2596106c1668599093e12744c484cd26a926863398cac933f081c2328da6933b10e4a2d47c1933a267c6de8e3105821f046fc89a11b1d267e4cf87c11bca26746cf82c71ae6) (ReplayFast.packedGroup 6 0x9048ef920722be482c7e687e3099a19d4401820716f5366664b820d20363abc29c901120c5325e84f9143138708cc90344918866013c756849103ba4b2c2ca85b51386325c6cc9080992f325c0fa8d03840e43124e1d23526024732248c491213e083c8284491841a08248e642fb801e3bb417d931f07bf124476142fb801e3ab421982fb07be3b0c0ee82cd1e4214861b1928287bf124477642fb9eb23c3c64b820b1d86077484082872506270a007cead0186030405d81cd00fe022468a94931b5617ec2cf85a707be013c17d852100824cf429c814d005e116c05481f51a06083400790849a07490c931846526aa14bca7d92528a4336aca498ead0866406c7578855161657c217dcd150b3e36aca4982fb20350f7ea4983451a2a169c2cf85fb1b56022403f81cd1d5a030c06080bb1d863cf47ac80410bae16f41ef933d0a7221541ac8f2124063bec73f94fb1e8d0f7e787913d118d07563be87790e9a1d143a38e2d04da09ac32c83df03aa1484681931f03ba10cc75d902725220b341b1928323a647b47e091530332049c1a091e506d70dac2945027a596165498f843303ba07248139591250647a48c788fb2631409e64b81f52356081c85d4ebb9dca08dc78a4d0383aa31ce63982350472444a639d027046e415a290c65904d609b471687470e8a1d343bc877d03aa0f7c05d8521263e21262288285187231cc39b45218cb209ac1368e2d0e8e1d143a687790efa1b840ea83df018602ec219801910923aec0ee92cb25220b342cb8363250641e498489750a723214644844d08aa151427b8d030a42476488b91ff23f2180c9714c89878244548aa8fc323e232248ea507d840e433283cd1dd22364824301884325c647bc83bc45524013aee32c826b04da38b43a287790efa1d1c3a683df03aa1b84424843325fe30e475d967f202241d682a88b5105a20e41a08fdf293253f482e4ebb8a720d9c75792832c253abe17b8340987308d411c820d2235212621983c1050a077494882cd06c64a0c7898ee11d363c7c7918c891de50a161428eaf046e3ad2370c1d507be02ec4248c390dc24c7c63984510e6d31ce421846518e640ba6dcc74b2ab11b861ef81d50176212461c843300323aec37085391b72404481bd10523364634301884325c6464422a91949b734b2c2da81dd009e325c9809081050e4a0c10791dc8dc34b2c2ca803f032636e4370801d01164b7c1b395ed2c91403610390b68dc323a437085290f093aee1ef84330032013c05d80c310924bfc75d8539201a4046585814925054036821930120a93aee0c9900b1d7323ec8334db991f6325a61cc84d046e3abc98f843326ed21364268891a63e3ad2426c0bb1dc23c4c30188431e463c5c97184551e39212611a8285041a08248864285847208d477041d587be030c0608d15292636ac2cf85a726f6075414290791d72212429c885520ae2c2c219845b20ee327ca7d907d096241d2424d3fb040e4042142c2391e2a08348f441d5a9260d1468a85a70bf636ac044807f039a030c06080bb03aa0a144248041267a14e442a835908b621342db85d718e611945ab9037240639fca7d907e909b420c830909908ca1c749aa855b172121266d59493011202ec2198343068255ac585936c850b02ec7608ebb1b72175c23287e70916012461c884883ab34542fd80890176170c11c81d5050a116c10691ef240211949aa855920190a1611c8089041a477496a91ee83ab08e4a49808900fe073405d81d500823c7c99e8539029a3c5c01784650092213444841d5847202240ea8f17050a3c4a9bdcd150b3e36aca49900b05f707d417d9576a27b0734abb82fb11f90f7e2038ddd00824c7c81f83df1a2940fe81f937b046a44f29bdcee5085244b281fd37b046a40fa9bdc4112c8d404e8098ebaa6ef4a0ca278b0a9b330a1c9418d98a6330c2c64b8307060a265414382d125063c548f68fc10da20494584499583c6211c2ca8994991307143018c88850b1194142513da0f210a475c503f881e104476043df8b2e0f7a756cead247a10a479c4ead881e10447ac4db981763ae475d93191d5912461198f20850b50c4986400f88ca0b846dc848b109220e43fa929f07d21244a638589206210fca4982fb001e0d14142903ea21f57e489e484388ca122c42194c69e7b3ce4798910f1e794dbe198832b16f14db675a905516ae34ea9aac48b108610f299ec8eb06814cee049802ea657146c34c531980a61194426530991f60d02980d2af25e30cc41958cd0a01b59c42455007a00e08dc80652e38b82131c38b9674a21f1194a188e209973443c119919896f735e49814b6f99722dbc5b1837b16f54b5e4c38d20a5ab119469d52c786b636f2581c92d1606069295fc6c7023a0c1c1668c3287fb0ff41ff92b18b2a539a956d0d31e42081c90352ab98665abc70452a7a8b63f7cb578c32a5270e9c9495297a126083c75e5293823a26fc960528d823a1b1c1438308954715645514b6f86da0e1c5b7528792b62ac265cc38507220de465c5283a506334c1bd8caea50b1de43975283870e0db4660521f8d020b72901c37f07160e345bd51c58d0a0b5a8e1c62f0c6a1bf482351bf808a5a2a8d4ca97061125e62668978a3271dac36f410b87ae042a7ffce311ffd34c669885670ab22e72489c913084e)))) (q (q (ReplayFast.packedGroup 6 0x2fac5f884931571003e4249349001d3c5e9788af1065a2c22776c4df07f93b9e789820721912d7685c82071e012126136800f0cb202ec135863916ba115c22e8095288239fc585961129423b9c424820d2046415c4219058909347a4424911a9dcf3c5478b88431dc13ae60f2800101863ae429c4b5d801e18e4135826d08ba025422f9441087210cc27c94a11dce2dbc8058ed51ca20c2c5ae4ee7801e117413584331dcb5284b084ebb829e1532642d05f1e3a08349004b5d92ee597c6428e5a92ef155c4bb4b53a4062d4c1c38b5c9d5f404c11996011dcd3a261bc8b529d0f0a1c1b04e83ad6a101273fd5ff1a0a08ccaf14e6585ba12841eb4e1f86ba037414e4b5186da0e145a8484d909a10ca317c6350c5e19a46374afb8bb22bea6dac6bd206936962b38b7e99430c646504d3b9e16471c106904c992f0fbc7164c898ece4d02642c55b2a4234a23cdc5bb0f3617e2639c01918dd31063a58100987f079c4644c3989f210dc7ef4c1d9ae614925bdc3f30a492bee2dd8e6507a1277671589dd063e0c9c57d49dd93ba1cca361c6c30bcd2b363618e8893bb0cc41968acc83ab0e940d2400f84d609b400794a10e6e0754364877d0cd61d44ab389dd263e077414f95830dd24a441668363183a2dec04a8b6e929b10a44a64b7babfe3c845bd820721a530760ee931f012a1f8c14f8b6f15d72bac5bd820721923dec85792a921a92dee8ee920922ba4aa47e54aeb9e463c4c74d92a91de52776007826b294207543be866b2ace232e80d88cb050a081c3a6494d883a4a223f1d5ff046e578a3efc7790cd61d44397424193ba56a45c441d58e6e09ac00794a104da1f7c1a0834303aa0724965803f02264afc2ca805b267a10146d296b483ab09ac00794a120360904135800f29421f8c5bd81d49197401c11a8239214907563f1824104d6003ca5081d52be51f8e12082848fbf090439b826b001e52843ef81c9259600fc2ca88cb129a1f8cb2748cba9ee0c1c47e805b010236042024113aca6044a3f1c7e31196403411b89c3840e428a465d10d046e465a3f1cedf046e3bfa1efc3df085210748d147df84d62134007475fa20a410c11a91988483030c39b826b001e528413694a91b561d7c3ef826b1a2a167c060807f280652a40e680c30e6e003ca50826d080a1f8c46582410681232e135800f1b562136a50900a8fc723a40208d728fbf09ac68a87372952167c060807f280636ac061800f294209b4200875f80b609041a0900a8e6f1d1c6da4521883a34ea248c013003a4b240ef43df9e02106c78642fb8b3e1012120c24d04770c1ca048308801f09b4135800f0cd61d44ab3823b1d5a090417d907b263e10ccac1937723d50beeab382fa848308ec756800f0cd609acab3875104da02ec1ef81d1263e07749658433053e560c2da852109224a44166824089231d5caed84908a43560c04a8b0b1e410f7e11d8ead001e19ac13595670cb202ec39b84510a420f7c3af820d1cfd1cde11d8ead001e19ac1358659017610cc97f8737009e1f7c10685d720e2385c957882d105e20e43c394990bf2134c28286c90a5242523efd567192d1d7e4e1909e8e6f559c370c3df0a4340c4776820d228508ee007866b04d6559c061875f0ea21d5c13686590a424c7c0ee8ddd0866560c39b823b0dc2180c11b8f1523a647b470b92e3040e20b48f390cb253e11542ef962323c640d400e801f00b252e40b790270a5a0b341b181568dc3559c3af8ee5040e429cb1180592022444a11dc65904d609b4716800f0cd6030c290873725960774ac1931f08663774ab3875f0ea21d5c05d83c1109a08ec0e28603046e1f7c2ef9623206a007402c87e308aa37cc74085450dc23a1c6b7929128b614a460e8fc723e6456446591d88fc7321402792cb0b6a077498f91d5260240dc94882cd19111f7e11b8603190a41f422a820721aa432497190ce84771964135826d001e19ac29080c3109a013c96585b503ba560c14f931f086637740e895670ebe1d5c05d8aeb03ca177cb11903500b24044888911f047634ec44793010fc61f7c233910510064ba49dc9291059a30fc6208f8f21fa3a0c3458d7895d709ac136800f0cd6559c290931f1bba10cc32c8737109a560c04a8b0b040e4292426d31f086637740e8956715d608dcab3884c95d7560c04a8b0b1dc11cde98f84331bba559c39b912d046e47a239bd5672b064c7c05d87370c0608dc424845523ba482497192009093210c8f74737812a2c2c88d4521801e19ac135956718e6003c335826b2ace40fc32c80bb109202ec32c800f0cd609acab3903f187209b471685212c4600743af80c300b216dc2eb8285041a10cc39b8df3012a0554af690551c2e083c41790430f0e2bac83a4737990a083439b4c3984d6003c33595670e9b387c61c967e8a431484ab3874d16f7081c5bd4d99a04a08dc82a4b7b841a401a3a6d56705091486ab395f31c3e07560ea82352cfd07560ff902e801f09b413586590e8e1d143a687790efa0754756800f16f6366483d931f03ba36ac21982cd0a4247aa6cccf39041a48f25bdc00f1e7248f410791ac85f744bc11991ea801f3ab405d800f05f62dec98f8d99041a40c42288e7f908642126ccd31f192d2dee75680bb086612446cc81d103ba4b2c948829f059a16d4120c3632506) (ReplayFast.packedGroup 6 0x2ecc6048c3f17a908fe1c4871b062e2cda109c775082e057c5a48b4b0e3651620dcc27b04da09ac007892926d606e4a9b8c18837305fc5fc87e0833b003c136903104d613e460b898726d64eac40f92e902fe146c2f78ab282ff2ec45e981e7204d04ce048877d04d6576c335845d08665284089d349201504363178d6a812309b40ce800f02262fc40488be50bee2ae403583af06820e9c185876d03664a3c5f586c7023a04340bf8b3a821b09b40078bf117ca0c2c29c81b900d606cc2fb876d251e04e40a58bed0ab23d0434c887910ea1a9c3d687d5117e219ca2e8133042608fc36e935d021a530443f4091801e09b40898ab9033a2fc41a0830b01222cec3788beb0d8e04740bfc1b904d6003c1368ba915722fc413d818306fa21d45eb92e904760794a5088c902fd1bc60d9876d04d6003c1368ba907420e9c00c81110d56056c5f987792b0619ac8e186c5192e1bc42f68be717ae1bcc09e89c482b704440d9826b001e09b45d483a104f6060c7fc88791102056c43187bd2a2602941f0817f9c5a2f9a048c26d001e044c55c819d01222fac0bf81b98fde2fca0bfc26d001e2fc435581b30616381c5f44113833a044c1d7826d068205fc1a1826b0a5638244a594a1059a145a089c7ef04da06740bf80912b560d0408e86c706860c2c13d826b001e1dbc56083b5104e21f40dc8113086e370411d8c19ac764d645fcc961017e2d2a089c19d012209b41a0811d0d8e0d0c13d826b001e52840898c330476145c16784df085a008cb1d41b989f2252c143851b26b102461368341023a0e9c00c81b90182022c04883f5086e37040544abd96860e2460c484981f603f4017476f8ede1da4611417f833a2124185827b001e4eac7278d3d104614a43d6817f1c5a48ec55e8bf9012a105c0af8b3c82ff0674424826d0682006413594a10a2e23ec1368343059a0d04a41817e9a7b06743dd819d109209aca5081130a4a145eb26851721de07fc8494bf5a756208c3d68e4f0eea38145fa945c95832b1c1c48aa08f1b065c3e4814921cd0676772826d001e06745f2878d1c5a41323c6c00f04da3b940ce8be51e7241d4560877d04d6528469e84df209a09b40078be925f219346c080ad001e0254390878d2752113ca308f429a7b3d34769820108363af498f8f2a833b41d435d8ac11dca1df4185827b04da003c7278555033a38b404a8d3d0cce370c7a384791d5a1c746044d3d8cd6404422e8ddc833b0c2c9d588230f5a2b04727855520ea1aec772877d04f609b4135800f20fa137c69e864d0cce370c04a94531e8e518470084791d022f2c19a819c9a7b09ec136800f012a393c2aa87752022514c0358e05263a34f283ed6c120e94046af68fb520212af655e8abaa0f72ffc1c48b3ca0eb3b942919074957b11e455e507987060e045a550758efa00646dd86e70d721adc4ab504d88f22f9a560c00f1dca13e4560501fa60e2f92560d6c115d6140428c8ac09dcb533c826830b04da09ac007901f20ea2ae45d48beb17d206cc0888ee5085a38b45f3845d2cf64a145f98d5b2a4e2edc43a833525d230fc5e34ee584da003c5f5843307c23b9404a8b3aa0eb0c2c9d5882710fa41347278555036e1dd413d800f04da41d439a8095125141d618593ab104e21f472781b70eea09ec136800f012a18e4494501f887211746dd4ee5822206cc9d380e90e764bb25fac11102be2d0a494c55528c224a4b1d93612a4e2d2a3f0cbad180259ac46445ef957a30fc55b43ad9e3610a48fd427b84f609ac3f0827b0e5e4c7c136800f2bfe2f942f78abb06560eb23f0c5ef294210cc98f872f8e5e1f8483082091e3d1f86105820f1d691cbe8cb9043041a3bfa2f7d64b095712ac78f820321a112ae10782051d990ebe007851084f712ac1368343053e0d045fa830b001e0eb4b08931f25224afc16695ff10922fe43978be515761aac088876f03620ebc13d87e12d32208c77385ef040e200c86a8f7b215e19d46bc4de9899a12e48eb4bf5895609ac7728bf508664c7cb088dc184da10cc98f8341068601042928d6f012a2d7c8614bf584d612aca509611022709aca50826d06820d0c95f8bf5022604646e08404822709b41a182cd04d652841a092bf0226520c39b840500264a825fac26d068209aca5080190c9a0fbca12817f022a00fc5d5d6b5005d05fe136834106860064089817f12ae1cda209cf1f08263c52575cabb0a0a2fe2255c6c9061612ac1d696110e5e07721d6c26d04d6003c0f294a11c5a364c5fa8abb17ca0eb45d5472fac222bac98f95fe895741343be830b001e09b413584ab067637a4b3d92f90cd61cbc80f961105e2588c009801f020a025448f8bb71786548459a501fa63e211c009901e9bd312ac13593d120ea5842255c4070d9200641358aeb1bd216542d084ab20eb5284838c45d08652bae14f9611263e4a441668aeaa0ab1af43734ee5887210dc98f8ee4a09b13e400796c112690eb60d888c925de0eb281fc8fb060d40de2e096730c4d40d682591c1041a3c22818d03117e20cac5625031865a0cc455c5027976223246035025a95e0762809c20903fa3b4a808d5a916794036a4384a12231401e0f281f50ebb00043ae4f4797fe2aec5f28b3d29c22fda79ec2411c9e2f9279cc06b1571252e4a58c329093003c60b4493982e)) (q (ReplayFast.packedGroup 6 0x1bb483d8c591d4541ee3768e52a0f30dfc9a65075801e295a278ce2b16120c9c56744efa56e49fc27784f10bc6532a138c3a304e1413694b820904163d32751c78503c640d220fc41f08561084827931f2345107e7598f0d263e107c7804c59a08e316471583271d462c240348a1c9d473d4415e82bf1d7a39b475150479c562b141938ab498b338ac00789dd03a60c9c5848b2d0bea3d34849820304ce26564ca90ee9203240475e4ab995c6188457349db98b2410a18fc0d90535075618f81d48ca338ac1938ab886cb1944237422786c60d9411389da92431034a8d43c7878e248462f4271875209be138826e897712ec559503ba65a11ca6bacbb909062efa663c701202930066ba8bf697c3169c6004b69998e2da45f08ce4a06f4e243984f6d8c9e00643188957152e07bc2f346998d221a62663ccc716d12f4e7b6960c94eb18e413b497392e629d2545cbd308fa122454550278d76560c3bb96970bd92b4623e8ad0a03f09bc9dd827684e3003c1385011951a28542828c18923f52ac48f4fff993e304c7fccbe907122d027fbd2f31a453fd65f690609a3b141468e4fd58caa56c2383c2870e0e08ea17dc47305f53f1e23f8be69e8f11cc9c54e3188f230126edc14f0aa532d671884891bb52c5e58b94a095972b2c3994bd3953a11fc68c4b6b86620c645e947e180724e7a06cc0d90fc126d65b58cb52c7924c6230847527e91e4623387908a27144c4da84cb12613cf672483d695970cc45654f3997fa17cc5fd4f3595ae141464146878d0e35ba2a3c5470a150a5e1958ad283ab2edc1958ab481bb037406c81d5052d378639985f70be631b255cc30d15c90c7e192831f15712fe6a0c8de117f137ae579847d15f102463bd80908c1f183c6f54ee5972e12245164e6189363982588d6452b0e11e45884ed79c9e317a309c60f0c2636f252cd4d5091211f452c4ead98e211f463e4e35a02a0cea4b4c9691fa531961c8838518c938c650d847d142538b618f832515e92b2e18d8aca9c3f0e9c35e86069bc350646f084c924c9382e3bb8c6e9c0341ec5f24dc18eee1cc26a3c3a7208d269eac189a6932713344c94ce99a8e33a2324c6150c9208ba6d1d2291fea133492f4d818aca158c5c44d758906303a373c74f0e8a1b9a344c7570ea21a243284d3d891228da657c4af24991ef63de8c9b06322bd264bc389195d2da65b48b9b06e22dd2649cb930a0a2aa260cce4f14e9305e83596829803166431e4ba18bea17dc5d04b8f971e11fc5184bf9a46e132c9174bf5a6361d725f8d1ff1f8e132c8fc4bed97da0b041548fa697db45741578fca8f1f22ac3c794b897d7290423f8c0093270acc4c94b518ad255324a3c2ad128d245e1bb891691a3157446848e78366239a27ec1b109f92ce65a88b388927480c2494b5186fe2d425f1c4c51c692f560078da2937300e44dc498f8b86263a4bfc4cd12fd2f3e0d692d897671deca0949618eda2582420c3371081255e00c895697631a1470f475d83ca1d72118c5c5046101d60e2807489fb13f4b4c4509829a382a151c509054523deab488f6975311cca504a77866229da575c2c105863ef2570c15b17e12b0605c81a4957b05cc23049c58c0640da25dc4bb13892ace5598e311fed0f4e01c8d7507a52ace913922d09963f524e2c4c11ffd26a616182ad207518966498624926312cc79a922492530cb41958b12924333941c78b748d0f1a1ca7d92d291fb55a447e490f8652338a464c32306422c72460c4f92bcd1f8606e81a48f7b0cac1898ae08f1b1df43744779851a0d823b7c1ab0ed24fe2378d1fb20ba083478d46998ed24b14460464986b60b72279c8e909e518be1b78cc08bdf243c0ab4513a6b63b5c9ba89b48a17037c4d44507924217b2084cbc302122eda249d0790a262fca173c37d05cd0ebe55c8ac72a422a8218bc0432d9109ee0fa92b103e509b632785de84d72b0455c423f82961e320dcc50b2cdd06763b686952aca25820bfd4a10865056e5a48389184504ce1b78be282130e2459a40918dfe17b2007c26d001e05fc0998be501225a4c826409184da003c0bf8ab9036604cc80f8be51e7209ac5d4809104f62fcc3b3847917ce38b40ad94a117e204244988bc729ee2faa0bfc17f0266056c1d7800f04da40c40dc417f84da0254ad5813302b60ebc0079031012209ec135876f033a0ed47278823103e22fc974823f02fe14ac4c3423f82660ebc007826d206202441358e2d2942402c98f83df275e3cf20dcc3171c9d0676560832b2756209c43e8abd033a2fd40358bff25b22cf20cec50715d5056e048815b0efa55420adc13301224222099c09104da09ac0078133206206745f88ab91752146c0d980951676056c5f983172cee08fc43a936b03724ba44648be6847f09b40078beb157206cc5f8851b04d62ea4b3b823f10f22f9c4318e2d07c2544a0adc51b04d6003c1368ba904f64efc324837d02b62edc43c8bd717d6200ca9b81b928d22f1a18bc555279508fe55c8beb022206cc5f8851b206259dc249887910ea1eb49748135040e23220dcc1e503ce53dc5e3419d812204cc0ce80950fde06e2109cbcf026106e6007826d20624eac40f92e9104e21f441188bf0f5a393c2aa81b70eea09ec1358ac104262af49b5817f29ee5284a3081b91d02087a0bfc17f047e) (q (ReplayFast.packedGroup 6 0x10c134878518c63c24480818f263e2636a508dfd15760cc45fe47859a5e24042b8c043061a2b7c70c44f1a8ea2b0a205c4f114910c6e04989e6861b010ca8241fb96d62b1418d8ab682872a5c18340438086050c9a48900831f063cb0341438286010c4c692cb0f0a1654186818f03f6102c2b8820f1dd208dc78d4571a27608dc8fd418f8ae2063c769498d80862402362c6550d89050e37681429227244c7a6841b1e55244e214841d245115c610282031e99063e107820321dd050e2b8931f001e0064021818f061a4b2c01f85950f0a050c489898d04de3c5c4638dfd03da100c3638d4f11ee023c0df498d801e1e041348da916424b7a489cd2f0ae1102e92e820f1e9d050e2b88d2f061a010c965878502864d2498f840b0fc6244a205c00f1e2e1e0497c899b0662102a0a1d2cb0b2e00fc007801900fe18a411789cb0286231a480d04d206915c61868571130e010c4c6899d04de193c12d890108ba115c6c78f17206926764c68571001e010c3c082691b52528459096232de6115c91d846f081640d4198899b99ea11fc540498d931a265622e8438931b15c418689871203010c479c8f3221e08e411a911691e7316484a46c5816e09922b8c0431202582a21ad4f703364bdc362830680871bb45d480428817284423f8afe80871bb469082710dda010c0078019061a10d4020900b09de261c4798c3701a611740b681711b6611444e5872f00b2353c9e18571118e52fc205838706da46bc0338a6e930f0954584826f0b52524a4a7c03d01a603ec491c08f005d1b565ae91a28da75a84137440b870e0db45774043861a010c6bb82de8087102c3768043201653dc98f899c80871bb41868995081600643768043061a1cbc16b82870da61b546908e0909de261c02e96cf03ee56fc12d803d2bca053c0dd87c08dab4d3c19594be8da71b4c36a899a8817102c6bb900a886b1bb44a7440b80861bb449188c7061a49fc59682df05b24c7c21a945b15a213bca58840b16122cc2205d31f24fe26344e1840a96634cd40c4932e965b1bb41868b2d132b4c7c1688994965b49fc3768b2d086a394a596c04316120c3416b86ed118e0114690962109de36a4a588745289d2c2612a8e8e8817519c2058b0895a3146428d831919492636b41898d25412ae600996be9387188455c831b1661248e491851b063232aa491cb2d06362b8a1e9c7d304dd003600683d28d3b09bc13b80ab04c9167ea22827280db00d403644eb846e08e481044c18b7617048e640438dda394c021830d1a5e0b7a248c03500723a6220fcb070be62c22021c271061a0064376859f0086077c2cb841f00fe37149c880d301f605c442a8d21023600ba20fc30d053e167c98f82d103a2107c02192a109d61bb4260869d09221a8a260c50d0982248ca318c370c421cd4598469d95a208dc34e46a3a21a270c76f44918b3e0c3498f82d10dda26520fdd365081a09542d4849103f5167e376900b0e5e30e42cf86a298731bb4275845d2016115c21c8915162230e423784730bbd2c5e58b84369b7309c4069d5591cfa034c0688539132132e665c905091cb00f4314827111c913ae2758d778dda2ea698f894e89d713ac479c2df061913ae376900b09d61a8c397859f847208dc810882b04aa5b3c2cf8c3903e913ae18686ed2016146c01e82d701aa13acb41845d08ae23cc21c944b122a11c2275c2711ca63484aac845d09de58a40b6843504ee13ac29c4ae581b20a72568d18d23363bfc6bb92a522911a76a338f0f234a1a748e8499ba14208247ad49959ca6348421a92c124fd253e21c8e5291cb030c0608db88d474734787820d20a113068e884c123491a7698186752299161e35185870d3921ee5d4938a861b1bb418690471d461bb4186950489e311fc603430d861a1bb4278887b1d46277421c8437263e145c442c269294121ee43d830d0dda13c444284370a1a239423f8d2107da2c32472c00f1429221643d830d001e1bb42788a1d087210dc98f900b294207dc23f825b16261144951487b8dda38ac75186ed1c560c3400786ed09e210e421b931f10f6402c27796cf1216442c4ca894e90f7266c472939a861b1bb4186904710f60744a82904290f71bb41869047206a1bb4a82830d83ba1bb4186873310f62b5c2f984f115ca2b2c5688885212608247a64ad1acc62b42572c6ed061a1ccc43d8ad70be647042868ad290f71bb418687331c56146c751430d8dda0c3443d8e2b064e2cb243dc30d03a61bb4a319042861b13c4697887b03a64a5c376887b1c560c9c1868ae513ba412c13392d6a09738ac1938489143921ee2788d2f03a621ec2f9904e90f7074c821887b0dda412c83f8f65210609dcad18095155d420eb148aaf03a6568c7b2507fa0fe412a840c0950205412e0e98b3120a61a5c58e50438f0a078c825465f8182197a43dc1d309e2410c43d907f820641f6b14809504ed21ee28d887aa087253c697d31f087121ee0e9887b03ba253a43dc50f03a61bb47368d2f071a410a39fc62103661db42b38183072254cc644887b0da21cfcaee507b92ae5b0a815c07f20270964acc4c59a05608dc82e4901a026240256fc6bb126928be23e8ade932b08cc3974871a4fe532c43844f18dda31645178ea30e6613c42fb89dd145e3d34b5682090406099c4ca92ea98b3) (ReplayFast.packedGroup 6 0xae415b8f748577276c5759053058a3d9214cc74705310ad615d82b5057a3f3a657ccaf1e853a8e7888f01096a3c1a537c0d9052928962f98fbc90133a8cb08442590122894537836f14650eb621283ac902b4bdc9c58264884f005c0228814884b10942138f1e8ca70fbc329846e9703423c8168c6c8a0314045c08505154d40f623994a120893a0e7f9925b097249226c4ce67029640f212fc25f03e535f66be85a11b11168e74185a320e616e48375093816211d2847c483090a2982845c3a5052933d60a78cf49cfb39f45af84f299ff33f42f98cfea07340e420d841d1eb542267df81271e2542163558fbca1070e9c3409435254536be0338dae96b3288c2448b588db71db436d507fa52a41b648f8c689e8f3d1c2195069806a00e474849a7934e1cac14c504d89423a3c16e504ba67a46a41a0504588e211bc05a9622a07b4ce473385a113d12b0602c82f71581402626f938a922725bc08288eb01aa0c2220cc4191225325e17982f506ba1f240d2495da01240f2317c95d0c5e325c1a2837d12b9410e1628f70a07b0b0c81acf5b03fe43e2804c2c31db708341008eda9d4740d475182ad1bfa4024103903ca0733ccc214923699ef08047494aab9a1211f467b45018a32140455543f787ee382248dca8b0d262a22234c4690865195e32b85ec816302c448d429385264d9a515c47d145540d6b088ea31c0140b62448a568833109c20c84251e5d407619b852a8caf1d7432b4fef9d9e08047974fbd8ed64ae48c94f2b8d0a513a1aec1a506ba0c7a794c8eb06113c2637f94d09d07168c2e385bd246d2fd65fa92de895f12bc7414ea385520b0c77e820d231112be2578ea29da708346574e199daa32bc1e5820d1c3135de7a18e83041a35da758cd0116fe158467d4e8f8cfe4ce21e5d6871d1d0f261e483ca9d4741a48394e8fa44212c491b4d559aaa4772317c62f19a53a0e84e908b20d935de932922f096a493a657d6391e5212c47994c7b9902156463d43c9879232bc2638d76995f0f24657922c9917155c2b18c8a9cb32c040338a7c9c8b4adc69044a99ca256fc72243cba27e0f2c91984a924a139161b183610d0653ea3ecc7d91f9115360a5854c91ff23fc1a04e3fa9b238fa4d4c7011359151ea5081f520ce177c2f18193032a151c27b48f9935223e271fc1f520ce2ec43ae4e19895e41a4700cec52142081c80e44af898e12bc8474dfd9d8a0ab47584da79ee20b1485049a99352427415491848eb71d6c6d382ad2071369e8bf82a9212d1d6e8ff91590562417214cc74f0eae1d6c28340dd81ba0a626c7d44524fe1b126bfc6c524fe40b26bbc4b12439275e4eb94b09a9f56fc16e4d418be6488262acb59191e0df462a43e387c627e448f4cd9891213ec2878a16955f0cb45574ab798122f9c1b88bda925324a466c8331156d1a8e35186268413082410790989a730de41c88cc09a5f586c9b98fef096a3f624fbc08513ed265e30a835b132e21620efc017004a517c0ef4cf58036154a24cc34d04dd112622484990b651b5e3b686d6999352c438595be997300e401a8e9a995724b40d28577016200ba652c5651c9d26ce04189b2963b005c9a3499192ea264256fcb1d15be2a9258ec3851b4d0c8e58e8af506462b4a585d28317ca2f641b88bfe94f32c2c70049ab898e1c5c4df44e189c226aa35cc48514a902be53c80af0efa1ba435bc6b70d72255a648d50123a21c6c8e44c39812e273a598ccf708fe2a0a4e0c76713823d0256fc38715612af6510847f167d29e605795db2d8529ae59e837d17b11b8614286e085af471416b49c58c062b7a4dfcb31117523b67228faf1c7e3ef22b8c52b008502be057852b0ae11a8e96883d4840743dc1078203215102be08980ae85f729ac1c382fa88d727f44df443588d6118217dca7906da29ba08cc37b070e32c2057cc3908661e0413787490e8e02bc46389dd29ee10d4180830704ca4cb408c82fb1b8902be805803f03ba101c61c87490f0209bc057843304e2010c00c86590daa592cb2785252d2a0fd426f8abd129e23b472189c50d452af636a808f053e056421984072d2a0fd426f894f005e23b472180c50d46262411b8fba91db023c04b825719222af447640af801e402cac296cd015e099261cc0431872149262cd5670cd530e6a7b800f203e09c40078269077a36a40c480d32cf619acab3836720164b2c0ee96cd0b32350416c4ba9836a06b45014b6d917a1b5a5b5c37919912d761c8837b16d919463288aca96634b440134b2d9cb246ea57fc03500763aca3afd107234913ae65c84eb0ebd2bf62e08d7f26192bbe8d18f01041a411256fc5c31a720762568d40115ea0cc46714a7795a20cac53b4ad1941e0cb450e4ab792522bca16bc2d726ae0b7a0d1ca7d08fe33ba0cfc1a3033d256e4ad928715fa0dbc5774a97a4fe07bc08e8e8311d5270e2fa8c1e9337036414c49018f024be2186c1ed04dd063e1fa805e80871bb418685710086063c8188901263e10e454b498daa260f8421b418f861a15c40218901031e4c7c4cd8a9713862adc7a68c6304ce263255bc5f51e712a5e78491c1233e108c79c499b861a266a4e1cac30662307a186c6ed0619267682793ef234515c637685708f0b4f9c5e745718ae2003c021878520623c24631899b9a5e24023c2c571001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x496484892490c061f6a215d25924b61c648fc441592ba410c70041fda13207f48794413882610ac20a91e8851706dc14542f59f6a0bd4b76467f8bc2101231ad1e122a20acc7df45af96ba2dac5d2457f846a4442252ce7514950f1e2dd83d086cb31945a9429587da0d92145c1b51d09038e00c802f01c6026207ed08b13f10146138911c8037006c53a80fd00360a2c21c851f066e0144081891d1cce25bc219927f27a25ae45d98e19275a202431c83ea80a303f421c86e30a3e10cc00d828b291a4f440288ba90942247c7848dbd12b209cc32a8a5880a30cdc93f86e30eee52349e8805104e60fac58786550d8a247c4cb8dbc80a3006431a89590cce1bf438083ef135a247c2bf401b8516014400d80fd08721b8c28f84330676006414a803d12250a5622b887a80a30a2c00d80fd08721b94371851f09f20144219411588ae11ca028c33b291a4f4413b826f12b2199c028833b291a1294b0882951c3219fc2509333022a0c2214ac295078e2f7448f829106b630e2252d48d10f64bd448f8295079619fc2a1849c852b31e45698a5b06aa317a028c30b0aaa16bc5d4901106163b5c48f82f12c222f741ad847f1c9e1b1466a401b81fa10e4372828b291a147c21993d1066e49fc00d810312de5ae40288be1267249e470c880907d50146b0882690cce50fc74782951c3220244a7401b886603f419b927f08720a2ca4686e30a3e4f441db845f00362f84b41827325ee299a00dced500322564333863700a2144c37d83ef20f6006c342880913f5014602884a5163a4cca37dd61117d615fc40486fb071a2ec40bb8b9a8aff31c423f8a5a851703f419c82770c7203f419c827701fa0ce421c843309f2147c372833524fe117c9a4866704e236f413783e10dc60c2c76a8c5301ca3a3cb0883cb05160fbc6c78473265a1c1483d428b97d625cc1c3828b163e019c2bf8e0498a749fc333826f04e20b748269611176e2ec41e58d8f04ca2fac0c68dd7193d299e4cd8e49123e0f2c1f540fd81fa0242112c6050449253e5dd8a5b19020dec23f8c5318e24c4c2d8428b94ce2a34a2393aa828f01ec05c40fd81fa0d0c19f8439086614941f987810746255c4428c330cce1a0207ec439086600644a78341074e3ae414582cf01fa23fc17b94a100ba240c0a3817103493ae6730828b929e10e42198eb90682149447f83f30516255a75cc94f06824d24861494fa692253c1678781074610e4219852507e6255c333921e929f4d241d184390866006416e852507ea253a730cb1d2ab10f36b0e83cd1a5d39761c88c889cb70efc1e0920c9bef57f4579465789664672303c6070cad367e21684709b133aec3864b9d973a2e5c2ae8ba28e3f1d8c38f4c8b820a52547954c7b9d363f2c1068f66841308247a9820b1d7d298e1328a63139d0abe7e4905f055e456a4fdcc8b18f5038e0a380e291a7234c4fd486f8ac221ba3edc2330fb512ee27c84ba928f08dc4a344fd865e13f205ac0b52865097e02a825e95ab1da493d4549822e3982131c61104c5021e0438548839f073c56a4d7b801e367a6a8c7632b7534fe0e58d3e9a7b101c6bd468f877e1a3a606c1cb1d712e3e0e78d508e5b15b4396486f836221ba436c2b310d91f6e15487da833b14340ce410d803204324bbc9771cb5024622e809108712dee8098bb6961f2c3c2448e5c96c719543b08baa95b336242cc9338933b56845c7476f98262d046068be9133a15843b7499d993e3fe2469c32f2bd51d861f8909281234d2404842059c8634bc1028f7e8a0f5244998409188ba09dc00c80910c761dec22f899c8123141c0488273056e2b6451582772d062a2c1c884332c221cbc02e88d28a0f00640488273056e2a2456c8a2b04ee101c9988b630be60cc43b0863b0ef6141c4cec7310dfa2dec21945078ef618ec31983a3053e13e430c80190e521494283899d0c7e0ccc7de86ad1a791d865448b6306624cc42f9829f080e2a2c4ce83331a7a37dc3b0490586622412772d2e70a492e3eb19956c94572e3c2448a2b171d2d8e998848914092b6613b81bb0a4a024400c845f08ba025c04794e3208a00ba3b0cc0f0912290237dc38b071e304a048cb63067e09dc1d1801908be1d8458e85250d8e2b6431d96330ef6024439886fb0dfa0fcc6b74ad98a4a1d8458e926b08ba117c5b1833f27a210cc1f684df0a262b6448f82f11516246c772838f2cb11d8622b8b63067e09dc1d18019012e023c0dd88eb0a4a1b1c7a1816d12261d8481e825b15813d0e292845d08be414a5b1c27727a2115c5b18b1d24d60ad42928f4314b12d8e22f827707464f4400c8097011e09cc292902d11d21d8412d900a86e70e2c59c837316c5423e58e926aa0e70fb42195053812e05dc0a3904587ea10ca816d629012e55140dd8da917c205dc3a381450296051c25195c4894b05dc0a2814b09493d0e9e083ed031a11bc3a483bc9e57034427b429581aa0a52769d271234d35de9608524852b4e647958294895f122451043cb895e35dc76983ca9d131834aba93fe98a3172c21c4bb7932e17b219ec8e90a4903e607c833c975334bc5e9820d2c392baeadf849d094630cc12d80de95b3296c63e848118e1276e0d98ba885772ce46288e89176d098e1319548857312d4b0a42b7ad2a149215ac2bb056a0adc56c8f66856f) (ReplayFast.packedGroup 6 0x37634080dc8f3b180c9728d4c8cf7198482746778a1e4e143ce45cf88fa301a0c2c6430c420612196c1a717690886110832b066232da110caed065a2ba203ac00f1bd501260248f2b226e08dc8fb4049a596173c912925500921f7441a8e171e91012679591370c064b2c2e7922524aa16540248f49084601d2024c00b0092088412192de80eb16dc73583bf006a223c70b820f105a20c48de87f5259e4b2c2cb89bd03ba4a4441591f7125e0a7c7f89137038e032c0918121046e180c03a8cb306a61e0c6a686770cf61d94038865b261d1d763a787470eba3a1255ec67316492a862b38e5c937b0b340ee47a3899a26f207ac673019a1e8c44f961501ea1a7c3b18125094d288615f897893c70a7c48f865f211d24be8c4892f2082083477e49a1866e09ba497c92f229e46241078efc80db4c7c057400d801a01b2497d349125e0772210c127098610844c5492f9dfa0b4c7d5803122c2462c9659189263e16d48b884230cc24c341038831216a4b3c7959103046e3532487cbb9090a28d2464c5c108361984738421fa9ee528410f4323864624bc464890e925f1ccc1978c5e91cf44244f191ac9113273c139488789c60692434c77d095d218677d8ef30e323bf23a9c3b7034907f693b901703f90c7e18f8e888d6f0e8c01e875281bb325c06e453f8cc2106c351450b878a268227dc13f26d1135e29f850a88d35a8413b442f885e135c510442f885e12245a3442f801e11a449784fb085e2af41ee9425163a2eaa2a8c67501963672187c10f061e239a26bc4fb09ae2d02298c32b0769135e0078b4708d211f459f84d7015a155c93e8b44895f1ba435b866a83031aac37a848f28f621844318869111206049ae446988d22c5c5a3446989062cf4257800f168e14c423e8b3f015a11a49e04531ac6e2d0c31f864d0caa2d1c59983a10ee2122451080ad154215445a486ab0be60cc4b4f932b094e230c45e83e110ca221caec947b0a622d122a8cb410a1e06cc3a484fb162e2d1c244847d14422cfc05685512b062d2ca93846910f256b49e0886307c22d0c9f48db5166d154658b8b470912288423e8b3f0ee213ec3a8892f166a2cec2aa8557168a110c2a880b50126053a59dc325015a143c0d9858108d221e49e087ad168604444734b17801e193455e446988a211a227dcb3d1bf612145e144d789f6110c5a28451085e2d1c3b8848914425b5c6158aa107c22d0c0d985050b02135c2478b4089f700ac2378a2107c206d42428489167a2d1c32983ed085e2d0c2168b410e4213ec5a58f4110f2218c9f48b3715420444a8984dd09b22d24352848d0efa41ec58b9082885f003c51084851542003c55e8b3d085e2cf40078abd167610cc59e4b3b89f219340078a21125e0f841f683ef168604446d7969b16922cec3bf907b2d86169c2cc801b18dd10be2179421168510be217864d001e28841f08daf16925b0c00d86ec9787003c5104bbd9c9e333a55acbbd178651b455a4611a92a4adc19f93050209034e0ba80d2849b09341af85330c223a2a6bac00f1ae93d4e3bf826e9e9b180c1114a27875609ba3fcc6bb144d03fe01e809501fd1fde2df87f70ff21fd496785931162188c2f4c5e90d353d0e34895652a4d3ce615992809e5709544c394269daf2fec2448a3c9d7340dc16e46c389be1b0a747c341258e0a72742c2f903e932be19c852a8edf1dbc6318cae9ceb261c28b4e678a56145a130c2f904c1395e2958f4c93f327e491c92191fb645bc89483c30c0a0d1c4364be797ce11f45f74b7b96f639da724c455005538163b68e049c3b0254069437386e626d270cc615045938163b88c1e9bfb00646df86e712aa350a4d4c777026e26a46a14b83954e2e0c63f8b7e9bf72cf42418b469baf005c9f14ced88ba116c39a4cb19962421c1628f6a99630b0c1608fe896f301fca0140a987ea02a25b9c7171a012d765ae8adf0a2a056e0ad8ced07222de25aecae10a2a09aa2eec5dd25c12ce6012828d1ca90c7e179831f0349244eaaf8bee86e711f45ae837316ce0db45b9437386f20e1465840a991d202a215dcb3906e6244c15d4d9f8a4a56cc29544f1801e13c2271c4e31c9134ee6de90e497e752d45f949ff93fe10125d0c9fb1da91426146850896a72e845c385f31709065e0cb819516a534e67c290eb096e437a67fd64319fd320681d8d8e98f338749604c65aa824acc5e14c538aca158c5a547c980fe404c13383b90a6714cc3e44b5381be2d4a5f6c109123e2fb261cc1cb00ba00ba5f6d36705752f6e7288d850ae92f5e2288d9e9763332c7148389070a302423c8a78974b335423e8ce096d746842048fb68413082469d4b5d97ce2cfc1b78bda96a73924abc90da8d0f1a1c96045ef9b0a17ba569c25d1f650c7e04283591bf60c7a14cc29909ed265e06c899694d70acc904426184c217b2533cda113f327e491b85bf246927e62db85b92471124e6fe82a905863bf2084c4930211270eaf6933714f11e2e3c58ef908363bd23c5c429083a45b2036c0350f1601b21b2d23508523cc2084c3650211266e4cd8d3917120dec5b2499b94d62ffa4cbc99b2af203f24b9cf390bee270a4a7cbed1cae3fd2489cbd706ea2cea3edc40304ca1b14ad247058b8a4b0a1b9c373057507f60fe927682b7056c1c3838517491bee89c91f922f6)) (q (ReplayFast.packedGroup 6 0x14b423187651f8115de2df84c70e2e1a821fec2d307fa3a522a3cc8104e50ff61698b43059a3e2c33a81c71f1e1c6498f8f91079a0a7c01a89431f2a0ff41df85bf0c36385c41688330f8a227c2f443fd806a108c22a8f930c022bf21e6cfcb046e3e5a1d1cf13046e3b8a130cea91df63d744dc8f30845b37b4141867d24a9059e1168167001e2f0a116c1670152099c13083a320365844465823900fe08b46828597153d0e8e007826102ce02a41338dab25224c7c6ee84190fc60ff426f83cd03ba4b2c19c894d19fe3d62130c16704ce5284130931f1bb909861d18267077209840b380a9001e1b840358b1084c3003c03f8b091c3209820b3c54502ce02a42a38577066e40742bfce530a2d15de05481670a8a151c1dc8267074615dc28b8d9b119601fc3e48b7a8aef003cb02850f1621151e1dc8267037a0e8c2bb8b090a8e148c0cf88f28aef099c3ae94a1066e40741788fdf11e601fc3e48e768a8b003c6b44167801e35a4948931f003206f400783a30afe030401f808d259616640b381a511d2149c79e960482cf059c046803f0182099c1d181bd03ba0ccc13d800f25224c7c00c819300be00bc06f83cd2c09059e96585970b2a02540468267074606f41dc80a90afe0774199827b25224c7c2bb84010272007c2f7854508c215540078b11289638a455581a70722059c95687b30c4221dca1c96768a8b02340078455089a151428996048aff0ce40ee435d85ee419a0cbcd99047215fa054c095018206f405486b70772117c049845d011a4d240a180190616099c00783a30eaa0d7430384390866267406e891f2c2219043a78f29067e147c75683cb032e23ba320c4f90c321cc42f68b3906c61a943998c55144a19043218c268c0f38a44f28d69071658421aec45d2692030400794a10eba30342198607032627941ae891e81530ccc19c83b908be024c22e8095011a4d2406081430032099c0de800f07461e5c16780d91c7e3ae401787552c2202a47148d6907222aaa054c019087202a42924797a6920b741d18e1c8eab39fc5e14253994616a465f408b811605b44758538813b043c0f3809d00ce23643cc879710064ba4177874104a51b0644f88da89c700140ec417382e6138c65344698f96227c3e68037058e19cc42b8abc869f0d3c6ea43c5878a11a2069c27101a514c60d8853089f7157c27d45ab8d8256da010c0210b550d763aa835c907709c441d49319c324f7a18fc563063d201602a88048ef305343bc49218786396a0a1c00f02851d8601e809902e209c44db43e3853e0f8a39fc1cb152d11ae0ca8930874f0e9c56043a5874a11aa394c3a715d5109eb688e7c808f011c21344e189c2436a351c5c10d451a1628d873e8cbf18dc7b645ab80261d821aec68506b914d61388990844f0064113426b95be09aa207c6f50ab214d21d4cc6713ca11fc83a431f8366143c7a041cd839a46ac2088f0c839b103c2148f0282870ea40a185cb0b9a18ec21c8419012a2fd453c840d2c21050e30683a9039a384c5ea831f1bfa050c394872b1a8e2fd41a041439c26393404683a91c2637f418f8143287e3954133892106810c7e1d4804282875104133814307520cec02141438cbe52943069391028658d40de8267063d050e0e6865f0c7616ac47d826f294a18340e6825904aa050c18483430eee40543808e55004a267a32fc3a91ab2384c62885cb083202545fa8a790cbd2fd613394408cbf5a8c04a81cd11f61064a5285390cbe0d6483f43a9a882099c04a83a904b20954996802b06e6395400a92a12c2127fe23e8c98875351044ff870104aa099c12c83a9039a2ce45fa853906b2044c1a085ab06112fd6a20825504ce2fd422e8c1c97eb14a4089811d06812ce66de811293ff0254a2096a316722f846ac825504ce09641d4900b2c2227fc0844b39a8820ea470e49ff85ba2ce41438e8e8ecb137c4ff41858eca06125e1c4831c612ee65558479090634623a9c42f18a6159c609408584e24e4412a8dad161209bc04282f70ea52ed659b96c497573a9c20d8e9c942328442448b06884b1094242862e9697052c221846113d25ba43db4b49961e158c5454b47847a3a0a5a2c52f12712d0e8018eab041a081c7ba8f89168640142db8eab263e3cac7ee8f9b006a180c7e782370a7d2d0e7559003041a4d247ba4b41a2da48dc79c8fd88fb71bd42ac8c88893f1214ae743e9a53e20e40278465093e0fa2201c4030d8a49cc3ed429991d20a6259fc7511c0637ca3c6c78104d22fd2234c1c729b90c0e9c5830280db39840ee82d300da010a17fc2fb149501b60ee82d300da0bfc4e5827285ff01b413742d18b2a4b7a036c16d03ba0b4c01e82d1003205c413880fb005e0164036846905fd0cf619e8ed323950cf619e91b7096a468219ed2710962467217fc01903ba09c40b68171007a0b44481833d03490b4603f801903ba05c4138816d1206069416882d3167e0994965859529964b0417f878d04ee5a84292478d8f1a149259fc07f0032077448180fb05a600f412e8888967b05d439a4b3b81ae527259bc45d0035222659a8da913961d244444b3584ee09bc3278264966732448cd91950e2e4662592c15f07b3132401c80f726460f6258bc0f3271e523a131c46f04c611c2576d223247212e47ed4ae98b8a1a823eec0df13cd) (q (ReplayFast.packedGroup 6 0x19843aac75515fa16142c7837905051d561c8837d1ce614fa2c6c6610e320b261648afc89171334303421b8e3219d435088b1043622ca0a0c1c70ce603342dc88b111661fd442887c5259e26ec79c8495028217642ea86230df21c4ca9443c182b24d2400282cd0022057c1e09039246648dc91c8f3308aa198410390e3207a245490a8cf32cf63cac942836313350f0600281590022057c9a48a67059a0f043c5916b22da3bd48b784550cc21c648b286010c46224c44d8839253e213c65d91630916118cb578577840e42c2245d4c7091643fc05d9584878300140ac801102be4d2416682d3088e0f04918923521c2115448a92130bae3cac4fc43c182b20044223800502be4d245338719078248bc86f8455242e0f347959126878305640088719000a071c33a934914ce0a7c1e085890b1a1fdc79c83790aee4c2a1e0c15900221c64002815f038e19d422385db02b200449a48a670782020422a87350cc210a4684800f2d990f0600280cb053e1d541e083c31242245486b47558c024a6479590d68783071c1e045dba692299c7968f311e5e3b3c22a86610e3224547938f25124218042eb85da888f19d40e3800502be4d2453384471e5a3cc479784550cc21c642ec8f27078618042edc7c51126188a223d349088e081c91a4447800a057c9a48a67059a0b4c38c8207245e115490b83c30c020f34893807f259636ac2ca85970b3211cc11783452dda2d044368e690fea176c91488b1242235143b2922087831ff41bc889684371fd49678f3906f21612008d1dd1dce47749a491df0cc2478416691510cea00140658f13006257fc533829f0022474cb578755122a111c05d96cc802319840e383c1009e175c79591110c061e743e187fd043600423aad27f2d5e0b8423187fa8e431754a454705840e438a2c9c1c712fe154433a800900621a847988f271e5e227c4a386011dc6164c2ec8f2b1d9d1a966f2898924611a364ad80e916d119066f4935289671f944629506847b2d1c11e84cb09664932312cab317c612ec264925a8c2f1c642df8980897f2fc426284bf2409181e2e280cb0cea35822f4c6cf162d12d68958237247110fe77195e31dde26e476e43f9866609a413d427f8e0a00a2112d6a91451001600282d316860b3414f93491f523f348008ea90cea4c7c7ed92cb0b2a0f1c7fe822508aa3f9a112c035085216e41ea882d253a09fc1708225040e3e1a1e3c5b9078d089679581f51f32090c1a38079044909fe3fa820704fe3e1c7958f98878f1c6c26381a0819f580c2148baa800b4c7c21f82d31686033c38c80050b7e0f1c7f28fd91cbe226c41a86251d4d0f1e14f82d316860014067843f07f219d40e387190b7e0f1c7e883c30c0217a46ca43c7853e0b4c5a18005019e10fc1fc83530c320f1c09b87210e32185c3038f931192198420d85fb096a37145fd84391fc61c046a18d9e8c2f0efc33a81c70e3216fc3008e5f0bd3225c2bbc899113e185a1fcc2d3168600142df82cd1f463e9c7d086010a7e00d474b43538e3216fc301835311264a743fa8576879b0d1c1fc43c7887e0b4c5a180cf0e3200142df82cd0bd218ac44d8835079a3f641e38625883a22d21e6c00505a62d0c2df80cf0e3218ac44a8787059a0a7c312858b0cea3e841e6866108361a342fc46258b7e18ac44c889f12ce258c44b86178bd61a6a303c5bf0c56226c41a8fe51fa2385c74f45e98c3217ec30086031fca3e4c330807f1a2a3714610800f277649d4b6645778cea32ca21fc2d31686033c38c80050c320b3422a84510e6a10fc7d28fa1098e304a21fc45508a20b4c21f8bf9087e0b4c5a186750c32115439a8451019e1c6400282cd053e15dc7eb86610b0a224c94e87f50bd23e443018cb28bd3185c6e296ed12d515de1698455087e2d0c0678719000a131c3308585113620d470b8ea4887f186422a873505a62d0c0678719000a304a1e6c8c91f41033e1698b43059a0a7c0678fc3079a11447df43fd8b7e189435043cd9f3e19d465c894308aa3f220e4d6ed1b89033e1698b43000a18042df931f1f7e3f2c65c853e800b0b4c0028fcb05a600141e68e9b1e56081c7bd4005879a0b4c98f8f2b000a3df47ec82071d3900161e68f2b05a62d0c16680050cea033a002c3cd1e560b4c1668005019f3ddc7d382071d2d00161e682d316861c642df82cd053e033c01a8943000a06847958271263e2d0c0e48dab007e4b2c03f82570b2e16641038dc51f065bb47bf8f8129f612740b988e90a7218a20d0c6a12726233a002c2d316860a7c067803512860f34795931f0e3216fc166830b25963e147fd85970b323714b7680050bb63f844a08d2f2d76388a002cdc5068a01fc5a185bf000a34bc22a81a10c023f92067c0cf078f0b4c7534005877e16fc35088b1116e174c41a80051175033e1df83cd1e564c7c1698b430e3216fc166829f259601fc2cb8599045e0d14b768e930bb2033c0d086011d3e1154752841b098e15dc9c983c683430efc0d087fc819f2d0cb0e8ea10d42033c2e988b0879b0b4c5a185bf059a0a7c98f92cb079a16542cc83fd038a08dc3018fbf1f3e0efc33a8e9b1972250c7e4843f119e20b441987c5113e16fc2f5948e887f3efc21183bf0c0607145a185bf252a12d47e284551f8601e44cc882d253e1f14a5c843f0bae) (ReplayFast.packedGroup 6 0x26ec1a28347072a226444f869b28e6237a1cac6230bf618046e2912108aa44921a5c6750cc21c642dc8817112622c41ca86230d360e741a585fd0d961b3499288de8693000401385b900a61d0c78987190cc20a7c166800526920f041a484c31126155477a8675038e11542ed8f270bb20f0c67344c38c46180422a8f26874722c445992cf0b0a188c1d185890b2212a603f85d286933bd433a80cb0e3211847968081099623742a88947116222cc004843f259e212c2e940538e8600141668001269245bc0658f310062009c21491df00a60f0414f834901ee1e7c3fa8f3906f62fda1a4c00126923cc4013842900a6477c38d870f07820014262869106922e1c19c8a7886934d240008f31085202540b98277085248ac0b987ff061659ec13083351b7a09b410390e084c3393c668417386724d42029c0270b7200041e09349000a0b3414f830b0e863cc48b78429006221ac2a892230996131402980a71712025454184891c9e34246d5826919a5029e18581370cf25a445a983391c9e2dc2029d1df225212a41a38b650cf23302013c0012692009c3a19234804f000401387431e5d009e2df80010782001416682d3053e00c401384cb0e8648bc8ee8e3d22da1c640e380cb0cea115490b83c30c020f3489380530d3622c445b88b30fea1f143d292cf168226ec35980ef0c460d141a583490242048c32e866329264c3c12180bd0142012c03980a680a7009c3a18001000a131425c922124521b246cf4027800a00c42df800107820b3414f80270aa21c643a191dc804f1d0c8b6400187824d2400282cd053e0c2c01c8da10002133495e883710661e9c44f8793004e457477c91871be2108438c841d0d42161c16486710cde1dac36f865d1b0d009e166800500020f0495e88370f4e1e4c266829f007203dc06480c701e64aec419889f105a20e49a48da1004e3bec6fa91790842048c8be82072166166c8b994991b1a119c3ca886328f6136c337869e804f014c0028001257a20c49678833113e13349a48da1053e1c64350858f0cc2009a029c00500020f0495e88370f4e1e4c14f84cd01e600e4419889f269236841e782cd05a60c2caff8ef322be198421082c9040e1c5c6a58b7f19fa025403383f9183100069a48da1000a0f3c1e082cd05a60a7c4979039019638ec3f083d9105a20e400092091e461f6494a9353040e43542cd91ed197611548f84001800a0b3449780cb00720a7c1e093491b420f3c81c8e3b105a1fd441c929d0fc212dc26183d9038e0efc16986070002098474686a51cf6495cb639241009e32eca4c8d8d0f06491c269846300de14f42938613089900061e78005059a24bc065829f269236841e090390fc2130c71d882d253a20e43fa8607007220c4967882f0f0e0c2c14183c1269236841e79039000a0b3449780cb053e1f842618e3b105a4a7441c87f50c0e08dc9a48da1000a0f3c81c8e3b105a20e4166892f01960a7c1e087e1096e130c1ec82d30cc205ccb0e8f571ea210fc22a80011e7e36ac02984731dda3cea0b9d3491b4200141e790391c7620b441c82cd125e032c14f83c10fc212dc26183d9040e000479b90ad08aa24548998cbb2261000600092cb1e5636ac2cb859921ea43b487882571b8a53ec0b9920f26422e12141c6610a7e16142c4858f0bfa17fc38a85f905060a04356955d073a361a303c2d317f2368c697934924d20014166892f019640e414f8455248a13541f2914489ab08dc1a380791e990f96922892f1b564b2c23985950b2e16646e283452dda0a0c24e87650b16134c1f2923e87834d2400282cd053e05643a18a6707821354303892f2072482493480cb1c76057c416883124ca4a743fa92cf08aa49146a491452b0a4b2c6d585970b32099c6e289c3068a5bb40a684a30459181e26a830b053e0b3400293490e860f0401c8a6702b2133495e88331062227c967860722ba3be48c3815f0e32185c20e9181070a08dc164845522021964ac28dab08e6099c6654607a57a20cc44f88370f4e20b43fa84cd019619d44dd8f390916523c4bc8ae9240e3c7c3b181a7024e1c5c99f87b505c51356185829f059a00149a487430782299c26a858d883638ec416883710661fd43d3889f0b1a3c847ae848b1df5163620d8e3b10624b3c419889f105a1fd401c86610b1a24bc79180cb0ea91636330841b00721334164871710c206644dd8f392986069c08781350f560b8a26ac29f000a4d243a183c10072299c70b8423105a20dc41988390fea1e9c44f8799099a13540af8607040e16349a482cd230611548ba8cbb22e6245485944d58e864d241e0829f059a00143cc84cd1c2e20cc44f882d0fea1f248af8f39298619d409e84d515d11f263a183c1000a1e6433084cd08461f240078cfc8f9305643a180050782108c3cc84cd0cc25b34040807b19fa5b740d147998e860f042118005269205643cc855502be1cd4230920b01021984b66800f15ed1e663a183c11c2e20b441c8799240a11548f88cbb23da24543e1c20721a91e6600282cd125e032c3a183c11c2e20b441c829f269200e4533879724ce11549238cbb24824d24166892f000a032c14f87430782385c41687f508461e6413e82e124fe081c87d479982b20d141bc836f068e451cac2949304ce2f923cbce1710624b3c41687f50846)))) (q (q (ReplayFast.packedGroup 6 0x1471d8833113e20dc3d3882d10a21fd400583cf059a0a7c24591871df6009c0af9183040e11548598439086621ec26984df138e45e2013c4071c7620cc44f88370f4e20b43fa848b1072133401c898908424aec062917d22f2009c8c1804d00a657dc364852509a6137ca4c917280a719b43458def2666147c5cc404d834219b46f784a30ada2e6a013c4cd080e2624062871b078e014c2b5401180164d2400282cd053e00442658027263e299c8ef8f3122de1c6c0af80310aa1009e98f800b00221c5c2df800509964d24166829f004e057c02680cb0cea154446e80311e5e19841d1404d853e0b340028001001600449a4802700c245b433088e3046e43fc795804c80c310e438b84cb1132227c6a288dd0b0e19d43648d9f22cd014e296866d0945009e8ee91510cea237445888b30fea4b3c79c83450e2e16fc2aa84610cc2188c301932d222100460058001000a0b3414f8011004e4c7c8a891db08aa10e4219804923ae12e40298ee6804f4c7c013934924620b348b58f2d0e6a002c00885b9007e000400282d3053e0c2c21c843308c2020433080ef02b2111c10d90dd0a2617949fd927f1872137c19985090d19009e00580110b7200049a48005059a0b4c14f8455087210cc01392191e6245bc1e18031019619d40248aed2446014c87084470bb203dc4fc84a90f3d014e43d927f09a60b846e8402780161c640008433087211540088005059a0a7c1858049004e4a64029806122ce43fc33084b90ce608dc1fe406187861c642dc83cd2246198425c81411a89014e8909165046e0d4a013d2cb0b2e3cac6e28345009a009c793820721ad01362bb8ef4804f18041e181c70cea1fdc79c4011801600049a48005059a0b4c14f8011263e299c917923522da115438c84390866485c1e691271e56012486f8d2f088e164a008d1dd08b64802005c03f26924c7c5338005059a24bc0658001080e0a7c21c843300a6002c2aa846101020044a508c3924fe0b840138e3b164a20b43fa82811bb219b403091f6804f155439a91e10e3a3cac89584b50ef2528a008c00b26924c7c533800500220b3449780cb053e009c59287c32411009e38292368017014c9a4931f14ce00440008407001620b444988b523c248dc91984552436009c6ca400b80a6000498f843308724d245338011001648dc919845524360f0c300804d244a137c43d8704809b1fd4166892f038e0a7c33e8dd90f8a0b842ec927f21c5002e3fa8001263e10cc21c803f000a004401882cd125e032c0e3829f077e002c3c1806f014e0134a50927f18720b84140827d1bb219b41a281df00c247dc1a39136814f1fd441c929d00a6000498f84392692299c00282cd125e032c20382d3053e48249328455248a180426a914507ca38ec41892cf019634bc11687e106fa0de4315404d80a6000498f843308724d24533800500220b34497840705a60a7c02680490062032c10390d51efe1e5c3f0404989be0122026c20721e9012696582710b321274999856f0a82036c29c8b1c80174a7c3fa805300024c7c21984392692299c002801100620b3449780cb080e0b4c14f800b009a012486a90f521f211543cb90e9131211047bf92cb0a5a137c763404980024c7c2198005059a24bc065829f24fe0b841408dd90cda000498f84332942004402984390092018626f9009278e1272024c0610091014e000931f086610e49a48a6700220014166892f0196101c14f92692472482c71d8b25105a499c428845500a6013487d903d20124e2c92b84d30cfa2512029c0cb24162c949338455248e38ec41683bf0062071c3c18079228e081c79590fa80233d6c9a48f5d0b6e3c8c00282cd125e032c000840705a60a7c185931f08723ccc21984f9007238ec416882f10621fd43c392cf0b1a26241ec961d05063d5c11b8455087e36ac96584730b2a165c2cc81c90ec90006000801100a64c7c799405380a600040088743246d014e3a19349078200040088429014e014c8f092390e3a19849198173012a089453d8455276908969a4967b002200048f082cd125e05bc965920f0b2e371489584b529a505ce5c2800f0449029e09b86792d221d0c5c286612471014e214801100024d243a191e117fe009e25a82071e56438a008c743053e0b4c00283c10002009c1a582cd22a209841a480530cc200440538717269205ca130c5b9098a42242f44173abfe4764a5d8172802300040084173861602540b98bbd04c209bc37293ba814f009c029800106961984aff82cd22a200141a480310b720f049a4829f0616154426584c5014e34249668ee707f2334a1a5c0530e3200041a4802707820014166829f06161984077834b0b0a08dc261434b853e00141e0802700a60d2438c9349072a0d2a261d0ff1e5615da1cac89b0f4a10a42aa84cb0e6a03cc5c4809500ce2a0a1a5c899113e226c3d28893107200041668005069200c41e080270b720a7c029871910d60c2c077916722d611548b28cbb22c60d2c0798587024e1b248b484df0a4d0d2e166800106160a7c00283c1004e014c1a480ef006216e438c886b22ce13148b4859b0aed03be3308719006216e40658551099613141ca80ef1c9e0d2a1cac7190f3e1e843fa92cf1e720d141a383948697198401882070b721c642a884cb0cea048c1a587f51e72) (ReplayFast.packedGroup 6 0xa8c2418c3b2c0a57a441088a1104e19542d68d010caa20743b988a5005633ec2f88655005610ec4528cfb1b1e181c04a8d968c0f393c9eb8e53198e32f22f8c87d02864cb4380809516fe249c6a18e528b5b0e1ca2488a519f50a8e0a08bad0b5a003c6078773157e14c441188630f5a0cac15180950ea6393c49a96952c5d0a8e55f800f181e58bcb4a8c0b0be20a8c60845f1957e5a54a22893518160f8420b93e9179a025480c93428b5b003c60043b5abb611da190d46327390c16190830518750c86007848318910c16564814101360ed41858321062a30a461686bd203223ec1828c4d0e4609e461885ad012a2d3a1dac141001e31243b98ac90362026c1da882710fa17c46228505012a2d3ca908927189a0fe462345f1801e312428f87f308fa310a0a0c095028217c46148af5169e039c081857b175917c613385f08bff016425445f1828217c22fec693239d17c662f8be9012a2dd40818dcb0af70e2c0cb4141813605042fe851d186a003c2f88ba50af617fc0078ce10c0e1954b6b83e107f2337c0078ce10ee215ecb4a809519ba2dd449388792032218c9f48c9a8bff195404a85fe8c0f120c66645ff801e3384672862115ea06cc64f87db114a337a2f8c1410bfa14745f4457b801e2bd42bd85190bfe333228ec3390fa5050657a851d0a36099c198800f189217cc5d6847d0906310c61d80ad16f217c4303863f210a05046224607815a003c624876b08ea30ac1f084a7188917c6007826718921884626963500021d3228ec6c915ea003c61a8ce10c0e33342f8851d199a2bd40358e568c0f1b243038cdd15a22bd40078ce10ed617cc25383e1288a003c5d24607801e17fe670969508fa33522fecce304ce312a138cfc7147508f6138823d2c7e2d0a2f6d03310a60ac449e4271847a3a0c5a184b11fd5022e138808a86bb09c41ae45e984e22b922edc2711881175613887dc849b09c412645d384e226ca26bc27109ad16e613889e28b2709c470e459184e226a206ec27101b916361388e8e8b1309c44cb458584e234ea2bbc27115a515ae1388a6e8aa309c45db453f84e2269a1f1c27107c5138613884e08a7b09c4653453984e232aa06cc27101b1149e13890268a1309c430744d584e225a2262c271243d130e1388b02896b09c47ce44b384e22422254c2711fa5122e1388dbc88f709c4833447784e22e7a223c2711aa501661388058887f09c469f442184e235ea1fec2710a710fe6138872c87cb09c449643d984e225621e6c27113590f1e13889a4878709c442c43c184e2268a1dfc2710d7d0e8e1388974873f09c46e9439784e223d21cac2710d010dd613888ee81bf09c406f436d84e21d621abc2710e950d5613885ec834b09c40d2435394fa33345808cf9033e0d521a5c13f11150d261388886868f0d1c53989f0868f12144f842e984e205b442481711259046608c8cc306da336a16ecd251a5a33844958b9685a710b423042cd8aea11546ed42a992ee156c2b285671a510a0e13c80e5038d0666264819885030dd40cb427f98d2296c23d8c7082672dbc09941e9836207a2099c42f02662fca05cc27129be02e44d2427d8f16098e15582ad168509860d395108497039c0cb422daa2e089613c81c684271ebc109422382221dd428293f68437110c23b41e1899a3a9a0e4c3470552170c38e8603072e205c40c929d0f96088c00181d8838f0b7400082d8811351140448262834308d46a64199898e2d0a0cbcfcb1d3631ec10780ef1f5905ce76b8483148d057e00093d0826b2e645548331001e2e5c2f9876b16ea14c441188bf2d3e04d45c94141815a0fb43f98bd7086504d6554832f0a36003c5cb847d0906393c5c58b7f185602b49e09583088625da07bc8a50886377a077c00103b9036e0dd833a81971c5c2c340c5adaa1664a4b40a79bce373a050c8d31bee2c4a038c6ad0db501be037823904663e62037cf73046e3d82030c9a103e5014e3be93ba809b065cafd404b80020782013c0b108e100462df8675006209fc3d195f70e261c444168837105e1e9c025400b8a0659da002c039099a09fa000c30b053e0b340028001080e002c00893491b42009c026805300c200e438c84cd1c7620cc44f8ae90b1e26fc6a283cf0cc210e42199181009245da030c719272a00e42668e3b1066227c574858f137e1dac337867102be262c28d86610cba37c497e405386160a7c0028001080e002c00893491b42009c0268039059a4574029858f0ce6018433089aa80c3455c1e7915b087201242194053859a0c2c14f80050002101c005801126923684013804d1de6457471d8833113e20b44288039079e250c70a915b22b210cc10390af08aa012443d915709a6271a026ce3b1066227c41b87a7105a20bc266867515d21c44a4787630fea26ec3568199021e26e40d38f39027a122c1df804b1e3e530c026813506ae1ea43908cac809726e40cc81a70fea3ce409e89bb0cea032c0e384cd00720efc470804d06ae180c3e2804b09661754174404b809601c43c1404d8d5a0e7c08780cb038e00e41df880f1026203440188bf030e22346bc95070142175432d85fd0496191a013c29f059a00149a4801100160004203802722be26e46d08e3b105a1fd479c84cd1066227c33a8ae9240e530c17340278002101c9a480111b42)) (q (ReplayFast.packedGroup 6 0xe1c1a3406188ba1df400780190cce4d2406d845f08ae18c425786370036241c1ec8061013a255c76886832d46038419c83cb03e2202463441f19cfe57fc631849317750386007826f166a11ccacd8ddd0796068a04ec061001e00643188637120e0f64333877d095e006c8a0845701b616842f3809d04de11cc0708b2107fe139c61981bf0a6a071c19d40e18bce4d2404b808f1e520cec174864914c61b0c201409d801e199c3be84af003618c400c8637120e0f64185863908ae117c06d934913620edc19c82692882027404b823f0b6205dc38694950a9902762dc890f1cfe313c52b8b55159e02746124061801e199c3be84af003618c400c8637120e18e422b80db122a40f46ee80e113620edc13481f508f6018407ec5a1047e2c82070c00f003618c400c877d0c6e241c1ec845f2692199c137825b01fa255c9fd868303e22c8407081030b72144c13f41f1801e023c3b083cb098a41b207ec26f165600643188637120e0f6498b81f10676038600c81c71b72023c42440db8cce1df41ca93490c32003c00c845f08ae18e431884af0c6e255c00d890707b21bcc06d8339066a09bc2a8931501fa025c047802f051a03846c440fd859e0cd419c830b072a2c7449f8d4f0ede144c73f8eb11ffe396478e40db801e199c3be84af0c724d2406d8b21163a35f407e83370212584206dc00f003218c431b890707b21df48a08667095e006c1ca89570c72115c22f8097011e08fc06d82f10bce148c26f83fb1d7600bc148931a81b70d3c06d81768447037448f40c5885a031210ec5410691080e2e3846883d7144c03241e98bc6305a0e0cdab046e080a0dbc00f193a003c195831315c5057625f8196828312640d241359eae083484e411784860192053c2791081028e0328a4f159206bc051809b014e30d43bf8485091211fc61d8c491886045c09a864d0c3218c431b8639188a2eb44838c4d176a14141aa86f3154236a45a740a780ca293c2428c3b014e311409ac0a300ca293c244847f1892310c3268726822f028c0328a4f091211fc62496c51885029e0328ac9149e0444282969a8147019452780a3035e2b22051cac9014e31140518c4b00ca293c6d783e10f75029e0328a4f014e21e43d68067022d029e62580a3014e146c0328a4f08fe59dc62185550c9a0fb42378443188e15649e58c4c822f029c5138c350f02028c6258065149e146c9e4847f120a30b462180e52cc61b1c32683ed2dbe0d54a9a84e10a86038463c833318524be40af8dfe814f019413940a3987601942428a4e80cb028c0a082a30b5a01940db8773075607a409a8385014e09bc41088a12d2a07047fb9449278e347458c40a78282019409a82a3014607a441088a1104e21f404d85ad070a11f46898b0d179e512427c966512a634342a486bb022e0fd40538438826b019409a80a300ca16b41518141075609bc0f481b70ee65a540ae81c083d31dcc29883b3163d0706413887d0b0202549e382a882bb0254649413588fa02545c540a3826a0254051814101360a8c2d68065036e003c23e830502ba0704a2284730caa0fbc22284770c760f6c39a84390aaa13e483c82971c9d07067568d0b1716088c586415d8ee60eac1fc90190f7a57a4413887d02ba342c5c58b0d1a1a1414493415d9b1e32040a18d66826b028c29385ac814702540a083ab15a2003c15185ad00ca4eac41288a9104622fc38781e9043a04d427c80430682598c28d80a2826b050400782a30b5a019438783ab15a206dc9d58823117e209445481e9043a17cc0ae87d50ee632548c9933f026a1d0435386a90cca186430f861b1b8630ac05181c108fa27820e0c1c111061f143e888b10d42074c9db81eb042107060e081c3042108762f983ab15a206dc3b995d50a4a32548c980430e821aac35386a9068619944f689ef053e187c30d92fa83d305041d58ad10b5a019462581e91a42393c693847d2b06229468841e9ad2a11f4688415d8aaa05041d58ad10b5a01947278d210fda5992032c00f1892050458d832b0b5a0a8c1d5809b00ca0574a868095273905761518141001e026c2d68c4900ca2c6c19583ab012a0c849ce851f0d76045c1fa800f1a5a16b428f8141001e2c6c04a8b970136024c04686bb005e13cc2a4848d10de349208bc4f50862046c08b80a787ba279a032c00f16360cac0328ca9014e0574293946282bb003c58d832b2756208c45f88030f5a1dd40f485271a5651a435682ea814f003c58d810f2756208c43188270eea06c41cd950d1a3e393c05393e907c251146878467030e02540ae8b9680cb003c58d832b2756208c43180650d7a1b1c6958d1f0a4a2632032c00f00ca13e46df946280cb003c58d832b2756207c405882710fa208c43187ad0eea393c0328d0f012a2e5c4938d252b06155437f844b001e02ac04a8b9711f64eac41188630f5a207c58d90151a56087468f836d012600bc24d8a0086db07b40c7421d83620e6c08884172a2605743c84065801e2c6c19581b113ea27cc1d586552d2a511468f83e107de044420b951327aa137426c8d2b00c6019435786b1019a0db480a85b50e021bfc80c8cc51a4a2f7410e93d88b5b003c0a085ad1636312467e832b0a32393c23c8d0f0caa2294692855b0be302545cb45ad828206dc2d6832b09062c022d6c00f0282) (q (ReplayFast.packedGroup 6 0x26403d8b211abe18a40ee800105b24b2c1378b350b2a193c0fc81bf0f810dfe1c0837f085d18361e491bf047913fe04b834c89af4b8c2c7894288d313fc23442ef8e8e0bba0c7c11b031d0d760c9835c810b183404242298e8a135a041c08304510ea601d83a88043007c01041d7801e075a07ac4b901e90f8e82a83e2838b07143ce45ef8ef617ba2c2c05b0e7d15762b78b4a830315740c044118eae16121f4c41107d1135e3a884d68233046455b461b92222d8a309c25b04e50a9e15382bf1ec517a6aed88688bbb110c81e45db968624bc15285ec890f0e6c12084871a61174e2f481c68b471d449e7417d828a11540bb413190f221dc3d687b3026205f40b1456ba7a21cd225ec67b20a111de02285da883f01fcace441589022c521e1cff324b642446e3922685f312f45b940278032009a159c77712aa0d52127c0610a55045e08b826e848b588c33542198802147c20241d78c9e1934a9c40a1814211f43f54011856600420b3c1d7064a1464123842f02ce025424281b304320cdc52485f708ee290210cc407139605ca0b3c3250432003c242848317a2043c6ad816684330c942428a37021e356c5204211a74a3d020ebc485053e075428c848303ae2fbc0078a3a83af54fc0b3ca41001e303a091c1732d2a141a07fc0ef01fd0486632937081ff03fc0b380ad04ce048428881d7024608420ebc12101fe14440b380ad04ce075c1998211830e399a0ebc00f12e60cfc6ba894f05e21054b0840ff82ce02b41338337030e0ce42e98463077204840de81d706ae03fa0ebcd750032003c111891f0ea215ac06c808d01260d141b3802f0326017c2ee83c31022233465841218242099c0b380ad16f104861338167015a04840c3846303ae232c408845d046639fc80784572b5a3abca63929f012a117c41684f50afa145c657810320d2168c1ea41d784ce059c05681212c22061ea5085df08e904860b380ad04ce003c199833705f2117473f81230242378404a8b530716092c20f4123866600640de803d01161ada090c6190242253c17896110c26369a090c00f06161ccc6128acf130631b4321876b0cca229c45688a30faa22fc974969f18d604741fe81390242075c1278f1f2c22065c88d812705e2086410b8a25135e4574354886c82430e84760902f1ee208440908123048a061a127c2331dd607fc127461384660b047cb45d384ce2de40b342f984ce232c19b82f705f25284460901d11e50936584825504de1cbc17b82f905e20ee41db85d3049a39da307c46f004e0354344460780324d2c03f816d02e2073c0178d6504ae0d5a2f3ca2b01d232d22a5c09104e615343bd854b0c1a182c70f8d7e8a971534139877b003231bc4d885cd0a96402a2a6c63b0bce178c319877b003215322f3ca7b0bc702a4b1a45e19446299452995410ded171e3628a7a8b77164c59b449ba0c2408c82b905909363ad22dac9b5090657b22d6c4891a0d153663780908a7f15343958633003218ec6378459087214fc292454d8e5618cc00c863b18de15c22a5c2551b1d15269a1810303411516aa08b42887b10f441e440996d6102432b4039807641a201bc039006e4f4a2a1d52f0a83040c0cb453181aa0b3ca214223853e088c15a452f9daa4fec10444f5a9423b52279c2c105862d0a271c03704720b04a7644e1846a271226ece350685056e0ad8ae089b325ac4b644d593ae071a25fd25924b616fc37d44af963a18a44e7449f8e8a380a0d0c49f03424c7c7d741a183423eec9a4849e834306843308fb8834312fc7c683cf095e06847dc44af897e3e345958f79095e3ee225fc49f1d3212fc9a48fbb046e3eb225fcfb90b76385c41892cf1a9a4d247dd41a19f7606847958f79095f081c74c41a19f5e106c33085b71eca08047108f7910624b3c0d08f8d139a3ec42578d94887b180442292cf087a156431144bb837631d2257c2391f59127e7b28fb9041a3a6224dccbb08ca259441e449982062d0a24bc6971685124e0488d8488ef14347a141f1978607c221fc5e500ba10fa233c03d06ae30e216cc00f00da0b640ee4303a58210142f08302861b1494021410d86160c34086846688d30444a924467861641f220bc0191c150c361859629082e27742b99629012e393400e808f11ed0076009801d061a23f220bc30b2c52231a194c1a7065254aa201d3e50f7d0ffe19886ad2792043c0f394ea87f7355c95643b58c7618cc1da4297852e0fbe3bf8ec887b303a40758b5487970b0c2e386732db614bc45888b910a21f3c2718496878703bcb0843b3855208220a3c055028d08b6524822d146d0ea601995f4873725f42b3855b15310e5626f854a86db127c1d443498eee4362190c06f046612dc89a422984ae08a2182c4f91c890bf627c96631ca50bbe17e85e303f2007c1e142eb84b2562a172c33b03de1a720b9c173090a3b5a151c05903f10a5e048852a84ff0304036419989762acc31281991fe508fe69984d4845b1db4502851b0366043c18e822d04fe21e4b3b823f14960a5c21793a714810a5e3bd90d9148a155c520423f8d5a08fa13fc6ad063a043c3b6851b0f5a200c45f945d05d60bba116c76d0a3606cc1168a3b10465312116c31d021e1eb440182e5026228d4072822c847f381c52041f18a8a0922070cd811b4a340206dd611013b) (ReplayFast.packedGroup 6 0x15b4b6c409f983e059c2178ac3013e2efc33b8c0e813f307c0b3842f027a0e741098c2102461dfc0738c15158614140d9811112a21fa4523818904fe160495a887910ea027c4318867180a38dc1128c1a84ff15542ad87310dfe306a109cc1f02ce10bc09180e7182a2b0c28281b3179e159c43b87b305c6039c60a8ac30a0a2f3c43c87ad0efe04445ef8213177e0ce42d486d917a2291c18c806728b9084e0738c1515861414192824682cf048cb508bbf1586084c610832502cd084e10981232d422efc3bf80e7182a04342b99629123a504c19b8c1b17be2c9c5e8421382465a845df877f01ce3054561850503664f14a08830b17a209fc61085730ad6504cb198bdf079a565ca55880701ca084a13fc30b02cf039c60a8ac30222356c607412397de2b0c091832b054d048e13f816718360d240918c2084ff10bc13f8565181d09fe5f780e7182a2b0c282934d04fe0a9a112c0d7181d039e0738ac28247158c60740e781ce048c13940e7812a039a0b3c557181d039e21780e71842059c5f7822517a20c542b382a6844b0af460f80e7184210bc0b38bef1c72207c40588270f72244c60782252966150a15ec0e7184210bc0b38bef2b1e303a0b3cc0f085e039c6108567034e0c7c28780e910f221dc3d6885b0f6627245ef82bd177e4efc0b3830f16a2307c5fd8bd1091a147c95b42bd885e03a42d48bd106320982073c42f01ce2efc15e82d10eee0b4c5f7833912a21bac28f817285a72efc607850f194a4de4185831517be54dc5e842d1983e039c5df842f0a36303c074896110f222043d68829298a2fbc1688bd1066658d44828a4685a30c7413042bd8d8e2f4435d842f183e0c740878e05274e303a073c325085e303c4e98bef0a1e0a7c08180e70a920af419b8bd1021e09849d387a90a861cec400826305d90af62178c0f0aca143c07381a7183e04c44b04225885e30842b48bef0ed206ac5ef89c9122e39040728225177d0a9e7278c0f0a1e2b0a13fcbef06fe2efc4da891304fe064c561832f062a307c3918bd084ff54741898bd083af17b42ed82bd054d072681a8e0080a31734028419f9436287c5028a0d030a281a0a3c26f0486003cac1869d218613540f5414188860d42082c30b2c69035e27d873d08d102e602180ef012a145cb088b5d1ffd022e1b681d30491006e0b8803d0116035cb5083c70efe030400d9495020a4c1413f816d1a6e210405c81750282117459e86e70bfe380c168414188320f241f5875b033e2c3c59b84350861035e04a80b904ed022e047803d01165254000801b003205b40b8884905d2016421b857e8117022c0b8816d0002006c00c80d71ca6023c42480590a2d035e045801b0032051a045c171007a0f1c04580c100360cfc1828171007a0f1c13f896f017234dc00c817502da035c72686131e51022e00d833f060a05c40b6803d078e09fc4b780b91a6e00640ba93ed1e521d6c12d94a1011610dc5c040d78eb627ec5c082d3166e02dc6b284be8173006c01e80b90c22006c05c814101ae1f5a0a0c01902e2382408e83a305d1035e06b800f00da00f469b801b003205d40b6815904d25a846b28141028f10dc04782e88283394c4798c631e9e3af47a58ef71dd2072478d40d781f602e4007806d007a34dc00d801902da05c40308b371ca6035c0a0826908f6145a0a0c03d02e205b400c801b1a6e02e407d800f166e035c030834081af382408e92ab07ee14e205cc171007a02e41e3810503ae066c4b7816d1a6e035cb61817102da00f469b80b912de0f1c0cd80d7020a075cb79834281af003c00c80610c6218dc22b8343067e46a481e8269074d02e607d800f02da05c4036803d1a6e006c00c808f1092016405c96a11a42145a05cc019017201843188637209502e600c8dbb267a050200dc171007a006c06b8147001e149437296c52776023c05c833904dd051e0a3801b0a49051e04a814685a72d2447c8a58828f00640a382d9085a006c0ba845115b200f41ed860f00da035c59e850716920b4c945909a85b3051c03680d7167a00f469b817502e209dc13984332d42210493f83c7016e0b4eb158a8a828f006c29140d78036025459b8522803700f400d8019011e23a200dc16d02e200f40d2801b01ae52541a681470da614aa0a3c16d07fa00f400d8171034a035c1a68b37167a147c00c80b1028e34dc6b2929102ea367c16984510b422b342d1934485a72cdc28f80191b3e0f6c22488cb09b23b5200dc03d02da0ff40b883a3034a006400d87f909ee14ac59b82d312061cdc13942d38036452c27b401b82da0ff40b883a3252200640ba84e508d60ee416c852b085a006c16983ed07e6142422685d108910b66235803d02da0ff40b883e50c0e0e8c0d2851f05b211b413485c688db00641748171007a02e4139846d070111ae01e816d1a6e05c41d1801905d2069416c8c3306750e0603096c285b3096ca5042ada53e1102005c50328b24d8c00542ab85562d0c0cb82ad1f4d0aae155915d058a24ba155c2ab14d507f693789fb03f90b464048ba0826b04d4932429d8c9e273a04cd2cb0b321654007806d03ba071c9a4931f0132023c00089cb007e1cdcb3d80af130e513c00e8d5d0539007600e88f68297052c235409983ba00040078b21013209a4965931f05a202ba04cc03f001e))))) (q (q (q (ReplayFast.packedGroup 6 0x43c18c8c3f03ce05a2094cd2d172e2c6c63e81278206092a07ec095035633840b5809502be343c0d5812719c22e5c58d937f028e21d4696939d101603f2093cce116362e5c0d38065014a191427c94630eea1aec0b585271a5a0e24093812b007a109a093cce10252049c1d88f0b103e0cd49748c3f195104ae6708ea5025606840008f6f03fe04b20b5cb97163605ac63e41ab812a2e5c0af8d0f00a2068e0cc8d2d00ca090c04f8e81126e33120ccc6ff2621051e670806504862c6c2938d2b065e051c7408cc4828f33843ba81ab06de345c1d892cd1a4a207c2aa92e9028e33f40af8d0f161e019466b8c0e82bf0fb422187b6828f121423c8a911a1e0456ac188a481fb0c2c670832f1c8e34ac96094b304f2390466240a781fa090c032827701fa027c58d96290b524cd45cb8cc503120de408a880b028e349468b91b5014e34aa0a3c24300ca38dc587411586f2090c03287b11b162c3c9e38d2481fb028c5138ce12c5216a499a9635172e33140c48a91013e085c1bc847f1782343c71b8d2481b700b40214085822a29ea023c3b7037d00b6023802d166d01861db81a4808f115c042804702be0184295903d0afd022e00d8102810b011c33386690c6e18c431c815f005a0c2c30c8249028e2cc406d8915010a022c07e826f068e0a2c1c3819905ee15dc19a865f0de650ec1df869906a506665988347070e0a2c1a08fed0de6257c2b181a281fb00b40af80470c7219a433381471662036c042808b076e09a4199847b0eba07cc07e81f481172454124836d01160e3424d40db81b6057c295857e81b700b40238639028e2cc4124815f03320ce406d4199805a011c31c8147166209240af836d071a58420a3c02d008e18e44f5824902be051c13494410609051e1a3838708f21214509944d1509011e0168a7b08ae4ed2016c45f00a203fc187800f02861a7401682e32d5d00b6007814300a203fc187869d005a0d04137815f012a07b40238fdf0b6a14ac378404785e200640a1836101260542016c02d012a003c0a1805101fe0c3c34e815f066a49fc0238dc109165a0c43881471a7a29e20a3c6f1082614044bd85671909011e007830f0286014407f869d005a0cd404a815f001e09bc121805100ca06642d096830e02051c023968a828f050c6dc814683331d143a7801903f2108455c85cb038e3324289402d801e01440a180ff04de0c3c34e833b05e2090c0af9081123e00b40cc844f00562792016d08100a203fc0af800f02860c3c34e833b05e202545f68197123e09bc1728343048600642458609088e172c0f5859b005a2b3c1ec806485770aec3808108861f02540af805101fe09bc12e961129de003c6658e29070a07c2182c45d1cfd06660cc806485c7045413742d98fa6152c6b5424b871e092a14bc277052e1bb2169c77705b258a419b82d300c21f7a16cc70904ed0b4e53d85732826151a168d69504dd061e72c806b00d2285202ac1f300aa061a15ed0130cd50ace2d68a80854f08e41904293ac2208e480d427f955e2a92117c3b701b90896228846e843f006c25d42138672152c1f7924a82cf18544fb415d890a120c50d4123845e273a054ce91099a3b12050c1331d0e0422028c45f001e02840b3967d0b961d3c3a280510152010c0ae8d9f0245059e00780a10b3a2f840b385cb0866117c1098457012654541fa8df88427117c0b385cb0866173405480430142003c5f096bb0245059e0548043001e02842ce8be12d0618f4305845d04264d240b342138866117c1ca951482cf1174219800f014255b431e860b005602a40218be12d061d9422f8123812a048c03282431099057622e9349015210cc021851f08ae21ec80540a181420064319863b0152382a050c095015202842f180430a4a115c1a840a18152010c054853f0a4a18cc31d80192c6630ac0ae816720e210b41f985b30dfa02842d581030a260c8a050c00f014105760ae8019015214fc29286330c76050ca7b816720e210b41f98dcd067a16cc03282930b56090c10f415d82ba059e22e8d9e82bb02a429f9633028641c4216833d00ca090ca5e800f0d3904f628f86ec815304f422b80a90bc6560c015413d88be02a4319863b0032050c007963308ba10e4219813d056613741a08d9f0a4a16ac1f985b2827b373434e40a9812a003c5f0815f015204f40ae85bb08ba10cc76a84f5018649fc121872903d505762ba813d88be003c22e843301525a0c0af81430b7604f413384f4815341c4154800f02be15542dd80930b3a5a0c0a1813d037a115c05480c1016a175407b413d9ca204ccb08826f191a01742ee82430432057403241239b72144a073ce4d0a7e35c206bc0d52885027e56180e7182a06cc282809f0d561db406b8c21181e0c7c27e86911c5e556c703887917de2f445df830b10c616a4a3d846917be123460d86f7085e36a42b7849e81af303c06b809f1586039c60a84fd17de1decb6c8ac3013e039c60a84fd17de035c60d8e6f17662f7a06bc0e7182a027c3558ac30a0a06cc2aa856d2cee303c60d887910c611a204fc0e7182a2b0c2828111183e048c3bf8167085e084c610809f17be504c2aa856d181e306c09f873926c221e443a886310ce035a04fc2131842307c0b3842f02461dfc0738c1515861414088813d013e09fc60787391836) (ReplayFast.packedGroup 6 0x4774aff80bb1e3e013c4478035261a20c49678833113e20dc3e7882d1072389c04a80cb240211548f7846507d22df41f3807700e606cc0888402819702548ee86190aaa11844e6911b019641843a6898f01a210bc0938d62819703bc0ee91972412355414f833101950c3e18796ae862b3c7c86881ff20c212ac0779196861f18642aa809508c257fc221873504810c16163920885f30bc4584416180b21f9a09dc72f2c2200b4903874d020309543ae81e6808b58443978101008a4822080d2072bfe477404580d1853e4fbc4c3874c808b3c7c01996110e5e481c02294a12d9e4bd4121911b0e9a457415881f308a21f1c9cb91ee808b116c397802d240e364c642804523f610dc39a82f9241101166428f1f23d2013c019872f005a481c1859611008a039427c85310e6a48248ae871700362ae45af810113b247d406884b109ee2e6c4c28b1f1a4622c408883c502760582181c52d08810ba63be82d885cf31dc23f8a6485cb130471d42e3849e1cda16ec24f25f10b66007824f203d0af600c8df9279e2c8215dc01b1b71014e127805284ff4dbc13f41478f12051c3e5858f0d810a562b2806285030d7429981a4849f0a0412780da813b02740f242838136040a04ec09d04910a06334866708ba18dc01684330502179402e927f100a2e3c18184572db90a0622e802d015d05760ae8a1084c32c3c5448515196907964f58b3080ab511402a41e18c82065a054c0a903c207920a3c2390e32051a0f2c20103fe3cba0f0c0a9040207fc0f281e1039102a6054820720de02a410381e5039202a41038f54815302a475b424781860ff4475847a843b1a4499442178576350a109c529008508462b1806283fb143c5de41cf843a128a0b8c40d2015026e0b881cf04de02ac04d41cf82e2030410841718032006c0ba817102da00f4036821307ca01ec17481cf292a085c13b82732c5236a412d8745140207f210bc9cb04de096c057842d0bd214aa109c21104de026e121809b02e205b401e835707ca248a108c1bb003605b49e281a509ce14920fac63900a200b42a58a7483cf01fc0f341f38b8607620f3d02b04de38641dc835483570bc41db83b91c7d069e3c082bc8123014404841a380ce2b1a0c8c00f013e2e8c1c28cea830703ac24b417d8c6a098c49782c51f4105ae1d481d882d309642a8415f82be05a45a182c31d2105a616082c51d89057e0cb9659058e3ad20a3c5c3204905060008342825f169c222829480df01bc0cb412d94b228ac545824b196904ae04096cc825310240d04037806e3da208bccb506622a22082c3330ba503f613b80a781fa041408b8a95025229c405385408253290419c8105145a045c54a83ab15ea276c03183910c422c3c2418a7d0efe0ef40c592dd151a141417387db14da2a3c22196ea822f045c38081290426350a094c105145a040c5388a5b032e0e2c5204117820a28b4536811700c60ce416c848314f9045e0818a710502296a082c0fd00c65a8452d8a4103a64f14a08802d0cf22a541c6862107f6418a07ec48900c5029e516838f14b5018e07e8b9700c631f458d854301470e2c04f406380c624ec67080a31a5a041407e8129172d028e0828d2b00c62a4458d893b00ce33840538ca9161e12141ff8cfd0146124c64040a78666029a082c0631522045c6708339025634b416c8104825703f45cb812b0722027a095c0631522121467e8b0f0ece03f45cb82732d2a4f1ca8693b31a4903f603180fd1276338207ec063152203f4082c48519f903f60dd812b1a5a018c54880fd1636019c58796952a1a041407280f6825704acb14802d0cf104ae08b8ce082532c6c69594630f0a060c66288790b521eb46549471063a0a0c130411780c624ea08ac56f02bd04160318a91036a5a5468f93c7022234940978559042103f6031827281ef025c05b86550c3605f495140a5820642ac0d0406381fa045403180ff2c69018e08a80fd020a045407e8095172e027c031895118fa040c855857a80c703f407b8d25022a02545cb84070e1e2c6c0328d2b28c6277c43a92e900c6347c05287ed1a1d029607e8051022a027c0328cd71b0a3312031c9df10f222fc43187ad0eda04fc2ad81b30742044400593d50322544cb4f92b50652018c052883e822b03f408a80ff0fa603f407f8570822b34b404f80fd01ee0454a3180951a4a34b43b38b9707224eca08ac0fd022a147463e41159636027c14f838d012a150a07ec0950252027c58d8ce103622e5c07e8d2d15aa209c43e812b179d03f6670809f172e0e1409480650dfe15b4225943d103e4ba408a8d0f19ae11e46628cfd01fa045a095cb1b2a1a146407e8cfc8253027c6708b1b1a4a02545cb838505ba156c9a6950d28c614642938cfc822f0194121809f022e24c4806411799c215542b7856d193e54349a640f781fa2c6c0328019037a543404f80f70ade15b45cb8d2d179e21d4405947f198a045c687812b18fa38b4123411782aa02344528443015a0e7c80988d7016a23ec08f40f7837a027c58d80fd011a347c088806504860064498900d198a045c68780f7088602b406f80b52675045e0328b1b19ae1fc419685f081fb0504687811700a203f42aa809503462e5a07ec09f0282343c07e856f0ada2e5c696812902572c6c0328937198a16a4b768ca904f2)) (q (ReplayFast.packedGroup 6 0x304965829f218e166438c84d705924304004c0d3001101e6021807900a214aa03cc079035205440e280ab24da198411b8f2b221902ae98f800f01e6007621994a104ce49fc0fb803f03ba030c0558585038e0e8c14382ef0039071603c931f0352003c8cc81dd038a03cc219927f294202ac13381c7050e26d20e2c07903ba4c7c8e69199008617ccb73927f294202ac13381c7050e4d620a8c079263e072c0d4800f013e49b40e291cd0be625cc219927f2942017447d826701260ff40a89358838b003c04f80e724da4c7c33091a31e5600d4986910d1062180c967930b239d049e106910d046a473203cc57100a2010c03c826f037a0ef43a38525036e049c27580c116124a4c11541b78b260b7a03cc57100a2010c121825509d610bc03c8aef085a51142c980d1034101e602183cf0a4a10cc007809f00a2010c26f80650b2601e20d4d6d30085041e8d88661236500ee1958313145e06da019c365083653d2004c04311da390c06f81ce800f001c75a931f000e3ad40778f1300663bcc0038eb51dfe0024736819713263c8a004ceff1e2657fc00680331de60a7c0048f230cea08c426380d31e3900ce0038eb5062e001c75a81dd0013001c75a80331e420a7c79180011dfe00343688009001a19840cb8f132bfe32e4afb858b0f3500ce00393491d6900264488007800e002422e803b0e6e00cc0e8961104aa079a01dc00d001211747908661013e117479081d100660764b08403383a21cba004c1d1001200cc7904009801a07441008ecd001207641058efe80133c4c01d800d04023b3433095ff000e1a8c2fd882a800f00340e88ee1000e3c4caff803b00123c8437086610c061a8a004c1d10065001e003845d1e41001e00685bd1dc20744142866103d6180c3138893112a1e1c79180090352175c78a87f50e5e49fc97a82e11de6041c00384e08353003433085f90a16101c1d68d930b363c62004c5bd0c06189c44e87cf10fe065c3688eff0a6206a477984e10cea17ac00481c483d70744b08410780823c8c14f82b1058e3bcc0cb801b020d07660808284836709543ae827506660edc1dc825f0bbe0a020d4c29f058e0ac40cb80d71de504ee127967a824f411c2a44125811e06fc1d1410f81e6028c0218d9b021e41ac684410f814604945838127027602945c280630ece558c9d3837d021e094a09dc0f30efe028c6d44127824a028c0318b07008603cc0fe85631a121ddc7644125960e049407980a30efe42fa092c32b199d03ce2b880a381e6342458380a3005a0c2c03181250672049a092cb0700c603cc684802d0616049c2958d0700c62c1c28780a3000203fc1998a7f1946019c28b83ff14f649fca228c3c81e72c1c051830b00c6143c0d995270ac621e45de87ad01fe0ce41998a7f1a0e328c03393c881472c1c0518ccf024a31b2051c0a3170a018c07980ff027634245838c6d0036060a09dc2d30a5503ce6368b0701e6333c092c13b024a342209dc02d0616018c093c7350aaa07f2092c06307065132079cc6d160e028c5c280ff0036018c0c1947d1a120b4c68340a398da028c0318c6d01da05642a040e79e1e198478640d1801e13c4074962e81970e441c48be681930aa42ba8ed480eb01d40db831913fd031e23e8bca818b139433f40aba94202ac0fb80c3007a119c2c283a2817b039c8354079965a1984a07407780ba179410c40738e6a0382027c66115f5004622d8011008b41742be905e80233ad422e845b08a2418c82f8045085a00440064045801a116c82f8045032e4194265845d20c61c5c6768eb508523402022c45b20be117483184511d6a00342148011018a10b482d906519da12c45b940118cc216dc82c905716ae10f465d400d801a481c0088033805a1cba006c0112c2201cc0089061027600342e180451e3e00cc027928b223602f40ec87c7253a4a7c03b94c700f102f60cb8011060a4182039c61900e501de22891ef1156119412194a123d1003630c91dd001a01ce0088072808b00448308f1f0066196412792070b8601148ee95ff116a20c409d9611259e1a8c6a685fb1056446a022c04500220934b08404580ee093c90386590022418478f803322361384022894e80ef004409d807700f311448f740778022418412792070b86196478f92db11261cbcb0882f925ea446c8f4807907d1004698f91dd009e01b4006d209032e4af441b87a7099a0f3c0278e271e3e57fc065801101a2465c03b81250192031c079800d02b206a405e812b08064d24a7f4011857e00448cb40d181960f3c78f84cd0021032e830813b1b8d0046016920723ba57fc00889bd22b901de0928a20809f013c98f804f08ba481c78f9061006604ecb088073032e114422d809523de48042179343053e261c0f98d9122361f1c2b08079055901ce0229060809f0c5478f807323de01dc06591dd083a013c90381432236181403c82cb26924182065c46308ca5abc8f4407780a2013c903407380ee115c039920680ef006403b404f8c32032c230903d01a2245402740d1a3ba10e4219900901a652848fa8197048612dc03240cb803201cc03bc43300ba528412180ab011a024c22a802f0186119c06f81ea80e7013c1879076809f57fc8ee8f1f006a4c344168839017647a4027888f062a01cc23183e70a0a134c29191fa80e7) (q (ReplayFast.packedGroup 6 0x393c080909b17cd028e0198075000a00b40558d6701de0cd4052826b00d600d46dc826f0486019403c80a124fe147c05184a1004502ae002833500ea09bc0778c8100760296b08801124fe01e2019c075001e001c019808d06e601d4019808d000e0014077802d001e359c05286e1013e10bc23e80cb18110296002802d1ace01d40198093066a09bc06180ef020240ac0518005051e0a341ac835b0b1a23c41f2843681475bb4064408d800a0cd413780c1018632046c794ef2d2a00841d2883b038d00ce0038005066a01d4137824301de00b4185800f006a16d4032808d0202359c1358bb100660da424193c71daa502c5ce408d800a00b40078d8f0dc207c203ac005005a029439a8005037a0294046802d08b601e403a801f0bde0f9203ac005005a03bc133845b00f2528480d80ff08720294051800f018a079c46580750cc2027a052c00501de029407f8267037a00b400780ab1daa13d4642810100f210dc81480c108ee2f5c04f842f01a23ff43308ffa8157001407780ff04ce00b4007845b087201e4a5080ab013e02b446540ab84ce001407f845b00f210e405580ad83ce1b8c84640ab800a00b4077826708b601e4a50901b0cc619840de80ff0156034c1dc80c107c20294185800f119613c403a818f015a129c2e78339066e4d0c2c4894f156902b623e8c0280eb0014016826708b601e4a5080ef119603fc06980c10032101c0de800f0636037c06c894f00ea58ba055c0c108aa0064049802b016a1d4418d80df059902960528753000a03fc2be80a5015602b41338b7901de155401688f317ae118422182a88157003c0558295001e02ac1088ba281570014046855504ce00b423e80ab085e2d345c886210ab22e34740893112662d9a055c47d0ace159468940a58aaa001401687348147001401681371c921cd2039c66100e5028621c841900690046003800d041a004203ccddd086600d203acd3900ea07fc9f78f2e80eb589c8074035800a003c01a80a280670014016845b01de09ac7ff8d05006608e421780e901a6033a039c00f2156150201ac00501fe0c2c00780351622332c0d887732bd2209c43e847d001e02545be807312924d84b024073801e21cc0398bb9000a03fc6658b1107f233c463f8cee80e7003c588831f2c09015621d840e80a313e44a5945a806b006404a8771006a0154028800501fe2bc45b895ab0616160409880e91999014600280ff2c1100d6002830b006a10bc0dc8ca517ed00d6002808d012602b41858051006a110c452875100aa393c0398dc90272154c061837480e72a9c2878b7e80ab0014016855500e50146002830b2756209c43e8b83000a0c2c9d588270f720e141a58b052b5254f467d403b801e0dca01ac0ad2bb100762918042801349d46d44005812a003c0028009003a027c01a927f00aa13c418c80c6806b00ec00e800903960014028826703aa406401a813311f61c8a028c3d3007700740048005008640c40fd904704ce58d42d494a100764c7c01a84331bba266a01dc2670a5621343a9845b04110076002801d006b00341078006803b0024002801d0fa600d435e803b20d6042201dd01916de1c8c0c9818b02c2028201ad27f00aa00ec03a401d8012001401a801d04ce0144328827b036d01460028009039600d400e81bd077a1d2413394a12dae003c0288e2b1622023421987bb07ba1a1c1234051800a002401a801d037a0ef43a4826729425b5c00785a90b5e0cc45888433263e06da01ac0432c6a2774463827f06f235dc1438220801300142558009006a58d481889dd118e09fc1808379044100d600480050956006400e81bd077a1d1c01a903f03f500d6002900b0956002400e82670382044c76c401d801e40c40ad8ce904fe09ac34294cc8013001425580bd0fa60424135813306560c641808ca116c22f1a002c00f001200140a1801d201602f42e687d32ada1a7200ec00508ba002400281cb001e07a43e983b5000a0f7c9a4805114f21cba002c009000a007401a931f017a1f4c93683df021229e4099843324fe1af46999590806b007425e803500f20f7c57793ef053e152203cc01d01ce12f4106800900f2443401a83d3085e090c228845b020e08243c7855f00c901e600787d302e100d607384bd041a473411c800c803b00140048043003a00d403c8407039a114448a407980860024002801d006a003c04f80bb021e10b40528987235e239c09384512042210c8244035801e027c05d83df15de043c28f884d08664e2c12a8463235e049c2909050803b003c98f83df003a043a002c009001e02f43e9964b000a027c0c88391070e2dda002c009201602f43e9931f07be1b54b25964f001e0da4260804301ce198432e80051169002603c81130012039c01a86611a0500d603c900b263e1b540d481130012039c01a964b0982010c8e6930d0cc61974002c833113e384427c803f03ba0a7c8e78719057246e45af81a1272a0014337867125f9002603c900b263e1b540d481132c961304079803501564734986883303ba030c06092cb113e0a7c8e785990e32135c1648009238d03ce03c900b263e06a400780f30866027c089964b00863c3c11b8edf1b563c4412182670e32064439a80d30092081403240aba0164c7c36a964b098200d410390c5261a20cc44f81dd0186) (ReplayFast.packedGroup 6 0x133426381a1186e3c2a027cecb1e023c3402780f504023aca07ac06d03421334788404f9d963c342ec80af03863c042e083df0cc2080402783d11d6620cc03681dd113e0684248809f053e3c4407a861d0d1d07d610690de810b1d8c3558469010a23449af885f0cb62db2084c1fd18b6042423f848918ba008463041838eee22ba0c0c0bd01bd007e00f80d8817b02f401681810eee0ce4142418180261cd422d81f50026350cb4b8f0903061fbc05382130302040cb0e418183025872109c1830fde07d405380131a865a5c78481dd042608660c08102842734bc1068bd283eb0a5c10989b10b220ac40fa822703ba16e2109c14d03eb0a5c3ef41838eee0b1a005c76d001506060098b3c82fb004c33c4153849e19aa09ec24f2d0503d62e282c8806300c407a40fd8b0a528206dc4b10795033e17e8d2081231fbc3c640858ec6060203ad039019e0b14aff402584fa05f40068423000d004e0098084803b120c03a4013802600b409e80908027004c00e80fc8027004c127801d1ab21734ab696830c7a182c012814308e62052012c0130a76148c06d401f8912027a009c01d049e2f8416680130a4a5a846dc81f480272654009849d0a46007c0168212803f0b3400e8013049e5a8405385750c19007600e852501b5007631d8633005a105a009c24f005a050c0a68013278e1532009c02d003a009422b93c302a6093c0a193c72d06093c0a1802d08665a8c7a3840525ee004c00f826703f5054e1278be1089e172cb3e9514804b054c00b92a10ada093c5f08153004a4ce4250802d05b603f20a9c0db0ada15bc1278be103064cccb41845908a600b429285232bb634cc2a996e50312054c72a8433102a05347a983bc83eb00b416f402588a64fac2b6824f2d0600b400b8025003e088411885cd0e9e03f447b82d683071c2c0aa933305a2153a07ec08501b6060c127828b07da149406d80850306093c145842d03ea0fb45f08143278e11cc24e84530a2603f20fac0db0306093c141828a810b093c04281428307093c0b881f5049e0b9cb41845d01b602440f981e9042e060ca6f821908650246127809085cf093c0f841f5849e07d40b84297849e00b414b42d39b1e05c2168c45329ad01d62428074859b093c0a642c785b20532138c1bf0a8908d615f82c7046a09c41d7958f085d04a61278021015e10e42198d7320121794b6788050136026429e84eb025208d2097c12f0271008601082cd00850086166824f120210e4b62864d00420d0c1a0824f0e6e1934b5a8041005e056c144830908a240f2166c24f12025b1416885248367095c29e40398aee12a201bc039075200da002c005036508b6002822c824b001409242cb800a0b9a0aec00502b90276002809c858f001420542bd800a0af20f2c00503c90afe00284a4857300142f34261800a0982159c005056504be0028a9280330064097412b800a04aa096c0050259045e0028116810b001404240a7800a029a023c005008d03f600280fc852f001414b42b1800a0b4a156c005090d067e002819e8533001420f4271800a09c214ac0050bc10a3e00284ae851700142cf4287800a0e6a142c005203d061e002818682e700140b9428180320b3213fc019109109ee002876084ef00142124275800a2d22036c00500d909ce0028b3484d7001417f4267800a222212fc0052b39094e00c855c849b006414c424980323ca2123c0050515038e00280e2846b00145f542318032376a115c00516b1089e0028b808443006467a40b1803202c210bc005196908460028cd8841f001448d420b800a2c72102c0050a6907f600286b883f7001459041f7800a29da0f9c005151507c60028a5883d7001451541e9800a2c3a0ecc01913d1075600c8e0c839f0014b6641cd800a56120e5c005096907160028248838300146af41bf800a29c20dec00505f506e6002928a836f001428341b1800a318a0a7c019029d06a600c890283230014ade418f800a29a20c5c005150d05c60028a7a82cf00145444161800a18a20adc01911d5054600c88e8829b001413b4143800a09ca0a0c005037d04e60028a14826f001450d4131800a296a093c00514a5044e0028a648213001452a4107800a294207fc00514b903ce0028a08805f006401740e7800a290206fc005149503660028a3481a3001450240cb800a28ea063c005149103160028a368187001451c40c1800a283205dc005149902e60028a3e815b001450f40ab800a2a0a052c0051479028e0028a94814300145304095800a290a049c005142d02360028a0a80f3001450e4075800a28c2039c005140501ae0028a9a80cb001454e403b800a283a019c005146500ae0028a5e801f2864002c0950182030c0028075001e050401983a300565844008807908ce323201ac7f51bb2416a015c03307fa01d41378019000a003c1a08343005a00ac01d8287029a0c6c0f6823b1ae223fc05c402b818600cc1d183fd00ea09bc0608005001e05041a0834329de511401584510142024c22280350d8a059c6e283590476089c1f88410806b119c861403380ea00640029309001f00140168075001e00cc0778007001a083403990628067085c084400f800a00b40558d6700660cd403a826f048603bc185800f014a09ac0358035011a019428780a308a2116c9e182a92c62)))) (q (q (ReplayFast.packedGroup 6 0x12240874065890a0192075c05d01d6018a032c48300c9067e23980568317045c0b881a082ef3b043308ec28043122404f401f8042007a0b9c02105a500160108004821f0084087415d804205720b8c0210571059e010826082c30084159412d804204b208bc021022d029e01080a680c70084031415780420ab20a9c021033d027e010809e829b00840b94145804234c20a1c02104e9050601089728277008411541378042089a00ec021003904d60108216826700841074129804207ca092c02103e104860108f34823300840f54105804207a2080c021037103e601081b681eb00840c540e3804205c2070c02102cd036e01081368143008405040d380422b5a065c021190502ce0108b2281630084571409d80422ab2035c02100d50196010806481230084647407780422ca2034c02115f1017e0108ba280bb0084597405b8042321a02bc0210285014e010814c80a300b4154857524b60f0c8fc8ff31e96496438c8001058a036a027d01b0e3201167008edb039100e62628104806b00e4132402180d200843be8035009e0b6201ac0530efa04ec803833705b1008603480ef00b6008421c824f006a015c1788101008a1e0413482dd00a223cc0e24045827601a402b8101006a0bc4010805b087210641b182f701de1fbc02e826f04b62c2c29e8007001a0834022405d827601a402b8101006a0bc4010805b087210641b187ef0c5e001c13782f702820e8c09d810105e20d8c077824f04b6082c0d881cb11e6055c9d492a680af01a40278343006a016c0778021083204ec17184390fde1c1c5859610809f016c01084390f020b7402f403580d203bc09d805b004210e412783410f0209a416e8c59200e00be46581c4804301a4017810101de04ec27c805b06161fbc127804f080e0084219927f110a01749c5900925ea01dc17082f7057603e40928037053e038c04b823525fe0d8c02686e102660f540068925105a083401a404f805e04ec034804f0f0209a40d58885200e21041b5404f827609bc3278396805f01a401784070042024402b804f053e0ba41a14057805e101c010809100d203bc09d82e30fde40ac07a838106865844383811908fe032a027c02f080e0084048806901de093c80d805b08661964408826f0c9e014c132834300ae013c46580370c061a8c270900e812301a4077824f2036016c97f82e30fde196413481e72c2220444658d4d02c2226c44e80d3106a1f3c01b83d52caa403c160816a805f01a407787ef00be193416e96b507021e041a083430a520a84619928d2c220a2413b8097005d017e03480ef0fde093c0e2805f00fe232a02fc1c5049e584446581a70139016e03487ef049e010402580910252048402d845b08a2023c07a80b1005e09bc0ad80b303da017c21680e080b704d4048812100d204a40258041011e0b8c21b802f01ea0b641378c3907ea016c124877d053a2e5411d8d211cea0a6a09ac091024201a4094804b00821fbc228808f016200bc07a826f013a07b4b08412185c601a413481e70f02054c16e813b0122114400d804b0fde093c22d953b028a05dc0d5826d0d6a06a426c8121026906a684d891f13f505de12788cb02c3093cb1582be828b09a43c0824f066e401cb1588cb057d04a600d8145025206ec22d817682530ba400d834106860a240e340b181625b72048c04102c204ec22d845100d2012c12f81c1057a01ec04882d904e61df40e5409183f604ec03487ef0f020edc0a983a30c96093c1b380910a5e232ca3040f585d20d02070d62b03c9032e13581bd01860dc406540af800e083400640998d2a098c49740698bd201a407081c304de0264057804108a2116c239808f01ea056c0d4825504b604a20d4c2e3060d04a6327804304ca06a40f681ef085a0f6c0ea8c790f7502be0e1826f015e09540348099061a04a40d490311cfe3c5a0d4c24f000613ac0d84129804203d409440e1808614ac0fb81c304de01a404c804301c210cc020808f0f760b7c0a881a904f507de0e188c70132010c3f7824f0ae2008407084330082116c59987bb05c60b2c64582b48387272c034c21303ee070c02187ef00d207f40108200842707ec14c87e7015d080627c823483fb02640e1824f09d50386216927f015d01a60fb826f03fa02bc12a81c3000602643f7824f0402115410480690bba07143af841d01c101a61208069050d080623984eb038907f604c87ef0082114422d813b057a0eca0fbc1fb0132093c0fb41c383f6026412781c303ef1e0413482452015070e07a80211e2e12140fb40f583ee11fc49440db95b6019c089404f9b72023c13f400381ea3c2c0278f0108ba3c3c003871d03863c1478885bf000601b40fe81a11dbe132c4a3823712722d14778852d2b7e3c1a001cf11009e3c0422e8f0f03863c1430080f51e16001c38e8eb309c608e416196bd0342036c6c888931e0e000c94f890b060636ca0fec0f5009e3c0422e873503863c2c78780070e3a01b403f81cd1a6a02642bc81f28387013c2288f0081eb013c22d8f00809f013c0098f0e809f013c07a806d1d662bfc78885c9106e1f3c3c4800681eb0f3c07a404f879e013c0e181a11e023c4426692bd106620c444f92cf000e0b1430b82371e563b7a0e1ceb3038608e400341c383423acc7808dc71e2103d67808f111d46) (ReplayFast.packedGroup 6 0x4e4038892710ea21dc43387b302c606fc05e807900ee002c039802b001e156c1ce86f92aa612e402e40638026002c03981ad02ba018c0568135027201c4034837900ef36140604069802602f48fe80690a4901c60ae813501b60844034d69500ad018e00580730056003c2ad80db0ee204fc37a839113a2322439284ad027100ae01586ff0272004c068800b00e615b40c1819900f24df401d402b801601cc09c8565026a057422193c702a6055438583672dd60fb4044401f8032040c62b400b801605f405680130056006406881a902721a5c2b1856f24cd002e005801f00ab02f4056401f80aa1c3c00f4055801e04e409a85590dea002c0ae80db0ee200ac00c869726be235440e80550126084424789c102f24d72005c02b003201e40058138805700ac029405d81b61dac2868db70d5a1aac09a815d011a024c19983ed18f100ae02b817d01a206a4b5081bb005636a43a2801300f204e4286813502ba5a5471980b7012614941e08bc5001d00ae01696a100f205f406881a9015a0174060837b0056482a02ec21f08aa11cc09a402b8d2204e200fc1a901a1002e34a8069003e01c4031848d0942021403b800b091202ca005c695003e01c4031848d00d212840428077036a1aac0058e070912155c015805c80ef01dc0494085854a24ba03bc6ab0a1a1b6c461887d10ca1c0c26d802b02f6381c056406380e214343b68063010a06d405084890b0238942ab8076810b007c049806300e21b24292806901ca14343b68695064e516446188650e06003c2b7823c80c701c4364801f0a4a004c286869510f221d445f80630912024c3558d83021a02b49308e790315018e00f869501660c9c6c1401f80c602440be801e80e3018c048401f80c6021400f84890139007e09a815d07da045434a850d010a028443c88bf003e026c038806901ca56fc63c80990616246436e85f301d50216038806901ca02b40428877114202c409a815d00c6045403940b181b656fc007809904390216056856300c601cc06d8071091a01a4072850d1e8205e409a815d022a56fc007809926ba4f3410e40718d9201a407280630a1a1a54042809b062201c4461887d014202b403980f128ae0304123813502ba12ec1f684552dc102860da8489017e017204dc08d091202c2042cd6f256e14ac1f6813480d3143434a8085016a026c12388df10f2220442d88bf1052134400f848d014201a405689d5007501a636480bb13aa2b7403486c7023a4adc29584812b922bca05dc05d01762b9a050c09b010a1b2406580a10d92021404d80cb016a091c46f888110522754244806881970a7c056803b03224c9c049409b8d2a1b2404280130a1a026c06d80ad01961494930862101a1032e042809b015a0a7c34a86c91686040c28680cb011a063c07886ad00e2515c06088bd02f620041768279067e0022065c29f0d8e040c09a815d07da025c645409b8d2a143405a81b511be21e445f801f091202c442d84d1091a0a7c5a1810301964adc04d8d6e819712240da80b50d2a02cc193800a81774adc363811d0a56572420a40b5810a158c05680a189120172048c09d091201ca015c13527e600aa042c695053e08645a140638d2a0a7c0ac80ed0931016e83985248057003c2448076803f0c44038401980ae049400c80a1026e4f1ca22969500b60f84065801f0e6636bc069401f8032032c05081b5017a02440908aa3091e018a00cc48902620064399801f017a044a00fc01f005604dc00c8733024a110c04292dd03364f02042c01f0056049422180852dd6049a042c01f005604949e385630176061406c401f824a1bd409b80190e6603cc18f850f10f221d44318867003e015407f84fb1b6204eca08810680ab147c96e96e307da066c246805508e1007e079831f110220a44b881088033122409b876b0d9204c428680b50056155c00f83cf07ba0f6c04281130dea550400c80ff0d56123c46884cf0e3e217433088c30dad0066092813707da0064707824d091a03cc2678251063d02160be81250d9204c409d896110ea219c0a7843b033d007e24481bd003e05f4089401f803e122409880b50056155c2868125026e1b24aa080f3010a0c7c71780ff10f2041c1f6885b29b635ba00fc1c3037a122409880b50056155c0098455003e05f408986211bc9070e0cf8124837b122409880b50056155c09d8961027e06b443b87b3037e058a0a7c13f0aae049409b8e4b0a6e03fc24683ed1ade03cc5659573020d02d624481310a1a049400986c9088602d4230856f0ada044c14a93eb167609c205ac137024a110c05a86530a1a004c36483cf07ba0f6c0a7825303b208842d2813b0aaa123408989612a8221e442d84ce83730f84253418b8cc219746a8406f80de0134264909a828717cc2fe40658486015a020c1fb1faa0a3a008c01101c611440cf401d803a0e44032402783160412008c1b9085a004467681428023014c22e845b085a009c15d805703720ee41db80f9002201046768129072258ac08c825d04b612ec01c4041824a0e346768128804f114422d8041044a383c013944508e21d2412f826f031a34d46d494e3011506e61ed92ca828706dc22d8143041106dea22805682e305c408240a380c6122405141a9815a188406d41a78156188408740f381e6122406940ab8156)) (q (ReplayFast.packedGroup 6 0x95c12c8026803b00fc011801d051e1d440fd8025007200c400880130866118401e84df2b060a0200ec03108e60074028811680630074036812b00621b240128053037603dc08b403188aa04ac036802300620134362403182560144070401d808211542398031003a0382018c0250072016401f851f00a200f200ec0250072010402c80ef0022000c009806d0342101c02e82e509820074416885110660f84077806d0342004401f884700920a7cb0f91cf237219cc06680310929007601280390082016407780110006004c03681a1080e0174172882d007e008c10390c50bd6014c4238049003a431c85e850b2145017601191a3040e42e202cc0110865014607793c500a5010601c801101de01043ab87490caa1ba46cf801308c2020459f812a808300e4008806d007e004c011828f08c20104026d32d0976014a020c03f00460a3c0368d3504c900f60118040807303bc021402580a6008c07186c508e60024996401d84b24b2c03f800903be008c2cb81db0245003601e8039001a0074000931f2522014c00c884703c626c46eb8024803b00343a18039007a014c9e280bd003a57fa006c039001a1064228805708e603d2006c03900a60044009801f001200341758083004d00f601c803b89061214035403982c202f405581a7007a00e40098023000200ea01ec0130046406a01dc019071a4ab201cc1a70026008c76c964e80670b540eb8018801b1b8402684230e9a00348a182332991008e011805300ae007c004802f84ba096c013c05507720edc01a4023804601b4077805300ae097412d802f03760eec0fd823f2546009a017c0ef00864b2c2ca934900ae014c01f931f00461184017816f038100be12d825d034a0a8c07e811d1362378a011c02f263e014c02b825d04b6004c040845500da00fc965812b0046165c0dd843f029500be009802f139a1b82017c05704b6014c22a845100562734019806f09d60ee41db8039066e0bdc2bb81a5010e033c01788f2807349fc2198172806b088c01c801880670c2c021805708aa014c228802b139a01bc017c105030e029c15b402b803e014a011c12b293e014a00fc01f01160064036802301aa49ba011d46b003f36e400d93c501f6015c0b6801b037600f41a681a50086004460e852a801300d40028db9007a06ec00d93c5001205d4292805701aa4a6c6b6834d00fe054442a4005800a4b2c01f81dd0b2a16a400f81fb039a073c0e081f906ce01ec3a8826500ad007e00281dd038e0a3407785a9259616642cb803f006a12ecb508da90e8a015ca1b88f10a7a046c292400580460154016801f097606ec01a802f002200ac19c80a70032015c48f856f01ee398c00280f88057008c29280348047015400f8149005e00d428f802300320cfc48f8061052213fc02b4023803e12ec0dd8057012e023c0a8885503661de41a6400597a6078411c84f315da00640118005054d007e02b81fb041600d400f8055076e0ee4015401f80ae00d4017803b002210cc00f80f908e61154a308ed5041249fc97a85a9066e006402e894e803f00bc01a80110866015c01d8013003e5a542398455088a00cc292877f067217446394033803201441c5838d03a6017c558803300ce05da028c00d03a6321483186610289007e08c81290722584493f85a90aea007c082402f80ae00bc25d845508e6038a017c02f278e00ec239801308aa055c0a68ed50202426a017c03500a207ec20096af007604f480583b7077212cc017806906be130a028d44501c500d601a805102aa052401d807d039e032201ac051029200d40fd87e6806b00ec028814900fa010c0e7825f032a004c02b80350ea2099402c806308ea49fc2d48019083210e40b0810f2d020532031c051032a05240c48193040a01f412f803b006a1d4402b826501c64e8c2d4812c80bb006404f842f28c20abc1c785f31845016619b93a324fe11d4071403580a2055403e805900ae06540a481fb008600d432a8df304be004c2ba846080b30ee402140518086018c034807b00b206340cd820501de097c02e803b1ca2004c5ed82a921360142031c0ef00b2018c4728d1b06c1018e02e806100320854199805903f6082c02b83b7034a047c0318e5106ce1d3c3a8826524fe547a031c059041607ec02e806100320ccc1db81a5023e0ee402b81c70076004c14c82f902d213b408583d7121a15d4154805100c610ac0514063825e05945ad806704723afa028d50500a1018614f891f067e0bcc030405980c6016403f821f00ba0cfc034853d012e056a034c25700ad018e02c805704ae087c29e800100b201fc00d902b012e115422d8151254639940824059843e06ec2d8944f0ea2015c03183330ef213fc1328059045214f413284ef13f9018e02e944f0e8a06ec3a885b101ba00ec02b80b704b60064077813301f204a41c6965880bb1dfc021833900ba06ec03186e7289d018e02b808b03ba0064815825704450176021833901160774105833900321dfc1f14055856a0b7c00c403b8e021dec617402b9ca21c2c0aa902b04ae0d5417a84e90349003e2d480188017018c02e803b0056003c005807312560152031c13900f2017401d80630b05017602e80d080c700ac007800b0ab601ca02ec00b00e600ac007855b01b61dc40d68013027e018c0d4865d0cc2) (q (ReplayFast.packedGroup 5 0xac00481968007000c0168000800700e40218053013e001405e93350076000c0c68021045a11f400680b9003e0042002c00f00760084052809f018e17cc3b8800b045a0cc423e80b9000a001c02081b703720252008c0410a49000e0d88bfd15760cc4001400f8042037c02984f900ba10bc5e788770f66159c0d6800b029a147c053809501d22724a3680c30632003c062400d9dca0062004c29f2685001e05b8056800b195402b4001800a001c0258001005601d2002c005000e004400486c9001a013476085f5013d002601d80078022009c00380bd0362050401f40078022009c0298001015606c4004800706ee2f62008c015003603bc0298001053e247c0088016803f097402b401580020054077802b002f0014b08804902be011410382c51ebd0056000829f0056011c0298011123e0aac0258d5705ee0cdc0bf8023053e096c0d28847013e10bc00a80170be617bc562824b184500460d5825b04ba00c2000c01f00a6009400e815900320ce401d83ab000200ac0178011000a00dc8079611009e01141cc881b106a00a40548e1a805f014c00c833324fe007402840258032014c19c8001004a009c0174025800a006400f805306720ccc000802b002210cc93f805b02e2009474882071ebd00960028f712b5e05c200fc01900a6007c012402f800a05040d88ec0804b0004029833900ae00bc28b805f004900be029800900ae00040174005800a07440298035003e00ca01ac05300ae007c030803d00320ce4199803b00aa01649f7803480c31144239805501f1016604f8141014a2ff40d88abb17921dac0d785110c5900d65d38062800b001401a80d7000a006401ec4f3015d0016029803503a2018416783330672015c00294b1005e0154008845d03a233b40228059009e145c43f803d1846080c3678f4480c300d40088042806b00d402ac01300460744149403580ae015401a801900a60ee4057806100ce0d3c12e895c80cf13cc00c4061806a006405782c100aa0bc4045805983a2016201ac1d100aa00b402b829f059e014c1d583b707720ccc19c803b00c2096c12e800500690156015805480c73fbc0ff81f480b301641068cf680c3074497f816b0f96206444f80372c22406c027804507260d14a588ba9282a051c2c396151a8101560e88054804b00940a6405f886e34841f6816680bb5a8400c404187da010202ccf711f0a07fc7534051836e03e2027c04f2c2100ee203803b0bee00fc026c407004e06c2024c4f31b4d010610d8c78807f394c72b403d8346037a01cc01d00a500c61dc822e804f009402b401d80ae007400980231196015c00e8009003e) (ReplayFast.packedGroup 2 0xa60074009800100a6008404f8003000a037cb14842f000e031c19385f3033a039a003c02103020016010809f0006001400380c6800b014c010806500061dfc00286ef175e002c0538111064a356a002c0050026027c001803b17fa0004003c327028500160298013000600049e2842f071e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35104 : (runProg 6 (evenMask 217) (s35104,get4 s35104 0) p35104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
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
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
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
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h48 h68 h70 h76 h84 h86 h88 h94 h102 h104 h106 h112 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35104 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7170 u116 116),(R u1 Z3 1)⟩,⟨(R u20 Z974 20),Z4726,(R (R Z7727 u94 94) u116 116),(R u20 Z974 20)⟩,⟨Z1814,(R (R Z5390 u86 86) u106 106),Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6456,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3764,Z7267,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1259,Z4866,Z1259,Z1259⟩,⟨(R u40 Z2040 40),(R Z5571 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u113 Z2953 113),Z6696,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4030,(R Z7420 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1388,(R (R Z5014 u76 76) u106 106),Z1388,Z1388⟩,⟨(R u48 Z2247 48),(R Z5773 u106 106),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3154 127),(R Z6819 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4374,(R Z7627 u116 116),(R u15 Z733 15)⟩,⟨Z1512,Z5151,Z1512,Z1512⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6150,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3299 127),Z7063,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3615,Z7190,(R u65 Z26 65)⟩,⟨Z1046,(R Z4752 u86 86),(R Z7756 u116 116),Z1046⟩,⟨Z1833,(R Z5416 u86 86),Z1833,Z1833⟩,⟨Z2768,(R Z6500 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z315 15),Z3823,(R (R Z7291 u116 116) u122 122),(R u15 Z315 15)⟩,⟨Z1289,(R (R Z4905 u76 76) u86 86),Z1289,Z1289⟩,⟨(R Z2133 u106 106),Z5607,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2990,(R Z6742 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z567,(R (R Z4094 u76 76) u106 106),Z7445,Z567⟩,⟨Z1406,(R Z5042 u76 76),Z1406,Z1406⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5841 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3199,(R (R Z6837 u68 68) u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z754 79),Z4458,Z7648,(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5190,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6194,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3415,Z7097,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3661,(R Z7226 u122 122),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z4792 u86 86) u106 106),(R Z7796 u122 122),(R (R Z1102 u6 6) u24 24)⟩,⟨(R Z1896 u38 38),Z5472,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6560 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3861,Z7339,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1305,(R (R Z4946 u76 76) u86 86),Z1305,Z1305⟩,⟨Z2150,Z5671,Z2150,Z2150⟩,⟨(R u127 Z3057 127),(R (R Z6761 u68 68) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4180,(R Z7485 u122 122),(R u15 Z630 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5081 u86 86) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2328,(R Z5970 u68 68),Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R Z6869 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4532,(R Z7679 u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5338 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6248,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,(R Z7119 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3718,(R (R Z7245 u94 94) u116 116),(R u20 Z147 20)⟩,⟨Z1168,Z4823,(R Z7848 u122 122),Z1168⟩,⟨(R (R u102 Z1971 102) u104 104),Z5539,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u40 Z2871 40),Z6654,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3885,Z7360,(R u65 Z452 65)⟩,⟨Z1341,(R (R Z4984 u76 76) u106 106),Z1341,Z1341⟩,⟨Z2218,(R Z5735 u106 106),Z2218,Z2218⟩,⟨Z3097,(R (R Z6782 u68 68) u94 94),Z3097,Z3097⟩⟩,⟨⟨(R Z692 u6 6),(R Z4308 u86 86),(R (R Z7587 u94 94) u122 122),(R Z692 u6 6)⟩,⟨(R Z1494 u94 94),Z5116,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2358,(R (R Z6026 u68 68) u122 122),Z2358,Z2358⟩,⟨(R u127 Z3263 127),Z7038,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z914 u84 84),(R Z4623 u106 106),(R (R Z7696 u94 94) u122 122),(R Z914 u84 84)⟩,⟨Z1765,(R Z5361 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z6348 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,(R Z7142 u116 116),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,Z7175,(R u1 Z7 1)⟩,⟨(R u20 Z984 20),(R Z4737 u76 76),(R (R (R Z7731 u94 94) u116 116) u122 122),(R u20 Z984 20)⟩,⟨(R u40 Z1819 40),(R Z5396 u86 86),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2731 113),Z6472,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,Z7278,(R u65 Z239 65)⟩,⟨Z1264,Z4881,Z1264,Z1264⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5579,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z2961 u122 122),(R (R Z6706 u116 116) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4046,Z7425,(R (R Z511 u76 76) u106 106)⟩,⟨Z1393,(R Z5019 u76 76),Z1393,Z1393⟩,⟨Z2252,Z5787,Z2252,Z2252⟩,⟨(R u127 Z3165 127),(R Z6824 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4398,(R (R Z7631 u116 116) u122 122),(R u79 Z742 79)⟩,⟨Z1516,Z5156,Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z6162,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,(R Z7067 u122 122),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3619,Z7194,(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),Z4758,(R Z7760 u116 116),(R Z1070 u86 86)⟩,⟨(R u40 Z1837 40),(R Z5424 u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2777 u38 38),(R (R Z6522 u94 94) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3829,(R Z7304 u116 116),(R u79 Z331 79)⟩,⟨Z1293,(R (R Z4914 u76 76) u106 106),Z1293,Z1293⟩,⟨Z2138,(R Z5635 u106 106),Z2138,Z2138⟩,⟨(R u63 Z3023 63),(R Z6746 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z581,(R Z4112 u76 76),Z7451,Z581⟩,⟨Z1410,(R Z5048 u76 76),Z1410,Z1410⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5846 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3211,(R Z6842 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z760 15),Z4472,Z7655,(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5316 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6202,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,Z7105,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3689,Z7230,Z88⟩,⟨Z1145,(R Z4797 u86 86),Z7833,Z1145⟩,⟨(R u102 Z1905 102),(R Z5491 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2834 127),(R Z6568 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3868,(R Z7343 u94 94),(R u1 Z411 1)⟩,⟨Z1310,(R (R Z4959 u76 76) u106 106),Z1310,Z1310⟩,⟨Z2154,Z5707,Z2154,Z2154⟩,⟨Z3071,(R Z6766 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z647 79),(R Z4258 u86 86),(R Z7567 u94 94),(R u79 Z647 79)⟩,⟨Z1453,(R Z5086 u86 86),Z1453,Z1453⟩,⟨Z2341,(R Z5990 u68 68),Z2341,Z2341⟩,⟨(R u127 Z3250 127),(R (R Z6873 u68 68) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4544,Z7683,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5342 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z6264,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R Z7124 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3735,Z7251,(R u20 Z160 20)⟩,⟨(R u88 Z1217 88),Z4836,(R (R Z7852 u116 116) u122 122),(R u88 Z1217 88)⟩,⟨Z2015,(R Z5544 u106 106),Z2015,Z2015⟩,⟨(R u88 Z2900 88),Z6668,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z472,(R Z3986 u86 86),(R Z7376 u122 122),Z472⟩,⟨Z1362,(R Z4991 u76 76),Z1362,Z1362⟩,⟨Z2225,Z5750,Z2225,Z2225⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6788 u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z696 u6 6),Z4314,Z7592,(R Z696 u6 6)⟩,⟨Z1499,(R Z5131 u106 106),Z1499,Z1499⟩,⟨Z2367,Z6110,Z2367,Z2367⟩,⟨(R u63 Z3268 63),Z7043,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z935,Z4640,(R (R Z7702 u94 94) u116 116),Z935⟩,⟨Z1788,(R (R Z5366 u86 86) u106 106),Z1788,Z1788⟩,⟨Z2652,Z6416,Z2652,Z2652⟩,⟨Z3536,(R Z7151 u122 122),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7179,(R u1 Z18 1)⟩,⟨(R (R u20 Z992 20) u24 24),(R Z4741 u76 76),(R Z7738 u116 116),(R (R u20 Z992 20) u24 24)⟩,⟨(R u40 Z1825 40),(R (R Z5401 u86 86) u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2739 113),(R Z6481 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3794,Z7283,(R u70 Z284 70)⟩,⟨Z1273,(R Z4886 u106 106),Z1273,Z1273⟩,⟨Z2095,Z5586,Z2095,Z2095⟩,⟨Z2977,(R Z6731 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z519 15),(R Z4062 u76 76),(R Z7434 u94 94),(R u15 Z519 15)⟩,⟨Z1398,(R Z5033 u76 76),Z1398,Z1398⟩,⟨Z2256,(R Z5821 u106 106),Z2256,Z2256⟩,⟨Z3182,(R (R Z6828 u68 68) u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z746 79),Z4416,(R Z7635 u94 94),(R u79 Z746 79)⟩,⟨Z1520,Z5171,Z1520,Z1520⟩,⟨(R u49 Z2519 49),Z6170,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3327,Z7072,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7200,(R u1 Z37 1)⟩,⟨Z1075,Z4765,Z7764,Z1075⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5447 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u102 Z2782 102),(R (R Z6532 u94 94) u122 122),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3842,Z7322,(R u79 Z341 79)⟩,⟨Z1297,(R Z4920 u76 76),Z1297,Z1297⟩,⟨Z2142,Z5655,Z2142,Z2142⟩,⟨(R u63 Z3035 63),(R Z6751 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z588,Z4130,(R Z7460 u122 122),Z588⟩,⟨(R u20 Z1414 20),(R Z5056 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2301,Z5867,Z2301,Z2301⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6846 u68 68),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z764 15),Z4490,(R Z7664 u116 116),(R u15 Z764 15)⟩,⟨Z1629,(R Z5325 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2539 113),Z6218,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3451,Z7110,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3697,Z7236,(R u1 Z100 1)⟩,⟨(R Z1153 u24 24),Z4813,(R Z7839 u122 122),(R Z1153 u24 24)⟩,⟨(R u102 (R u70 Z1957 70) 102),Z5521,(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u127 Z2846 127),(R Z6590 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R (R Z7350 u94 94) u116 116),(R u65 Z434 65)⟩,⟨Z1322,(R Z4971 u76 76),Z1322,Z1322⟩,⟨Z2159,Z5715,Z2159,Z2159⟩,⟨Z3086,(R Z6770 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z658 79),(R Z4274 u86 86),(R Z7578 u94 94),(R u79 Z658 79)⟩,⟨Z1468,Z5103,Z1468,Z1468⟩,⟨Z2345,(R Z5998 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3254 127),(R (R Z6877 u68 68) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z864,Z4558,(R Z7687 u122 122),Z864⟩,⟨(R Z1733 u38 38),(R Z5349 u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2593 u116 116) u122 122),(R Z6282 u116 116),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3500,Z7129,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3745,Z7255,(R u1 Z206 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4849,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5559 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2917 49),Z6674,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z481,Z3998,(R Z7391 u122 122),Z481⟩,⟨Z1369,(R Z5002 u76 76),Z1369,Z1369⟩,⟨Z2237,Z5763,Z2237,Z2237⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6806 u68 68),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u70 Z708 70),Z4328,(R Z7596 u122 122),(R u70 Z708 70)⟩,⟨Z1504,Z5138,Z1504,Z1504⟩,⟨Z2384,(R Z6126 u94 94),Z2384,Z2384⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7050 u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z962,(R Z4652 u106 106),(R (R Z7711 u94 94) u122 122),Z962⟩,⟨Z1798,(R Z5371 u86 86),Z1798,Z1798⟩,⟨Z2664,(R Z6437 u116 116),Z2664,Z2664⟩,⟨Z3542,(R Z7162 u122 122),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R Z7185 u116 116),(R u65 Z22 65)⟩,⟨Z1027,(R Z4746 u76 76),Z7746,Z1027⟩,⟨(R u40 Z1829 40),(R Z5407 u86 86),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2753,(R Z6490 u122 122),Z2753,Z2753⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3814,(R Z7287 u116 116),(R (R u70 Z294 70) u86 86)⟩,⟨Z1285,Z4897,Z1285,Z1285⟩,⟨Z2121,Z5600,Z2121,Z2121⟩,⟨Z2986,(R Z6736 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z555 79),(R Z4080 u76 76),(R Z7440 u94 94),(R u79 Z555 79)⟩,⟨(R u20 Z1402 20),(R (R Z5037 u76 76) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u48 Z2260 48),Z5836,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3195,(R (R Z6833 u68 68) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z750 79),Z4428,(R Z7641 u94 94),(R u79 Z750 79)⟩,⟨Z1526,(R Z5176 u106 106),Z1526,Z1526⟩,⟨(R u113 Z2527 113),Z6184,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3394,Z7080,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,Z7222,(R u1 Z44 1)⟩,⟨Z1094,(R Z4787 u86 86),(R Z7768 u122 122),Z1094⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5465,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u102 Z2793 102),Z6548,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z349,Z3849,Z7333,Z349⟩,⟨Z1301,(R (R Z4941 u76 76) u86 86),Z1301,Z1301⟩,⟨Z2146,Z5662,Z2146,Z2146⟩,⟨(R u127 Z3049 127),(R Z6755 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z618,Z4146,Z7479,Z618⟩,⟨Z1433,(R Z5076 u86 86),Z1433,Z1433⟩,⟨(R Z2318 u47 47),(R Z5962 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3232 63),(R Z6854 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4516,(R Z7675 u116 116),(R u79 Z786 79)⟩,⟨(R u88 Z1650 88),(R Z5330 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2543 49),Z6226,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R Z7115 u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R Z7240 u94 94),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),Z4818,Z7844,(R u88 Z1159 88)⟩,⟨(R u102 Z1967 102),Z5531,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2859,Z6616,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z3880,Z7356,(R u65 Z446 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z4977 u76 76),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2211 u47 47),Z5730,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3093,(R Z6777 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z671,(R Z4290 u86 86),(R Z7583 u94 94),Z671⟩,⟨Z1490,Z5112,Z1490,Z1490⟩,⟨(R u48 Z2351 48),(R Z6016 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3258 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z889,Z4572,(R Z7692 u94 94),Z889⟩,⟨(R Z1737 u38 38),(R Z5353 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2598 49),Z6310,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,(R Z7134 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3760,(R Z7262 u116 116),(R u1 Z213 1)⟩,⟨Z1235,Z4858,Z1235,Z1235⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5566 u106 106),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u49 Z2929 49),(R Z6685 u122 122),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z485,Z4008,(R (R Z7396 u116 116) u122 122),Z485⟩,⟨Z1376,(R Z5009 u76 76),Z1376,Z1376⟩,⟨Z2242,(R Z5768 u106 106),Z2242,Z2242⟩,⟨(R u63 Z3140 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4360,Z7621,(R u15 Z726 15)⟩,⟨Z1508,Z5146,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z7056,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z967 u84 84),(R Z4668 u106 106),(R Z7723 u94 94),(R Z967 u84 84)⟩,⟨Z1809,(R Z5376 u86 86),Z1809,Z1809⟩,⟨Z2668,(R Z6448 u122 122),Z2668,Z2668⟩,⟨Z3559,(R Z7166 u122 122),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R (R Z7171 u116 116) u122 122),(R u1 Z4 1)⟩,⟨(R u20 Z978 20),(R Z4733 u76 76),(R Z7728 u94 94),(R u20 Z978 20)⟩,⟨Z1815,(R Z5391 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6460,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R Z7269 u116 116),(R u65 Z232 65)⟩,⟨Z1260,Z4867,Z1260,Z1260⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5574,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2955 113),(R Z6700 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4038,(R Z7422 u122 122),(R (R Z508 u76 76) u106 106)⟩,⟨Z1389,(R Z5015 u76 76),Z1389,Z1389⟩,⟨(R u48 Z2248 48),Z5777,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3162 127),(R Z6820 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4383,Z7628,(R u15 Z735 15)⟩,⟨Z1513,Z5152,Z1513,Z1513⟩,⟨(R u49 Z2509 49),Z6156,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,Z7064,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R Z7191 u94 94),(R u65 Z27 65)⟩,⟨Z1048,Z4754,Z7757,Z1048⟩,⟨Z1834,(R Z5417 u86 86),Z1834,Z1834⟩,⟨(R Z2774 u38 38),(R Z6514 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3826,Z7295,(R u15 Z318 15)⟩,⟨Z1290,(R Z4909 u76 76),Z1290,Z1290⟩,⟨(R Z2134 u106 106),Z5614,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2991,(R Z6743 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z576,(R (R Z4096 u76 76) u106 106),Z7447,Z576⟩,⟨Z1407,(R Z5044 u76 76),Z1407,Z1407⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5842 u106 106),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3200,(R (R (R Z6838 u68 68) u94 94) u122 122),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z755 79),Z4460,(R Z7649 u116 116),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5191,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),Z6196,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,Z7099,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R Z7227 u94 94),(R u65 Z69 65)⟩,⟨Z1129,(R Z4793 u86 86),(R Z7815 u116 116),Z1129⟩,⟨(R u102 Z1899 102),(R Z5481 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2815 63),Z6562,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3863,(R Z7340 u116 116),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1306,(R (R Z4949 u76 76) u86 86),Z1306,Z1306⟩,⟨Z2151,Z5686,Z2151,Z2151⟩,⟨(R u127 Z3061 127),(R Z6762 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4182,(R Z7486 u116 116),(R u15 Z634 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5082 u86 86),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2338,(R Z5972 u68 68),Z2338,Z2338⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6870 u68 68),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4534,Z7680,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5339 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),(R Z6252 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3465,(R Z7120 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3719,(R Z7246 u94 94),(R u20 Z149 20)⟩,⟨Z1171,Z4824,(R Z7849 u116 116),Z1171⟩,⟨Z1977,Z5540,Z1977,Z1977⟩,⟨(R u40 Z2873 40),(R Z6662 u116 116),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z455,Z3886,(R Z7361 u122 122),Z455⟩,⟨Z1343,(R Z4988 u76 76),Z1343,Z1343⟩,⟨Z2219,(R Z5736 u106 106),Z2219,Z2219⟩,⟨Z3107,(R Z6783 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R Z693 u6 6),(R Z4309 u86 86),Z7588,(R Z693 u6 6)⟩,⟨(R Z1495 u94 94),Z5127,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2360 48),Z6102,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3265 63),Z7040,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z915 u86 86),Z4626,(R Z7697 u94 94),(R Z915 u86 86)⟩,⟨Z1770,(R Z5362 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2635 113),Z6402,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3530,Z7146,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z7176,(R u1 Z8 1)⟩,⟨(R u20 Z985 20),(R Z4738 u76 76),(R (R Z7732 u94 94) u122 122),(R u20 Z985 20)⟩,⟨Z1821,(R (R Z5397 u86 86) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2732 113),Z6474,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3773,Z7279,(R u70 Z275 70)⟩,⟨Z1265,Z4882,Z1265,Z1265⟩,⟨(R u40 (R Z2053 u38 38) 40),Z5580,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z2966,(R (R Z6708 u116 116) u122 122),Z2966,Z2966⟩⟩,⟨⟨Z512,(R Z4050 u76 76),Z7429,Z512⟩,⟨Z1394,(R Z5020 u76 76),Z1394,Z1394⟩,⟨(R u48 Z2253 48),(R Z5817 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3166 127),(R Z6825 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4402,(R Z7632 u122 122),(R u79 Z743 79)⟩,⟨Z1517,(R Z5165 u106 106),Z1517,Z1517⟩,⟨(R u49 Z2515 49),Z6164,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7069,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,Z7197,(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),Z4760,Z7761,(R Z1071 u86 86)⟩,⟨Z1838,Z5429,Z1838,Z1838⟩,⟨(R Z2778 u38 38),(R (R Z6524 u94 94) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3830,Z7305,(R u79 Z334 79)⟩,⟨Z1294,(R Z4915 u76 76),Z1294,Z1294⟩,⟨Z2139,Z5650,Z2139,Z2139⟩,⟨(R u63 Z3024 63),(R (R Z6747 u68 68) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z585,(R Z4116 u76 76),(R Z7452 u122 122),Z585⟩,⟨(R u20 Z1411 20),(R Z5050 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5850 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3217,(R Z6843 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z761 15),Z4476,(R Z7657 u116 116),(R u15 Z761 15)⟩,⟨Z1606,(R Z5317 u86 86),Z1606,Z1606⟩,⟨(R u113 Z2536 113),Z6204,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,(R Z7106 u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3690,Z7233,(R u1 Z89 1)⟩,⟨Z1148,(R Z4798 u86 86),Z7835,Z1148⟩,⟨(R u102 Z1906 102),(R Z5492 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2837 127),Z6580,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R Z7344 u94 94),(R u1 Z414 1)⟩,⟨Z1311,(R Z4966 u76 76),Z1311,Z1311⟩,⟨Z2155,Z5709,Z2155,Z2155⟩,⟨Z3073,(R Z6767 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z648 79),(R Z4262 u86 86),Z7573,(R u79 Z648 79)⟩,⟨Z1454,(R Z5087 u86 86),Z1454,Z1454⟩,⟨Z2342,(R Z5992 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3251 127),(R Z6874 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4548,(R Z7684 u122 122),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5344 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2573 113),Z6272,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,(R (R Z7125 u94 94) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3737,Z7252,(R u20 Z161 20)⟩,⟨(R u88 Z1218 88),Z4838,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2016,Z5545,Z2016,Z2016⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6669 u122 122),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z475,Z3990,(R Z7385 u116 116),Z475⟩,⟨Z1363,(R (R Z4995 u76 76) u106 106),Z1363,Z1363⟩,⟨Z2230,Z5751,Z2230,Z2230⟩,⟨(R Z3120 u122 122),(R (R Z6790 u68 68) u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z697 u6 6),Z4318,Z7593,(R Z697 u6 6)⟩,⟨Z1501,Z5135,Z1501,Z1501⟩,⟨(R Z2373 u38 38),Z6112,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3269 63),Z7045,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z943,Z4642,(R Z7703 u94 94),Z943⟩,⟨Z1789,(R Z5367 u86 86),Z1789,Z1789⟩,⟨(R u20 Z2656 20),Z6428,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3538,Z7158,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7180,(R u65 Z19 65)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4743 u76 76),Z7739,(R (R u20 Z996 20) u24 24)⟩,⟨Z1826,(R (R Z5402 u86 86) u106 106),Z1826,Z1826⟩,⟨(R u113 Z2743 113),(R Z6484 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 (R u70 Z286 70) 102),Z3810,(R Z7284 u116 116),(R u102 (R u70 Z286 70) 102)⟩,⟨Z1274,(R Z4887 u106 106),Z1274,Z1274⟩,⟨Z2104,Z5587,Z2104,Z2104⟩,⟨Z2978,(R Z6732 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z531 15),(R Z4066 u76 76),(R Z7435 u94 94),(R u15 Z531 15)⟩,⟨(R u20 Z1399 20),(R Z5034 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2257,(R Z5822 u106 106),Z2257,Z2257⟩,⟨Z3188,(R (R Z6829 u68 68) u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z747 79),Z4418,(R Z7638 u94 94),(R u79 Z747 79)⟩,⟨Z1522,(R Z5172 u106 106),Z1522,Z1522⟩,⟨(R u49 Z2524 49),Z6172,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z7074,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,Z7215,(R u1 Z38 1)⟩,⟨Z1081,Z4767,(R Z7765 u122 122),Z1081⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5453,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u102 Z2787 102),Z6536,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3845,Z7330,(R u79 Z343 79)⟩,⟨Z1298,(R (R Z4937 u76 76) u86 86),Z1298,Z1298⟩,⟨Z2143,(R Z5656 u106 106),Z2143,Z2143⟩,⟨(R u63 Z3036 63),(R Z6752 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z589,Z4134,(R Z7467 u122 122),Z589⟩,⟨Z1421,(R Z5073 u86 86),Z1421,Z1421⟩,⟨Z2313,Z5868,Z2313,Z2313⟩,⟨(R Z3227 u94 94),(R (R Z6847 u68 68) u122 122),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4502,Z7665,(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1630 u24 24),(R Z5326 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),Z6220,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,Z7112,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3701,(R Z7237 u122 122),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),Z4814,(R Z7840 u116 116),(R Z1154 u24 24)⟩,⟨(R u102 Z1958 102),(R Z5525 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2849 127),Z6596,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3877,(R Z7351 u94 94),(R u65 Z437 65)⟩,⟨Z1328,(R (R Z4972 u76 76) u106 106),Z1328,Z1328⟩,⟨Z2189,Z5716,Z2189,Z2189⟩,⟨Z3087,(R Z6774 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z659 79),(R Z4276 u86 86),(R Z7579 u94 94),(R u79 Z659 79)⟩,⟨Z1469,Z5104,Z1469,Z1469⟩,⟨Z2347,(R Z6000 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u20 Z875 20),Z4560,(R Z7688 u94 94),(R u20 Z875 20)⟩,⟨(R Z1734 u38 38),(R Z5350 u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2594,Z6288,Z2594,Z2594⟩,⟨Z3508,Z7131,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3756,(R Z7256 u122 122),(R u1 Z207 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4851,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),Z5563,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6678 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z482,Z4000,(R Z7392 u116 116),Z482⟩,⟨Z1370,(R Z5004 u76 76),Z1370,Z1370⟩,⟨Z2238,Z5765,Z2238,Z2238⟩,⟨Z3124,(R (R Z6807 u68 68) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u70 Z712 70),Z4332,Z7603,(R u70 Z712 70)⟩,⟨Z1505,Z5140,Z1505,Z1505⟩,⟨(R u102 Z2394 102),(R Z6128 u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3273 63),Z7051,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z964 u84 84),(R Z4661 u106 106),(R Z7718 u94 94),(R Z964 u84 84)⟩,⟨Z1799,(R Z5372 u86 86),Z1799,Z1799⟩,⟨(R u20 Z2665 20),(R Z6440 u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3543,Z7163,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,Z7186,(R u65 Z23 65)⟩,⟨Z1031,(R Z4748 u76 76),(R Z7747 u122 122),Z1031⟩,⟨(R u40 Z1830 40),(R Z5409 u86 86),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2757,(R Z6492 u122 122),Z2757,Z2757⟩⟩,⟨⟨Z300,Z3816,Z7288,Z300⟩,⟨Z1286,Z4901,Z1286,Z1286⟩,⟨Z2122,(R Z5601 u106 106),Z2122,Z2122⟩,⟨Z2987,(R (R Z6737 u68 68) u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z556 79),(R Z4084 u76 76),(R (R Z7441 u94 94) u116 116),(R u79 Z556 79)⟩,⟨(R u20 Z1403 20),(R (R Z5039 u76 76) u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u48 Z2261 48),Z5837,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3196,(R (R Z6834 u68 68) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z751 79),Z4432,(R (R Z7642 u94 94) u122 122),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),Z6186,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3395,(R Z7081 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z7223,(R u1 Z45 1)⟩,⟨(R (R Z1097 u6 6) u24 24),(R Z4788 u86 86),(R Z7788 u116 116),(R (R Z1097 u6 6) u24 24)⟩,⟨Z1871,(R Z5466 u106 106),Z1871,Z1871⟩,⟨(R u102 Z2796 102),Z6556,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z353,Z3854,Z7334,Z353⟩,⟨Z1302,(R (R Z4942 u76 76) u86 86),Z1302,Z1302⟩,⟨Z2147,Z5664,Z2147,Z2147⟩,⟨(R u127 Z3050 127),(R Z6756 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4148,(R Z7480 u116 116),(R u15 Z620 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5077 u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2319 u47 47),(R Z5964 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3233 63),(R (R Z6855 u68 68) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4522,Z7676,(R u79 Z787 79)⟩,⟨(R u88 Z1652 88),(R (R Z5333 u86 86) u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2544 49),(R Z6230 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,Z7116,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R Z7242 u94 94),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),(R Z4819 u106 106),(R Z7845 u122 122),(R u88 Z1161 88)⟩,⟨(R u102 (R u70 Z1968 70) 102),Z5532,(R u102 (R u70 Z1968 70) 102),(R u102 (R u70 Z1968 70) 102)⟩,⟨Z2860,(R Z6618 u116 116),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z447 65),Z3881,Z7357,(R u65 Z447 65)⟩,⟨(R Z1338 u122 122),(R Z4978 u76 76),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2212 u47 47),Z5731,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3094,(R (R Z6778 u68 68) u122 122),Z3094,Z3094⟩⟩,⟨⟨Z677,(R Z4294 u86 86),(R Z7584 u94 94),Z677⟩,⟨Z1491,Z5113,Z1491,Z1491⟩,⟨(R u48 Z2352 48),(R (R Z6018 u68 68) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3259 127),(R (R (R Z6882 u68 68) u116 116) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z910,Z4578,(R Z7693 u94 94),Z910⟩,⟨(R u102 Z1750 102),(R Z5355 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2610 49),Z6330,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,Z7135,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3761,Z7263,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1236,Z4860,Z1236,Z1236⟩,⟨(R u40 Z2037 40),(R Z5567 u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u49 Z2930 49),(R Z6686 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z491,Z4012,(R Z7397 u122 122),Z491⟩,⟨Z1381,(R Z5010 u76 76),Z1381,Z1381⟩,⟨(R u48 Z2243 48),(R Z5769 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3151 127),(R Z6816 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4362,Z7623,(R u15 Z727 15)⟩,⟨Z1509,Z5147,Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6140,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7057 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z969,Z4684,(R (R Z7724 u94 94) u116 116),Z969⟩,⟨Z1811,(R Z5379 u86 86),Z1811,Z1811⟩,⟨Z2700,(R Z6450 u94 94),Z2700,Z2700⟩,⟨Z3560,(R Z7167 u116 116),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,(R Z7172 u122 122),(R u1 Z5 1)⟩,⟨(R u20 Z979 20),(R (R Z4735 u76 76) u86 86),(R (R Z7729 u94 94) u122 122),(R u20 Z979 20)⟩,⟨Z1817,(R Z5394 u86 86),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z6464,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,Z7270,(R u65 Z237 65)⟩,⟨Z1261,(R Z4876 u106 106),Z1261,Z1261⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5575,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2956 113),(R Z6702 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4040,(R Z7423 u94 94),(R (R Z509 u76 76) u106 106)⟩,⟨Z1390,(R Z5016 u76 76),Z1390,Z1390⟩,⟨(R u48 Z2249 48),Z5778,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3163 127),(R Z6821 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4384,(R Z7629 u122 122),(R u15 Z738 15)⟩,⟨Z1514,Z5154,Z1514,Z1514⟩,⟨(R u49 Z2510 49),(R Z6158 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R Z7065 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3617,Z7192,(R u65 Z28 65)⟩,⟨Z1049,Z4756,(R Z7758 u122 122),Z1049⟩,⟨(R u40 Z1835 40),Z5421,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2775,(R Z6520 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u15 Z320 15),Z3827,(R Z7296 u94 94),(R u15 Z320 15)⟩,⟨Z1291,(R Z4910 u76 76),Z1291,Z1291⟩,⟨Z2135,Z5615,Z2135,Z2135⟩,⟨Z3018,(R Z6744 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z579,(R Z4098 u76 76),Z7449,Z579⟩,⟨(R u20 Z1408 20),(R Z5045 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5844 u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3201,(R Z6839 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z757 79),Z4466,Z7650,(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5192,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z6198,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z7103,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,Z7228,(R u65 Z70 65)⟩,⟨Z1141,(R Z4794 u86 86),(R (R Z7816 u116 116) u122 122),Z1141⟩,⟨(R u102 Z1900 102),(R Z5488 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2826 63),Z6564,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z406,Z3864,Z7341,Z406⟩,⟨Z1307,(R (R Z4950 u76 76) u86 86),Z1307,Z1307⟩,⟨Z2152,(R Z5690 u106 106),Z2152,Z2152⟩,⟨(R u127 Z3062 127),(R (R Z6763 u68 68) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4186,(R (R Z7487 u116 116) u122 122),(R u79 Z645 79)⟩,⟨Z1447,(R Z5083 u86 86),Z1447,Z1447⟩,⟨Z2339,(R Z5978 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R (R Z6871 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4536,(R Z7681 u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5340 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z6256,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3467,(R Z7122 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3722,(R (R Z7247 u94 94) u122 122),(R u20 Z155 20)⟩,⟨Z1181,Z4825,(R (R Z7850 u116 116) u122 122),Z1181⟩,⟨(R u40 Z1978 40),Z5541,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2881 u24 24),(R Z6664 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z459,(R Z3976 u76 76),(R Z7367 u116 116),Z459⟩,⟨Z1355,(R Z4989 u76 76),Z1355,Z1355⟩,⟨Z2223,(R Z5737 u106 106),Z2223,Z2223⟩,⟨Z3116,(R Z6784 u68 68),Z3116,Z3116⟩⟩,⟨⟨Z694,(R Z4310 u86 86),Z7589,Z694⟩,⟨(R Z1496 u94 94),Z5128,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 Z2361 48),Z6104,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3266 63),Z7041,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z917,Z4637,(R Z7700 u94 94),Z917⟩,⟨Z1786,(R Z5363 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2636 113),(R Z6408 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3531,(R Z7149 u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z7177 u94 94),(R u1 Z9 1)⟩,⟨(R u20 Z986 20),(R Z4739 u76 76),Z7733,(R u20 Z986 20)⟩,⟨Z1822,(R (R Z5398 u86 86) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2733 113),Z6476,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 (R u70 Z277 70) 102),Z3774,(R Z7280 u116 116),(R u102 (R u70 Z277 70) 102)⟩,⟨Z1267,(R Z4883 u106 106),Z1267,Z1267⟩,⟨Z2083,Z5584,Z2083,Z2083⟩,⟨Z2968,(R Z6710 u122 122),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4058 u76 76) u86 86),(R Z7431 u116 116),(R u15 Z513 15)⟩,⟨(R u20 Z1396 20),(R (R Z5029 u76 76) u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u48 Z2254 48),(R Z5818 u106 106),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3175,(R (R Z6826 u68 68) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z744 79),Z4412,(R Z7633 u94 94),(R u79 Z744 79)⟩,⟨Z1518,Z5167,Z1518,Z1518⟩,⟨(R u49 Z2516 49),(R Z6166 u122 122),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,Z7070,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,Z7198,(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),(R Z4761 u106 106),(R Z7762 u122 122),(R Z1072 u86 86)⟩,⟨Z1846,(R Z5436 u106 106),Z1846,Z1846⟩,⟨(R Z2779 u38 38),(R Z6526 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3831,(R Z7306 u122 122),(R u79 Z335 79)⟩,⟨Z1295,(R Z4918 u76 76),Z1295,Z1295⟩,⟨Z2140,Z5652,Z2140,Z2140⟩,⟨(R u63 Z3025 63),(R Z6748 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z586,(R Z4118 u76 76),(R Z7458 u116 116),Z586⟩,⟨(R u20 Z1412 20),(R Z5054 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2295,(R Z5851 u106 106),Z2295,Z2295⟩,⟨(R Z3224 u122 122),(R Z6844 u68 68),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4482,Z7658,(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1627 u24 24),(R (R Z5320 u86 86) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),Z6210,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,(R Z7107 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3691,Z7234,(R u1 Z91 1)⟩,⟨(R Z1150 u24 24),Z4799,(R Z7836 u122 122),(R Z1150 u24 24)⟩,⟨Z1923,(R Z5493 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z6584,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R Z7345 u94 94),(R u1 Z415 1)⟩,⟨Z1316,(R Z4968 u76 76),Z1316,Z1316⟩,⟨Z2156,(R Z5710 u106 106),Z2156,Z2156⟩,⟨Z3082,(R (R Z6768 u68 68) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z656 79),(R Z4266 u86 86),Z7576,(R u79 Z656 79)⟩,⟨Z1456,Z5094,Z1456,Z1456⟩,⟨Z2343,(R Z5994 u68 68),Z2343,Z2343⟩,⟨(R u127 Z3252 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4550,(R Z7685 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5345 u86 86) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2574 113),Z6276,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3495,(R Z7126 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z163,Z3739,Z7253,Z163⟩,⟨(R u88 Z1228 88),(R Z4842 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2022,Z5548,Z2022,Z2022⟩,⟨Z2912,(R Z6670 u122 122),Z2912,Z2912⟩⟩,⟨⟨Z478,Z3992,(R Z7387 u122 122),Z478⟩,⟨Z1364,(R Z5000 u76 76),Z1364,Z1364⟩,⟨Z2231,Z5752,Z2231,Z2231⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6791 u68 68),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u70 Z702 70),Z4322,(R Z7594 u116 116),(R u70 Z702 70)⟩,⟨Z1502,Z5136,Z1502,Z1502⟩,⟨(R u102 Z2382 102),Z6120,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7047,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z960,(R Z4649 u106 106),(R (R Z7704 u94 94) u122 122),Z960⟩,⟨Z1796,(R Z5368 u86 86),Z1796,Z1796⟩,⟨(R u20 Z2657 20),Z6430,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3539,Z7159,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7183,(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4744 u76 76) u106 106),(R Z7740 u122 122),Z1023⟩,⟨Z1827,(R Z5405 u86 86),Z1827,Z1827⟩,⟨(R u113 Z2744 113),Z6486,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),Z3811,Z7285,(R u102 (R u70 Z288 70) 102)⟩,⟨Z1282,(R Z4888 u106 106),Z1282,Z1282⟩,⟨Z2107,Z5597,Z2107,Z2107⟩,⟨Z2981,(R Z6733 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z550 79),(R Z4070 u76 76),(R Z7436 u94 94),(R u79 Z550 79)⟩,⟨Z1400,(R Z5035 u76 76),Z1400,Z1400⟩,⟨Z2258,Z5831,Z2258,Z2258⟩,⟨Z3192,(R (R Z6830 u68 68) u94 94),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z748 79),Z4422,(R Z7639 u94 94),(R u79 Z748 79)⟩,⟨Z1523,(R Z5173 u106 106),Z1523,Z1523⟩,⟨(R u113 Z2525 113),Z6174,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3385,Z7078,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R Z7216 u94 94),(R u1 Z39 1)⟩,⟨Z1083,(R Z4785 u86 86),(R Z7766 u116 116),Z1083⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5457 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2790,Z6540,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R Z7331 u122 122),(R u79 Z344 79)⟩,⟨Z1299,(R (R Z4938 u76 76) u86 86),Z1299,Z1299⟩,⟨Z2144,Z5660,Z2144,Z2144⟩,⟨(R u63 Z3037 63),(R (R Z6753 u68 68) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z590,Z4138,Z7477,Z590⟩,⟨Z1424,(R Z5074 u86 86),Z1424,Z1424⟩,⟨(R Z2316 u47 47),(R Z5942 u116 116),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6851 u68 68),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4506,Z7673,(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1631 u24 24),(R Z5328 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,(R Z6222 u116 116),Z2541,Z2541⟩,⟨Z3454,Z7113,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R Z7238 u94 94),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),Z4815,(R (R Z7841 u116 116) u122 122),(R u88 Z1156 88)⟩,⟨(R u102 (R u70 Z1959 70) 102),Z5529,(R u102 (R u70 Z1959 70) 102),(R u102 (R u70 Z1959 70) 102)⟩,⟨(R u127 Z2852 127),(R Z6600 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R (R Z7352 u94 94) u122 122),(R u65 Z440 65)⟩,⟨(R Z1335 u94 94),(R Z4973 u76 76),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2204,(R Z5725 u106 106),Z2204,Z2204⟩,⟨Z3091,(R Z6775 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z660 79),(R Z4282 u86 86),(R Z7580 u94 94),(R u79 Z660 79)⟩,⟨Z1470,Z5105,Z1470,Z1470⟩,⟨Z2348,(R Z6010 u68 68),Z2348,Z2348⟩,⟨(R u127 Z3256 127),(R Z6879 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u20 Z876 20),(R Z4564 u106 106),(R Z7689 u94 94),(R u20 Z876 20)⟩,⟨(R Z1735 u38 38),(R Z5351 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2595 49),(R Z6292 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3510,Z7132,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3758,Z7259,(R u1 Z211 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4852 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2028 u104 104),Z5564,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6680 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z483,Z4002,(R Z7394 u122 122),Z483⟩,⟨Z1371,(R (R Z5005 u76 76) u106 106),Z1371,Z1371⟩,⟨Z2240,Z5766,Z2240,Z2240⟩,⟨(R u63 Z3127 63),(R Z6808 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u70 Z715 70),(R Z4342 u106 106),Z7610,(R u70 Z715 70)⟩,⟨Z1506,(R Z5141 u106 106),Z1506,Z1506⟩,⟨(R (R Z2397 u106 106) u112 112),Z6130,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7052 u122 122),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R Z965 u84 84),(R Z4663 u106 106),(R (R Z7720 u94 94) u116 116),(R Z965 u84 84)⟩,⟨Z1800,(R Z5374 u86 86),Z1800,Z1800⟩,⟨(R u20 Z2666 20),Z6441,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3553,(R Z7164 u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7187 u122 122),(R u65 Z24 65)⟩,⟨Z1032,(R Z4749 u76 76),Z7754,Z1032⟩,⟨(R u40 Z1831 40),(R Z5411 u86 86),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2762,(R Z6494 u94 94),Z2762,Z2762⟩⟩,⟨⟨(R u15 Z308 15),Z3817,(R Z7289 u122 122),(R u15 Z308 15)⟩,⟨Z1287,Z4902,Z1287,Z1287⟩,⟨(R Z2130 u106 106),Z5605,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2988,(R Z6738 u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u79 Z557 79),(R Z4090 u76 76),(R Z7442 u94 94),(R u79 Z557 79)⟩,⟨Z1404,(R (R Z5040 u76 76) u106 106),Z1404,Z1404⟩,⟨Z2262,(R Z5838 u106 106),Z2262,Z2262⟩,⟨Z3197,(R (R Z6835 u68 68) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z752 79),Z4438,Z7646,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5184,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6190 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3397,Z7095,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3645,(R Z7224 u116 116),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1098 u24 24),(R Z4789 u86 86),(R Z7794 u116 116),(R Z1098 u24 24)⟩,⟨(R Z1892 u38 38),Z5470,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2801 u86 86),(R Z6557 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u40 Z360 40),Z3858,Z7337,(R u40 Z360 40)⟩,⟨Z1303,(R (R Z4944 u76 76) u86 86),Z1303,Z1303⟩,⟨Z2148,(R Z5665 u106 106),Z2148,Z2148⟩,⟨(R u127 Z3051 127),(R Z6759 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4170,Z7481,(R u15 Z621 15)⟩,⟨(R Z1443 u76 76),(R Z5078 u86 86),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2326,(R Z5966 u68 68),Z2326,Z2326⟩,⟨(R u63 Z3237 63),(R Z6861 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4524,(R Z7677 u122 122),(R u79 Z792 79)⟩,⟨(R Z1655 u94 94),(R Z5334 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2545 49),(R Z6232 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z7117 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R Z7243 u94 94),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z4820,(R Z7846 u116 116),(R u88 Z1162 88)⟩,⟨(R u102 (R u70 Z1969 70) 102),Z5534,(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u40 Z2862 40),(R Z6620 u116 116),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3882,Z7358,(R u65 Z449 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z4980 u76 76),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2214 u47 47),(R Z5732 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3095,(R Z6780 u68 68),Z3095,Z3095⟩⟩,⟨⟨Z678,(R Z4302 u86 86),(R (R Z7585 u94 94) u116 116),Z678⟩,⟨Z1492,Z5114,Z1492,Z1492⟩,⟨Z2354,(R (R Z6020 u68 68) u116 116),Z2354,Z2354⟩,⟨(R u127 Z3260 127),(R (R Z6883 u68 68) u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z4580,(R (R Z7694 u94 94) u116 116),(R (R Z911 u84 84) u86 86)⟩,⟨(R u102 Z1751 102),(R (R Z5356 u86 86) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2632 113),Z6336,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z7136 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3762,(R Z7264 u122 122),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1256,(R Z4861 u106 106),Z1256,Z1256⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5569 u106 106),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u49 Z2932 49),(R Z6688 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z502,Z4018,(R Z7412 u94 94),Z502⟩,⟨Z1382,(R Z5011 u76 76),Z1382,Z1382⟩,⟨Z2245,(R Z5771 u106 106),Z2245,Z2245⟩,⟨(R u127 Z3152 127),(R (R Z6817 u68 68) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4366,Z7625,(R u15 Z731 15)⟩,⟨Z1510,Z5149,Z1510,Z1510⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6146,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3295 127),Z7058,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u20 Z972 20),Z4700,(R Z7725 u94 94),(R u20 Z972 20)⟩,⟨Z1812,(R Z5380 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2701 49),(R Z6452 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3561,Z7168,Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,Z7173,(R u1 Z6 1)⟩,⟨(R u20 Z980 20),(R Z4736 u76 76),(R (R Z7730 u94 94) u116 116),(R u20 Z980 20)⟩,⟨Z1818,(R Z5395 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2727 113),Z6470,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3769,(R Z7271 u122 122),(R u65 Z238 65)⟩,⟨Z1262,Z4880,Z1262,Z1262⟩,⟨(R u40 Z2049 40),Z5578,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2958 113),(R Z6704 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4042,Z7424,(R Z510 u106 106)⟩,⟨Z1392,(R Z5018 u76 76),Z1392,Z1392⟩,⟨Z2251,Z5786,Z2251,Z2251⟩,⟨(R u127 Z3164 127),(R Z6823 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4396 u106 106),(R Z7630 u116 116),(R (R u15 Z741 15) u47 47)⟩,⟨Z1515,Z5155,Z1515,Z1515⟩,⟨(R u49 Z2511 49),(R Z6160 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z7066,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3618,Z7193,(R u65 Z29 65)⟩,⟨Z1063,Z4757,Z7759,Z1063⟩,⟨(R u40 Z1836 40),Z5423,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2776 u38 38),(R (R Z6521 u94 94) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z323,Z3828,Z7298,Z323⟩,⟨Z1292,(R Z4911 u76 76),Z1292,Z1292⟩,⟨Z2137,Z5630,Z2137,Z2137⟩,⟨(R u63 Z3019 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z580,(R Z4100 u76 76),(R Z7450 u116 116),Z580⟩,⟨(R u20 Z1409 20),(R Z5046 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5845 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3203,(R Z6840 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z759 15),Z4470,(R Z7651 u122 122),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5315 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6200,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z7104 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3668,Z7229,(R u65 Z71 65)⟩,⟨Z1142,(R Z4796 u86 86),(R Z7817 u122 122),Z1142⟩,⟨(R u102 Z1901 102),(R Z5489 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2829,(R Z6566 u122 122),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R Z7342 u122 122),(R u1 Z408 1)⟩,⟨Z1308,(R (R Z4951 u76 76) u86 86),Z1308,Z1308⟩,⟨Z2153,(R Z5692 u106 106),Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R Z6764 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4254 u86 86),(R Z7488 u122 122),(R u79 Z646 79)⟩,⟨Z1452,(R Z5085 u86 86),Z1452,Z1452⟩,⟨Z2340,(R (R Z5986 u68 68) u94 94),Z2340,Z2340⟩,⟨(R u127 Z3249 127),(R Z6872 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4542,(R Z7682 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5341 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),Z6260,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3488,(R Z7123 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3733,Z7248,(R u20 Z158 20)⟩,⟨(R u88 Z1216 88),(R Z4831 u106 106),(R Z7851 u122 122),(R u88 Z1216 88)⟩,⟨(R u40 Z1984 40),Z5543,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u88 Z2889 88),Z6666,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z471,Z3978,(R Z7374 u116 116),Z471⟩,⟨Z1356,(R Z4990 u76 76),Z1356,Z1356⟩,⟨Z2224,Z5746,Z2224,Z2224⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6785 u68 68),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4311 u86 86),Z7591,(R Z695 u6 6)⟩,⟨(R Z1497 u94 94),Z5130,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 Z2364 48),Z6108,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7042 u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u20 Z922 20),Z4638,(R Z7701 u94 94),(R u20 Z922 20)⟩,⟨Z1787,(R Z5365 u86 86),Z1787,Z1787⟩,⟨(R Z2645 u116 116),Z6410,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3534,Z7150,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3593,Z7178,(R u1 Z12 1)⟩,⟨(R u20 Z990 20),(R Z4740 u76 76),Z7736,(R u20 Z990 20)⟩,⟨(R u40 Z1824 40),(R (R Z5400 u86 86) u106 106),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2738 113),Z6480,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 (R u70 Z282 70) 102),Z3793,(R Z7282 u122 122),(R u102 (R u70 Z282 70) 102)⟩,⟨Z1268,(R Z4884 u106 106),Z1268,Z1268⟩,⟨Z2084,Z5585,Z2084,Z2084⟩,⟨Z2976,(R Z6712 u122 122),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4060 u76 76) u86 86),Z7432,(R u15 Z518 15)⟩,⟨Z1397,(R Z5030 u76 76),Z1397,Z1397⟩,⟨(R u48 Z2255 48),(R Z5820 u106 106),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3177,(R Z6827 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z745 79),Z4414,(R Z7634 u94 94),(R u79 Z745 79)⟩,⟨Z1519,Z5169,Z1519,Z1519⟩,⟨(R u49 Z2518 49),(R Z6168 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z7071 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,(R Z7199 u116 116),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),Z4763,(R Z7763 u116 116),(R Z1074 u86 86)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5442,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2781,(R Z6528 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z340 79),Z3832,(R Z7321 u94 94),(R u79 Z340 79)⟩,⟨Z1296,(R Z4919 u76 76),Z1296,Z1296⟩,⟨Z2141,Z5653,Z2141,Z2141⟩,⟨(R u63 Z3030 63),(R Z6749 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z587,(R Z4126 u86 86),Z7459,Z587⟩,⟨Z1413,(R Z5055 u76 76),Z1413,Z1413⟩,⟨Z2300,(R Z5852 u106 106),Z2300,Z2300⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z6845 u68 68) u116 116),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4486 u106 106),Z7662,(R u15 Z763 15)⟩,⟨(R Z1628 u24 24),(R Z5321 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2538 113),Z6214,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,Z7108,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3694,(R Z7235 u116 116),(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),(R Z4806 u106 106),(R Z7837 u116 116),(R Z1151 u24 24)⟩,⟨(R u102 Z1956 102),Z5511,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2841 127),Z6588,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R Z7349 u94 94),(R u1 Z426 1)⟩,⟨Z1317,(R Z4969 u76 76),Z1317,Z1317⟩,⟨Z2157,Z5714,Z2157,Z2157⟩,⟨Z3085,(R Z6769 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z657 79),(R Z4270 u86 86),(R Z7577 u122 122),(R u79 Z657 79)⟩,⟨Z1465,(R Z5095 u106 106),Z1465,Z1465⟩,⟨Z2344,(R Z5996 u68 68),Z2344,Z2344⟩,⟨(R u127 Z3253 127),(R Z6876 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4552,(R (R Z7686 u116 116) u122 122),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1712,(R Z5346 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2577 113),Z6280,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3496,(R (R Z7127 u94 94) u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z194,Z3741,(R Z7254 u116 116),Z194⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4848,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2024 u104 104),Z5549,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2914 49),(R Z6672 u122 122),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z480,Z3994,(R Z7389 u116 116),Z480⟩,⟨Z1366,(R Z5001 u76 76),Z1366,Z1366⟩,⟨Z2236,(R Z5761 u106 106),Z2236,Z2236⟩,⟨(R Z3122 u116 116),(R (R Z6792 u68 68) u122 122),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u70 Z706 70),Z4326,Z7595,(R u70 Z706 70)⟩,⟨Z1503,Z5137,Z1503,Z1503⟩,⟨(R u102 Z2383 102),Z6122,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3271 63),Z7049,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z961,(R Z4651 u106 106),(R (R Z7709 u94 94) u116 116),Z961⟩,⟨Z1797,(R Z5370 u86 86),Z1797,Z1797⟩,⟨(R u20 Z2662 20),Z6436,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3540,(R Z7160 u116 116),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,Z7184,(R u65 Z21 65)⟩,⟨Z1025,(R Z4745 u76 76),(R Z7745 u116 116),Z1025⟩,⟨Z1828,(R Z5406 u86 86),Z1828,Z1828⟩,⟨(R u113 Z2745 113),Z6488,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),Z3813,(R Z7286 u122 122),(R u102 (R u70 Z291 70) 102)⟩,⟨Z1283,Z4892,Z1283,Z1283⟩,⟨Z2108,Z5598,Z2108,Z2108⟩,⟨Z2984,(R Z6735 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z551 79),(R Z4074 u76 76),(R Z7439 u94 94),(R u79 Z551 79)⟩,⟨Z1401,(R (R Z5036 u76 76) u106 106),Z1401,Z1401⟩,⟨(R u48 Z2259 48),Z5835,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3194,(R (R Z6831 u68 68) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z749 79),Z4426,(R (R Z7640 u94 94) u116 116),(R u79 Z749 79)⟩,⟨Z1525,(R Z5175 u106 106),Z1525,Z1525⟩,⟨(R u113 Z2526 113),Z6182,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z7079 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,Z7219,(R u1 Z43 1)⟩,⟨Z1085,(R Z4786 u86 86),(R (R Z7767 u116 116) u122 122),Z1085⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5463,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u102 Z2791 102),Z6546,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3848,(R Z7332 u94 94),(R u79 Z346 79)⟩,⟨Z1300,(R (R Z4939 u76 76) u86 86),Z1300,Z1300⟩,⟨Z2145,Z5661,Z2145,Z2145⟩,⟨(R u127 Z3045 127),(R Z6754 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z591,Z4142,(R Z7478 u122 122),Z591⟩,⟨Z1427,(R Z5075 u86 86),Z1427,Z1427⟩,⟨(R Z2317 u47 47),(R Z5960 u68 68),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z6853 u68 68) u116 116),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4510,Z7674,(R u48 (R u15 Z768 15) 48)⟩,⟨(R u88 Z1649 88),(R Z5329 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2542 49),(R Z6224 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3455,Z7114,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R Z7239 u94 94),(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),Z4816,(R Z7842 u122 122),(R u88 Z1158 88)⟩,⟨(R u102 (R u70 Z1960 70) 102),Z5530,(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨Z2855,Z6610,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z441 65),Z3879,Z7354,(R u65 Z441 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z4976 u76 76),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2210 u47 47),Z5729,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3092,(R (R Z6776 u68 68) u116 116),Z3092,Z3092⟩⟩,⟨⟨Z669,(R (R Z4286 u86 86) u106 106),(R Z7582 u94 94),Z669⟩,⟨Z1471,(R Z5108 u106 106),Z1471,Z1471⟩,⟨(R u48 Z2349 48),(R Z6012 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3257 127),(R (R Z6880 u68 68) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u20 Z877 20),Z4568,(R Z7691 u94 94),(R u20 Z877 20)⟩,⟨Z1736,(R Z5352 u86 86),Z1736,Z1736⟩,⟨(R u49 Z2597 49),Z6304,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3515,Z7133,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3759,Z7261,(R u1 Z212 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4857,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2029,Z5565,Z2029,Z2029⟩,⟨(R u49 Z2927 49),Z6682,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z484,Z4006,(R Z7395 u116 116),Z484⟩,⟨Z1375,(R Z5006 u76 76),Z1375,Z1375⟩,⟨Z2241,Z5767,Z2241,Z2241⟩,⟨(R u63 Z3128 63),(R Z6813 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4358,(R Z7620 u116 116),(R Z720 u94 94)⟩,⟨Z1507,Z5145,Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6132,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z7055,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z966 u84 84),(R Z4664 u106 106),(R (R Z7722 u94 94) u122 122),(R Z966 u84 84)⟩,⟨Z1808,(R (R Z5375 u86 86) u106 106),Z1808,Z1808⟩,⟨(R u20 Z2667 20),(R Z6446 u122 122),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3557,Z7165,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7189,(R u65 Z25 65)⟩,⟨Z1038,(R Z4750 u76 76),Z7755,Z1038⟩,⟨Z1832,(R Z5415 u86 86),Z1832,Z1832⟩,⟨Z2766,(R Z6496 u94 94),Z2766,Z2766⟩⟩,⟨⟨(R u15 Z309 15),Z3820,(R Z7290 u116 116),(R u15 Z309 15)⟩,⟨Z1288,Z4903,Z1288,Z1288⟩,⟨(R Z2131 u106 106),Z5606,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2989,(R Z6740 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R Z562 u76 76),(R Z4092 u76 76),(R (R Z7443 u94 94) u122 122),(R Z562 u76 76)⟩,⟨(R u20 Z1405 20),(R (R Z5041 u76 76) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2276,(R Z5840 u106 106),Z2276,Z2276⟩,⟨Z3198,(R (R (R Z6836 u68 68) u94 94) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z753 79),Z4450,Z7647,(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5186,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6192 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R Z7096 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3647,Z7225,(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1100 u6 6) u24 24),(R Z4791 u86 86),(R (R Z7795 u116 116) u122 122),(R (R Z1100 u6 6) u24 24)⟩,⟨(R Z1894 u38 38),Z5471,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,(R Z6558 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3860,Z7338,(R (R Z374 u6 6) u24 24)⟩,⟨Z1304,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1304,Z1304⟩,⟨Z2149,Z5669,Z2149,Z2149⟩,⟨(R u127 Z3056 127),(R Z6760 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4178,Z7484,(R u15 Z622 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5080 u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2327,(R Z5968 u68 68),Z2327,Z2327⟩,⟨(R u63 Z3238 63),(R (R Z6862 u68 68) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4528 u106 106),Z7678,(R (R Z810 u76 76) u112 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5337 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6244,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,(R Z7118 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3716,(R Z7244 u94 94),(R Z139 u68 68)⟩,⟨Z1167,Z4821,(R (R Z7847 u116 116) u122 122),Z1167⟩,⟨(R u102 (R u70 Z1970 70) 102),(R Z5535 u106 106),(R u102 (R u70 Z1970 70) 102),(R u102 (R u70 Z1970 70) 102)⟩,⟨(R u40 Z2865 40),(R Z6628 u122 122),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3883,(R Z7359 u116 116),(R u65 Z450 65)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z4983 u76 76),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2217,(R Z5733 u106 106),Z2217,Z2217⟩,⟨Z3096,(R Z6781 u68 68),Z3096,Z3096⟩⟩,⟨⟨Z690,(R Z4306 u86 86),(R Z7586 u94 94),Z690⟩,⟨Z1493,Z5115,Z1493,Z1493⟩,⟨Z2355,(R Z6022 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3261 127),Z7037,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4584,(R Z7695 u94 94),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1762 u106 106),(R Z5360 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2633 113),(R Z6338 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3527,Z7141,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3763,Z7266,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1257,Z4865,Z1257,Z1257⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5570 u106 106),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u113 Z2952 113),(R Z6692 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4022 u106 106),Z7413,(R Z506 u76 76)⟩,⟨Z1387,(R Z5013 u76 76),Z1387,Z1387⟩,⟨Z2246,(R Z5772 u106 106),Z2246,Z2246⟩,⟨(R u127 Z3153 127),(R (R Z6818 u68 68) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4370,(R Z7626 u122 122),(R u15 Z732 15)⟩,⟨Z1511,(R Z5150 u106 106),Z1511,Z1511⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6148,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u127 Z3297 127),Z7062,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u20 Z973 20),Z4721,(R (R Z7726 u94 94) u122 122),(R u20 Z973 20)⟩,⟨Z1813,(R Z5381 u86 86),Z1813,Z1813⟩,⟨(R u49 Z2705 49),Z6454,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3563,(R Z7169 u122 122),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35104 ok35104)
