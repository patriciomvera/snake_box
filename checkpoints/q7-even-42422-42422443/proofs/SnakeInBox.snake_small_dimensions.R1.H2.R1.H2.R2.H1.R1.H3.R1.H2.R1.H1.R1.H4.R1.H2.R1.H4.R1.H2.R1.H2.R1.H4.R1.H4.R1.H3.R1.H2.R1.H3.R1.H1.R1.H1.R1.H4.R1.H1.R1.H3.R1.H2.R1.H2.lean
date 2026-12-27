import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s26645 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 1269911) (lf 8265105201110486532124) (lf 1269911) (lf 1269911)) (node (lf 13490512009) (lf 122609103093828) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 828752496758816804) (lf 1892455) (lf 1892455))) (node (node (lf 79791760605869319544422404) (lf 878301993364799516) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1053944579064422562) (lf 131953610063926) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750412365) (lf 6567779555349635563528) (lf 53331750412365) (lf 53331750412365)) (node (lf 974963) (lf 846774591044419634) (lf 974963) (lf 974963))) (node (node (lf 1187857) (lf 1080976071694614604) (lf 1187857) (lf 1187857)) (node (lf 846777897163571364) (lf 8265060189303468556360) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118211661586583) (lf 666609715228344332) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007711) (lf 972888576092667978) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107194376) (lf 112155286634520) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570860085) (lf 738671709124853780) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890977997) (lf 7748380189865518874644) (lf 123709890977997) (lf 123709890977997)) (lf 3309863))) (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 15100813469) (lf 16107044904) (lf 15100813469) (lf 15100813469)) (node (lf 120410416439435) (lf 1004421477447696454) (lf 120410416439435) (lf 120410416439435)) (node (lf 1876169) (lf 909817290051633188) (lf 1876169) (lf 1876169))) (node (node (lf 2885902347) (lf 113262784528424) (lf 2885902347) (lf 2885902347)) (node (lf 1433745) (lf 131955220676686) (lf 1433745) (lf 1433745)) (node (lf 53331750363153) (lf 747672312182259720) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 891813886658396216) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 85771570872336) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 8265123241897275113548) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 747674509326467084) (lf 5973286937) (lf 5973286937)) (lf 3187075)) (node (node (lf 14698373275) (lf 981883680853491736) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 945837291984273428) (lf 516143) (lf 516143)) (node (lf 1826911) (lf 7748461254658811691028) (lf 1826911) (lf 1826911)) (lf 3309875))) (node (node (node (lf 4630814725) (lf 3277173) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 1008918473160097832) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458688525) (lf 7248535632) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749317144652) (lf 7453313359374526644262) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797112474035109892) (lf 13691543628) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273753084066) (lf 8265123225404600696878) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970752647314) (lf 828737105475076104) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615675) (lf 909830483788464188) (lf 8389615675) (lf 8389615675))) (node (node (lf 3556974613) (lf 6715425569931664982032) (lf 3556974613) (lf 3556974613)) (node (lf 31339772715033) (lf 8855446081551400173658) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003542139035) (lf 909804095509397516) (lf 138003542139035) (lf 138003542139035)) (lf 3375377)) (node (node (lf 103914386186381) (lf 1008923970718318616) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768226848834) (lf 972867685841567780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1013431976714764448) (lf 909808493958610964) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 11208351879) (lf 11208351879)) (node (lf 1035923583015338118) (lf 112161863598126) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758972044) (lf 7453115184498247565320) (lf 13758972044) (lf 13758972044)) (node (lf 16040943823) (lf 91266713518118) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140973579) (lf 1008905283517022260) (lf 1140973579) (lf 1140973579)) (node (lf 3825639461) (lf 8855446060660679245876) (lf 3825639461) (lf 3825639461)) (node (lf 729109) (lf 891787498379329544) (lf 729109) (lf 729109)) (node (lf 8389500989) (lf 990902974870536260) (lf 8389500989) (lf 8389500989))) (node (node (lf 5838921751) (lf 8265060158517142978576) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 990866691188293640) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369947) (lf 972854492574449676) (lf 8389369947) (lf 8389369947)) (lf 3490077)) (node (node (lf 8117414155484147122316) (lf 117658213859356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646665) (lf 101161445654584) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 747687705345048612) (lf 1892515) (lf 1892515)) (lf 3244363)))) (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 1826967) (lf 8855446047466539712540) (lf 1826967) (lf 1826967)) (node (lf 50033081294923) (lf 115455096930372) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023655) (lf 828752498637864996) (lf 2023655) (lf 2023655))) (node (node (lf 79174032212100) (lf 1008895937198424092) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 112163608428616) (lf 1433647) (lf 1433647)) (node (lf 62127843434569) (lf 7305649318299359805448) (lf 62127843434569) (lf 62127843434569)) (node (lf 7718199347) (lf 97861904138290) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389081661512728588) (lf 1008923975214694486) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 846777897163456660) (lf 8855365006862502707272) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9076798002144061571222) (lf 7969660049559096819724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138689183988937637950) (lf 990902975944425546) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 12482723864) (lf 3959644179) (lf 3959644179)) (node (lf 11658900734477227950108) (lf 1004400583371014164) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 121510733389981) (lf 765693305077186580) (lf 121510733389981) (lf 121510733389981)) (lf 3162411))) (node (node (node (lf 1597587) (lf 3342691) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 900818886352863272) (lf 303139) (lf 303139)) (node (lf 8634004080183119200394) (lf 122609103142986) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 972867685371740196) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 131952334995496) (lf 11476770955) (lf 11476770955)) (node (lf 16107552912) (lf 131955757547606) (lf 16107552912) (lf 16107552912)) (node (lf 101553310987325458780586000) (lf 765686708812726280) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023639) (lf 7969903268128231079992) (lf 2023639) (lf 2023639))) (node (node (lf 12013707411) (lf 9664004112) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 8043744299713359953998) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 801717704855011340) (lf 14564384969) (lf 14564384969)) (lf 3285391)) (node (node (lf 51129237020685) (lf 918834384642424856) (lf 51129237020685) (lf 51129237020685)) (node (lf 12617973920) (lf 1004423673115541524) (lf 12617973920) (lf 12617973920)) (node (lf 778319) (lf 846758098370002964) (lf 778319) (lf 778319)) (lf 3178809))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 125355399856260) (lf 981897974504865832) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 990907373118521426) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 8117396146029278461990) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 14362632278) (lf 112710479093899) (lf 112710479093899)) (node (lf 1482805) (lf 8264979113515059462196) (lf 1482805) (lf 1482805)) (node (lf 729171) (lf 846751502105542664) (lf 729171) (lf 729171)) (node (lf 16980599003) (lf 891816085681651772) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626117) (lf 7600869285471334072336) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405154423310975000) (lf 738665112055087112) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 138003407790235) (lf 990868890010025996) (lf 138003407790235) (lf 138003407790235)) (lf 3490065)) (node (node (lf 103914654638229) (lf 10469310492) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217821735768159698950) (lf 91265841004582) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876647) (lf 990873288056635412) (lf 876647) (lf 876647)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 1335320) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 109963242962996) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 630578721870413832) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040714415) (lf 828755795293700138) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154239499) (lf 1080971125167358006) (lf 3154239499) (lf 3154239499)) (node (lf 4094074901) (lf 8265069186607118663734) (lf 4094074901) (lf 4094074901)) (node (lf 565269) (lf 909801898767892488) (lf 565269) (lf 565269)) (node (lf 16980590812) (lf 120952453726276) (lf 16980590812) (lf 16980590812))) (node (node (lf 14429642887) (lf 8043744265628499492880) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 828739303625916428) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 6789140490831622602772) (lf 68725718605853) (lf 68725718605853)) (lf 3473695)) (node (node (lf 778273) (lf 138548935098396) (lf 778273) (lf 778273)) (node (lf 48933703852103) (lf 1004418177973239864) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 765702101975515172) (lf 1990851) (lf 1990851)) (lf 3359055)))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1138821) (lf 1138821)) (node (lf 2214830105) (lf 12214255656) (lf 2214830105) (lf 2214830105)) (node (lf 99740291179273090748661770) (lf 120952655151172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 891802890871013412) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960827576454) (lf 1335336) (lf 109960827576454) (lf 109960827576454)) (node (lf 11142328850567594819598) (lf 131954818023496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843434513) (lf 738665112927502344) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 7969840217733447778360) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956873) (lf 1080987066810892384) (lf 9731956873) (lf 9731956873)) (node (lf 65424767508531) (lf 8265123239698251857992) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288983) (lf 738667309266403340) (lf 6510288983) (lf 6510288983)) (node (lf 2023663) (lf 990910671452045392) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 14362001432) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 81370236354580) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218653) (lf 7305712375291212873748) (lf 139103322218653) (lf 139103322218653)) (lf 3359023))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 1135006070465789992) (lf 1351843) (lf 1351843)) (node (lf 44535388921925) (lf 990902975072010314) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943787) (lf 6789167522324991524902) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 11678277678) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319406406334308386) (lf 131956428636256) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020456222074355730) (lf 6936804508817045258248) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 990893079265935416) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 927820693310341136) (lf 12013756563) (lf 12013756563)) (node (lf 828762948696850582) (lf 9298140911126400680014) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608357357961290) (lf 7969822179145682452492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3178761)) (node (node (lf 85837127537679366701088780) (lf 1008916274136809496) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 90166329376804) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 891794094777991188) (lf 1827023) (lf 1827023)) (lf 3391803))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 30239724199943) (lf 981902372551442472) (lf 30239724199943) (lf 30239724199943)) (node (lf 59929625468997) (lf 118754504335448) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 91264834371622) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479093893) (lf 16107462768) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538661834773) (lf 7600977391653600460852) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241804309) (lf 846751503984590856) (lf 6241804309) (lf 6241804309)) (node (lf 16846250203) (lf 990895278289190972) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966046916740) (lf 8855247882485865283600) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515701) (lf 891787499385962504) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029609626) (lf 909804095912099852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3408153)) (node (node (lf 103914386137229) (lf 1008892084880736284) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023060679) (lf 93464864260138) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 8117540251321749930004) (lf 1892581) (lf 1892581)) (lf 3260743))) (node (node (node (lf 40133852209157) (lf 117660831105048) (lf 40133852209157) (lf 40133852209157)) (node (lf 1333088032240467976) (lf 119858847760436) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 113813078204559) (lf 6936642379230459625480) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186193) (lf 93465736675370) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 11745239183) (lf 927851487487967304) (lf 11745239183) (lf 11745239183)) (node (lf 103915996995749) (lf 8265042167208377647162) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151126) (lf 74774039101448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980345020) (lf 115455969345604) (lf 16980345020) (lf 16980345020))) (node (node (lf 31337759285257) (lf 9298140877041540218896) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260044443) (lf 909804096918732812) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057741) (lf 738671708118220820) (lf 68725987057741) (lf 68725987057741)) (lf 3195173)) (node (node (lf 188431) (lf 8265042150715703230492) (lf 188431) (lf 188431)) (node (lf 44535120437257) (lf 122608163520572) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 801730898189238308) (lf 1876069) (lf 1876069)) (lf 3178833)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 6509830169) (lf 13825065000) (lf 6509830169) (lf 6509830169)) (node (lf 113813212455051) (lf 909835982755938374) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974503) (lf 990882084149559332) (lf 1974503) (lf 1974503))) (node (node (lf 1812045835) (lf 107214597963816) (lf 1812045835) (lf 1812045835)) (node (lf 11745419407) (lf 123158993305676) (lf 11745419407) (lf 11745419407)) (node (lf 62128917192781) (lf 747672309497905160) (lf 62128917192781) (lf 62128917192781)) (node (lf 1024101) (lf 945857082321043512) (lf 1024101) (lf 1024101))) (node (node (lf 10805715081) (lf 810727101253746704) (lf 10805715081) (lf 10805715081)) (node (lf 30239992635415) (lf 8855365009061525962828) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 6567788564747913576460) (lf 53332287348761) (lf 53332287348761)) (lf 8658067569)) (node (node (lf 12550627475) (lf 16912449560) (lf 12550627475) (lf 12550627475)) (node (lf 16980091037) (lf 909808494965243924) (lf 16980091037) (lf 16980091037)) (node (lf 1135030266232520860) (lf 828743699860488212) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3522863))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 927851479636181032) (lf 1351717) (lf 1351717)) (node (lf 51132458688581) (lf 122609640030288) (lf 51132458688581) (lf 51132458688581)) (node (lf 1126030764498567338) (lf 6936777503711955402790) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 15944059559947) (lf 13087703092) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602945179827) (lf 8264952088618760306734) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605361344659) (lf 828737103596027912) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023609) (lf 8117540271112959230008) (lf 2023609) (lf 2023609))) (node (node (lf 15944596496403) (lf 112159850332176) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107986125593821334) (lf 8855419057754612645974) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003542139091) (lf 7453331359479384997900) (lf 138003542139091) (lf 138003542139091)) (lf 3178765)) (node (node (lf 85837127663781805736230924) (lf 963883575726948376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5167980613) (lf 90165322702884) (lf 5167980613) (lf 5167980613)) (node (lf 106390194929471084095471648) (lf 972858889278619668) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3178813))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 1135030259721961512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344237589254090412032012) (lf 6051162634893771505672) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194347) (lf 891803991053746214) (lf 16175194347) (lf 16175194347))) (node (node (lf 918820095555379338) (lf 878301994975412276) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3557187605) (lf 8265069185507607035956) (lf 3557187605) (lf 3557187605)) (node (lf 6241853509) (lf 945830694041976840) (lf 6241853509) (lf 6241853509)) (node (lf 2072701) (lf 972886377069330500) (lf 2072701) (lf 2072701))) (node (node (lf 1677910035) (lf 7600959357463881646096) (lf 1677910035) (lf 1677910035)) (node (lf 32439015923739) (lf 945830694914506760) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817037) (lf 945832893065330700) (lf 53332555817037) (lf 53332555817037)) (lf 3375389)) (node (node (lf 6936696433977169445004) (lf 102265050841116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7896134315035445444742) (lf 97862910771250) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876131) (lf 747687702660694052) (lf 1876131) (lf 1876131)) (lf 3424585))) (node (node (node (lf 40134926082057) (lf 10940022812) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783047434250) (lf 102266795671606) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998050958) (lf 7748299118475156291592) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723024) (lf 828760192534904882) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 11745222791) (lf 927853686511222860) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447573) (lf 8855446063959214129210) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311441748119) (lf 972852293551194120) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056863) (lf 972886377069412422) (lf 1056863) (lf 1056863))) (node (node (lf 84626873552489231146975240) (lf 918820090991050776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126003273486385306) (lf 1004418175020449804) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6241755165) (lf 6789149498030877360148) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 1319067) (lf 9298077833243826683932) (lf 1319067) (lf 1319067)) (node (lf 12101460473106039095304) (lf 1004421476776607804) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 827461) (lf 8117369123332002562084) (lf 827461) (lf 827461)) (lf 3162451))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 1269903) (lf 8855401011470265925660) (lf 1269903) (lf 1269903)) (node (lf 14564270217) (lf 5369266239) (lf 14564270217) (lf 14564270217)) (node (lf 7986798631) (lf 7748461263454904713252) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605869320014209028) (lf 900827138327379996) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1053937981793255562) (lf 138550679928886) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434573) (lf 6789140484234552836104) (lf 62127843434573) (lf 62127843434573)) (node (lf 942163) (lf 846774591849726002) (lf 942163) (lf 942163))) (node (node (lf 18143082815497) (lf 1008919577168183374) (lf 18143082815497) (lf 18143082815497)) (node (lf 846777897163571348) (lf 8855355999663247949896) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804116066455) (lf 7453151215494289850380) (lf 135804116066455) (lf 135804116066455)) (node (lf 974959) (lf 990902974870585418) (lf 974959) (lf 974959))) (node (node (lf 1269787) (lf 11677319192) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 1004392886789505044) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 7969741118750436147220) (lf 139103322218715) (lf 139103322218715)) (lf 3375401))) (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 1319057) (lf 16912449576) (lf 1319057) (lf 1319057)) (node (lf 129207314768011) (lf 990900776048754758) (lf 129207314768011) (lf 129207314768011)) (node (lf 1974473) (lf 7969903257133114802212) (lf 1974473) (lf 1974473))) (node (node (lf 5033517067) (lf 119857706909736) (lf 5033517067) (lf 5033517067)) (node (lf 1974447) (lf 138552290541646) (lf 1974447) (lf 1974447)) (node (lf 62127843385361) (lf 6789167505832317108232) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986667575) (lf 7969885253729721565240) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 6641530507245635469328) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957911) (lf 9298140910026889052236) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287234073) (lf 747674511205515276) (lf 53332287234073) (lf 53332287234073)) (lf 3219847)) (node (node (lf 8043618171440365453450) (lf 1008905279020367896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548473) (lf 1004418175557320724) (lf 1548473) (lf 1548473)) (node (lf 794719) (lf 7969822183543728963604) (lf 794719) (lf 794719)) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 10773348927598900822020) (lf 1080976068271767592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710733) (lf 14966161488) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314408012) (lf 828753596270444582) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9887797112474236461060) (lf 13691805772) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8929043885775664726162) (lf 7379517383576880857140) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 846751501300236296) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 103359462277180) (lf 8255135803) (lf 8255135803))) (node (node (lf 3557007381) (lf 6862999522521609830416) (lf 3557007381) (lf 3557007381)) (node (lf 31339638497305) (lf 9298167939321234718810) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003407855819) (lf 76971183210508) (lf 138003407855819) (lf 138003407855819)) (lf 3408145)) (node (node (lf 121506572230797) (lf 1080981565829988376) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 1004421475165995044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709958095008) (lf 909808495837659156) (lf 123709958095008) (lf 123709958095008)) (lf 3195205))) (node (node (node (lf 13355835527) (lf 927831143100301328) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981061849222) (lf 131953073193006) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120960038027404) (lf 630578719991365640) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040943791) (lf 6936777505910978658346) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973575) (lf 1008905279020490804) (lf 1140973575) (lf 1140973575)) (node (lf 3825639445) (lf 9298167918430513791028) (lf 3825639445) (lf 3825639445)) (node (lf 761925) (lf 7969885227341442498568) (lf 761925) (lf 761925)) (node (lf 68726792364093) (lf 111057922768964) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 8855355968876922372112) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648923) (lf 74774039224328) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869853) (lf 990868891083964428) (lf 6241869853) (lf 6241869853)) (lf 3522845)) (node (node (lf 8117414157133615890572) (lf 119857237147676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453701) (lf 122607895085112) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 6789167521225479897124) (lf 1990891) (lf 1990891)) (lf 3260747)))) (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (node (lf 1826959) (lf 9298167905236374257692) (lf 1826959) (lf 1826959)) (node (lf 58829174317131) (lf 122609640030276) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892551) (lf 846766894463025188) (lf 1892551) (lf 1892551))) (node (node (lf 900799099506311300) (lf 1008913529384468508) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 25841409253391) (lf 113263120072776) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523123217) (lf 738665111048454152) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880275) (lf 891810588123512882) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512728584) (lf 1008923977362178134) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1499191) (lf 8043744296414825070664) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 666609717912698892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056439) (lf 972892974139195472) (lf 2056439) (lf 2056439))) (node (node (lf 6107127827) (lf 13422362648) (lf 6107127827) (lf 6107127827)) (node (lf 1423205656064065564) (lf 828743701672427540) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 139103053766813) (lf 6789203541226405904404) (lf 139103053766813) (lf 139103053766813)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 918833285130780712) (lf 319523) (lf 319523)) (node (lf 8634058123378647646346) (lf 945866978798223434) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742763) (lf 990882084149657636) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 131954482479144) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 123159932829786) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 6789203534629336137736) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023607) (lf 909828287046959160) (lf 2023607) (lf 2023607))) (node (node (lf 14161191059) (lf 810727101253877776) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 8265105228598277226574) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272265) (lf 828739301813977100) (lf 15101272265) (lf 15101272265)) (lf 3293443)) (node (node (lf 51131384569877) (lf 918844280247222296) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 81371108990996) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 846758099175309332) (lf 1843423) (lf 1843423)) (lf 3211577))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682161262724) (lf 1008919572671741992) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59929625501773) (lf 1004423677276291154) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211051) (lf 828753598149492774) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720901) (lf 14631067738) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579237) (lf 7527172400960118521908) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973368853) (lf 7748479262460251439112) (lf 5973368853) (lf 5973368853)) (node (lf 16980598971) (lf 909830484191166524) (lf 16980598971) (lf 16980598971))) (node (node (lf 810733704834072708) (lf 7896017190651223769104) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639157) (lf 747672311309844488) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675210) (lf 76973062258700) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522833)) (node (node (lf 121506840682645) (lf 810733698323644444) (lf 121506840682645) (lf 121506840682645)) (node (lf 118211393167559) (lf 122606687125542) (lf 118211393167559) (lf 118211393167559)) (node (lf 942183) (lf 81371108868116) (lf 942183) (lf 942183)) (lf 3162439))) (node (node (node (lf 7305658333200028598407) (lf 1597464) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 112162266251316) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 6051198663690790535176) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 7748461266753439596586) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301985295) (lf 1135014320695902262) (lf 5301985295) (lf 5301985295)) (node (lf 3557072917) (lf 8265105215404137693238) (lf 3557072917) (lf 3557072917)) (node (lf 1761367) (lf 945830694042075144) (lf 1761367) (lf 1761367)) (node (lf 16980590780) (lf 7248412740) (lf 16980590780) (lf 16980590780))) (node (node (lf 14429905047) (lf 8265105194513416765456) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393243) (lf 76972189843468) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510321741) (lf 6936714443421567451156) (lf 6510321741) (lf 6510321741)) (lf 3490079)) (node (node (lf 221207) (lf 8264952078723155656732) (lf 221207) (lf 221207)) (node (lf 44535120453641) (lf 1004421476508172344) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 7748398213060121411620) (lf 1990819) (lf 1990819)) (lf 3440975)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (node (lf 2214830097) (lf 12482723880) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233316286277107722) (lf 122610311200836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781959) (lf 909817289648930852) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960827576452) (lf 548904) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745452199) (lf 138551887888456) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 6567788562548890320904) (lf 53331750395977) (lf 53331750395977)) (node (lf 16309182643) (lf 891813885987291192) (lf 16309182643) (lf 16309182643))) (node (node (lf 88520417976457) (lf 1135030262339436640) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339772698647) (lf 8855446071655795523656) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 7453223273088327909388) (lf 5973401673) (lf 5973401673)) (node (lf 2023647) (lf 118754504278096) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 14630469656) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 122605479165972) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053652125) (lf 801722102901522452) (lf 139103053652125) (lf 139103053652125)) (lf 3440943))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 900819985864507432) (lf 1368227) (lf 1368227)) (node (lf 51132727140427) (lf 111057922941002) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846250187) (lf 6936741474914936373286) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 13087653934) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 138553498501216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361377491) (lf 828737102790721544) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 101162318168120) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 98965710602256) (lf 14161240211) (lf 14161240211)) (node (lf 1107986675685277862) (lf 8855446074954330406990) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584825608357357961242) (lf 8117396131735627300876) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211529)) (node (node (lf 85837127663781805736280084) (lf 1080973869248479256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 122606552907812) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 909808493555908628) (lf 1843297) (lf 1843297)) (lf 3440955))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 56628540203047) (lf 1008923970718318632) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458639373) (lf 122610042896472) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960527) (lf 945847186716393510) (lf 7449960527) (lf 7449960527))) (node (node (lf 702640716170477700) (lf 16107724912) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094074931) (lf 7896125296833490157620) (lf 4094074931) (lf 4094074931)) (node (lf 680005) (lf 891787497708224520) (lf 680005) (lf 680005)) (node (lf 16846250171) (lf 103361341423676) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 9297969740255699828752) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 909801897895477256) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 7969903243938975268876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3424537)) (node (node (lf 121506572181645) (lf 95667980976156) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023109831) (lf 122606955561002) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925349) (lf 972858890620960788) (lf 1925349) (lf 1925349)) (lf 3293511))) (node (node (node (lf 22541666230281) (lf 123156241842200) (lf 22541666230281) (lf 22541666230281)) (node (lf 1333096278779019272) (lf 123157382692916) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 131405532717199) (lf 666607516205088776) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200723052) (lf 945849385739747370) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892722831) (lf 963880284506996808) (lf 13892722831) (lf 13892722831)) (node (lf 103915996995733) (lf 7896125300132025040954) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215052822) (lf 7969939270536971042824) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1056891) (lf 990910671452045380) (lf 1056891) (lf 1056891))) (node (node (lf 48932092846101) (lf 8855446040869469945872) (lf 48932092846101) (lf 48932092846101)) (node (lf 846779546229620890) (lf 76971183169548) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555702301) (lf 7748371182666264117268) (lf 53332555702301) (lf 53332555702301)) (lf 3227941)) (node (node (lf 778263) (lf 7896125283639350624284) (lf 778263) (lf 778263)) (node (lf 48933166948361) (lf 103360469008444) (lf 48933166948361) (lf 48933166948361)) (node (lf 893029) (lf 7305712384087305895972) (lf 893029) (lf 893029)) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 6509830161) (lf 14362001448) (lf 6509830161) (lf 6509830161)) (node (lf 129207314784459) (lf 108858027147334) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175128777) (lf 90167201792036) (lf 16175128777) (lf 16175128777))) (node (node (lf 2885787659) (lf 107214866432040) (lf 2885787659) (lf 2885787659)) (node (lf 16040452263) (lf 131955086458956) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395921) (lf 747672310303211528) (lf 53331750395921) (lf 53331750395921)) (node (lf 1024053) (lf 972878680487919672) (lf 1024053) (lf 1024053))) (node (node (lf 720655664502898824) (lf 918813493921251344) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 65424633258023) (lf 8043744298613848326220) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106505241) (lf 6789149493632830849036) (lf 48934106505241) (lf 48934106505241)) (lf 8658067553)) (node (node (lf 14698111123) (lf 900818886352863256) (lf 14698111123) (lf 14698111123)) (node (lf 1135011022429913244) (lf 1004413777510744084) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9298167940976811278492) (lf 7305739396888977145876) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3162419))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 10773132748219717271556) (lf 1008916274136809512) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59928551710789) (lf 118753631862864) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930667) (lf 801731998506172454) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42333143965709) (lf 12215148598) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816485367955) (lf 7527172397661583638574) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970954113218) (lf 7748461248061741924360) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1777849) (lf 972878681830260792) (lf 1777849) (lf 1777849))) (node (node (lf 15944596496389) (lf 113259361976336) (lf 15944596496389) (lf 15944596496389)) (node (lf 1515577) (lf 8855446079352376918102) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 846753701128798220) (lf 121510733439131) (lf 121510733439131)) (lf 3244301)) (node (node (lf 86322065875085) (lf 1008919572671741976) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 90166329475108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106390194929471083827036192) (lf 990873288056537108) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3277117))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 127005875364007) (lf 98967723868206) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849485) (lf 6789032397843495747592) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 909818389563260966) (lf 16175194343) (lf 16175194343))) (node (node (lf 918820095354028164) (lf 963877534721294388) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33538930286629) (lf 8855364995867386429492) (lf 33538930286629) (lf 33538930286629)) (node (lf 761945) (lf 972852292208853000) (lf 761945) (lf 761945)) (node (lf 8389615725) (lf 108858899480644) (lf 8389615725) (lf 8389615725))) (node (node (lf 1677910023) (lf 8265042144118633463824) (lf 1677910023) (lf 1677910023)) (node (lf 67623924949035) (lf 1004418174752014344) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057755) (lf 972854491232206860) (lf 68725987057755) (lf 68725987057755)) (lf 3391773)) (node (node (lf 8117288054694580748428) (lf 109961632350236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486430125394151096454) (lf 122607492431922) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 747687703466000420) (lf 1925351) (lf 1925351)) (lf 3539273))) (node (node (node (lf 79790579942186610048679940) (lf 13087506460) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380117200906) (lf 109963377180726) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998018190) (lf 7969660047360073564168) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200706640) (lf 828760193340211250) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 13892706439) (lf 963882481382768716) (lf 13892706439) (lf 13892706439)) (node (lf 101716973625493) (lf 7600977402648716738632) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 990866692060708872) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056831) (lf 990900775847329862) (lf 1056831) (lf 1056831))) (node (node (lf 84628054144109948558278664) (lf 327704) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1126002723126591642) (lf 990868890211549196) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369885) (lf 6936723450620822208532) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 1319063) (lf 7896134290838605381660) (lf 1319063) (lf 1319063)) (node (lf 12101460473106039078920) (lf 108858027065412) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 827429) (lf 6936804524210208047140) (lf 827429) (lf 827429)) (lf 3277139))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 1826971) (lf 8265123215508996046876) (lf 1826971) (lf 1826971)) (node (lf 118760746303624) (lf 6375997508) (lf 118760746303624) (lf 118760746303624)) (node (lf 6912794663) (lf 7969822192339821985828) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499207) (lf 963877533110681628) (lf 110510650499207) (lf 110510650499207)) (node (lf 1053944578863022218) (lf 112162668904506) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523155985) (lf 6936714436824497684488) (lf 44535523155985) (lf 44535523155985)) (node (lf 942131) (lf 7969840214434912895026) (lf 942131) (lf 942131))) (node (node (lf 44531361882121) (lf 1008919579315667022) (lf 44531361882121) (lf 44531361882121)) (node (lf 828761849185206420) (lf 7896134315027861192776) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571270) (lf 666609716033650700) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 909407) (lf 111057922818122) (lf 909407) (lf 909407))) (node (node (lf 3959660571) (lf 12080021528) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 1004393986301149204) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890977949) (lf 6789167512429386874900) (lf 123709890977949) (lf 123709890977949)) (lf 3424553))) (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 927837185984806952) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478226456770) (lf 108858899685446) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131956832239816) (lf 909817291930681380) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 9597722763) (lf 119859854393384) (lf 9597722763) (lf 9597722763)) (node (lf 16174669969) (lf 119861129461846) (lf 16174669969) (lf 16174669969)) (node (lf 62128917192721) (lf 6936741458422261956616) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023667) (lf 891813888537444408) (lf 2023667) (lf 2023667))) (node (node (lf 10134659219) (lf 7895909104260166680592) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 8855446073854818779212) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509769) (lf 765688907835981836) (lf 123709622509769) (lf 123709622509769)) (lf 3252619)) (node (node (lf 1286173) (lf 1080962874132037656) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 972858889748545556) (lf 1548449) (lf 1548449)) (node (lf 778331) (lf 8117396136133673811988) (lf 778331) (lf 778331)) (lf 3424567))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 98967120789636) (lf 1135019264605519912) (lf 98967120789636) (lf 98967120789636)) (node (lf 51132727140421) (lf 972892974609006674) (lf 51132727140421) (lf 51132727140421)) (node (lf 13429788191944845590604) (lf 7748461264554416341030) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 86321394720907) (lf 13825761358) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061900174174208146) (lf 8264961099116549947444) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6241853523) (lf 7305757404690416893960) (lf 6241853523) (lf 6241853523)) (node (lf 16980599027) (lf 972880879511175228) (lf 16980599027) (lf 16980599027))) (node (node (lf 83417800140907063963435012) (lf 7379508356586416799760) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1405154423445291048) (lf 666607518017028104) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 120410684874907) (lf 945832893065232396) (lf 120410684874907) (lf 120410684874907)) (lf 3440913)) (node (node (lf 121508719730843) (lf 1008926169741606936) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217785703672605851654) (lf 990882084351082532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709958062240) (lf 945837291111841812) (lf 123709958062240) (lf 123709958062240)) (lf 3227973))) (node (node (node (lf 11208417415) (lf 1008895936393117712) (lf 11208417415) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 100067638165556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14765629580) (lf 7969624018563054534664) (lf 14765629580) (lf 14765629580)) (node (lf 16040911055) (lf 6936804527508742930474) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 1008913530995081268) (lf 3154255887) (lf 3154255887)) (node (lf 33538661720085) (lf 8043618185729653817398) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241689621) (lf 909801896888844296) (lf 6241689621) (lf 6241689621)) (node (lf 114852675792889672121417788) (lf 115454224498756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 8265069165716397735952) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393267) (lf 1004384090159480844) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605901) (lf 6125057704176870785044) (lf 68725718605901) (lf 68725718605901)) (lf 3359007)) (node (node (lf 270363) (lf 123155772080156) (lf 270363) (lf 270363)) (node (lf 48933166964805) (lf 909828286174543928) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 6936741473815424745508) (lf 1925315) (lf 1925315)) (lf 3342667)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999887088542466190) (lf 11677319208) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 99740291233317385855918146) (lf 118753631862852) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1892519) (lf 846766895268331556) (lf 1892519) (lf 1892519))) (node (node (lf 900799099506311300) (lf 1135014318951071772) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049810471) (lf 119860189937736) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192783) (lf 7969732104954111623176) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 97863783284786) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512712200) (lf 1008926174237950042) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772796967) (lf 8265105225299742343240) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 6789140486433576091660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056431) (lf 990907372917112912) (lf 2056431) (lf 2056431))) (node (node (lf 6107127819) (lf 13690830872) (lf 6107127819) (lf 6107127819)) (node (lf 12685107381) (lf 1004403881905946644) (lf 12685107381) (lf 12685107381)) (node (lf 139103322218701) (lf 6936777493816350752788) (lf 139103322218701) (lf 139103322218701)) (lf 3309867))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 1008905279020367912) (lf 352291) (lf 352291)) (node (lf 8634058124478159274122) (lf 972888576562495562) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7181262891) (lf 90167201890340) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 138549404860456) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 131956025983066) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 6936777487219280986120) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 945857082321141816) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 900799095143464976) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 9298122896727891165262) (lf 135801968418983) (lf 135801968418983)) (node (lf 123159866687688) (lf 7305739392490930634764) (lf 123159866687688) (lf 123159866687688)) (lf 3318163)) (node (node (lf 51131384569869) (lf 927851479636181016) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 1004400584444756004) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 7969840197942238478356) (lf 1827035) (lf 1827035)) (lf 3277113))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1080977167783411752) (lf 1368103) (lf 1368103)) (node (lf 51132727140365) (lf 115455969452114) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211047) (lf 8117414160427787976742) (lf 7584211047) (lf 7584211047))) (node (node (lf 112709673787525) (lf 15033720928) (lf 112709673787525) (lf 112709673787525)) (node (lf 3825639475) (lf 8265042163909842763828) (lf 3825639475) (lf 3825639475)) (node (lf 6241804357) (lf 7969840191345168711688) (lf 6241804357) (lf 6241804357)) (node (lf 16846315739) (lf 909830486070214716) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 8043591143241168617488) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416639157) (lf 74773166587912) (lf 12416639157) (lf 12416639157)) (node (lf 8191345281055680184474) (lf 891789697402585100) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293461)) (node (node (lf 103914654638221) (lf 918820090991149084) (lf 103914654638221) (lf 103914654638221)) (node (lf 127007486189767) (lf 972868785353195558) (lf 127007486189767) (lf 127007486189767)) (node (lf 942187) (lf 7969939277134040809492) (lf 942187) (lf 942187)) (lf 3211591))) (node (node (node (lf 1122313) (lf 109964249595928) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 113261777895476) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 6124985639985762959368) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 7969822195638356869162) (lf 1974385) (lf 1974385))) (node (node (lf 9731956875) (lf 1008908582051905594) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740197) (lf 8265123229802647207990) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151174) (lf 972852292208951304) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104999932092) (lf 972892974139195460) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 963870385950048390) (lf 9298122862643030704144) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109995) (lf 122604942295052) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389402717) (lf 738671707312914452) (lf 8389402717) (lf 8389402717)) (lf 3522847)) (node (node (lf 221199) (lf 8855247889082935050268) (lf 221199) (lf 221199)) (node (lf 48933166964745) (lf 990893079467360312) (lf 48933166964745) (lf 48933166964745)) (node (lf 1597603) (lf 6789203550022498926628) (lf 1597603) (lf 1597603)) (lf 3457359)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 6509830173) (lf 13422362664) (lf 6509830173) (lf 6509830173)) (node (lf 120410416455883) (lf 7248535620) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 90165322743844) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 1597480) (lf 1138699) (lf 1138699)) (node (lf 11745452175) (lf 113263388508236) (lf 11745452175) (lf 11745452175)) (node (lf 62127843418185) (lf 6789149491433807593480) (lf 62127843418185) (lf 62127843418185)) (node (lf 1126035163082014898) (lf 909828284765208632) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9731940489) (lf 702640708586242064) (lf 9731940489) (lf 9731940489)) (node (lf 65424767508519) (lf 7896134317226884448332) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401625) (lf 738667310071709708) (lf 5973401625) (lf 5973401625)) (node (lf 1958111) (lf 120953527566416) (lf 1958111) (lf 1958111))) (node (node (lf 12550643867) (lf 15033171992) (lf 12550643867) (lf 12550643867)) (node (lf 12685058205) (lf 891794096455729172) (lf 12685058205) (lf 12685058205)) (node (lf 1135030266232520908) (lf 7748434233061047418900) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3457327))) (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 927841584031383592) (lf 1400995) (lf 1400995)) (node (lf 59928820162635) (lf 122609103372362) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250155) (lf 765703201487142950) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 12080930868) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 138554572243056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410953375891) (lf 7305739390291907379208) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 7969939296925250109496) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 100065222246416) (lf 14161436819) (lf 14161436819)) (node (lf 1107986675685277846) (lf 9298167932724164952142) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584825608357357895706) (lf 828739304498331660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293449)) (node (node (lf 85837127663781805736280076) (lf 963882476215304216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 891802892548751396) (lf 1663171) (lf 1663171)) (node (lf 106389051217826615441096736) (lf 81369229721620) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3506491))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 56628540137479) (lf 1008926169741606952) (lf 56628540137479) (lf 56628540137479)) (node (lf 59928551661581) (lf 120953527591004) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 972868784883269670) (lf 7449927727) (lf 7449927727))) (node (node (lf 7526974222789667537028) (lf 16912769148) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 29140480991253) (lf 8265060178308352278580) (lf 29140480991253) (lf 29140480991253)) (node (lf 5570600981) (lf 909801896486141960) (lf 5570600981) (lf 5570600981)) (node (lf 16846119099) (lf 108857020432452) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966516703364) (lf 8264979093723850162192) (lf 98966516703364) (lf 98966516703364)) (node (lf 33539064487979) (lf 74773166686216) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 8117477196528920117260) (lf 1810525) (lf 1810525)) (lf 3473689)) (node (node (lf 121508719730837) (lf 98966515908636) (lf 121508719730837) (lf 121508719730837)) (node (lf 118211393151111) (lf 93464864358442) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990885) (lf 6789149506826970382372) (lf 1990885) (lf 1990885)) (lf 3342663))) (node (node (node (lf 40133852274697) (lf 123158389325848) (lf 40133852274697) (lf 40133852274697)) (node (lf 58827831894059) (lf 131953475846196) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 7305577260705321746440) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792662171728) (lf 93465736773674) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11745222795) (lf 1008916278633300040) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 8265069188806141919290) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 8117513223126915891208) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056887) (lf 118754504278084) (lf 1056887) (lf 1056887))) (node (node (lf 31338296188937) (lf 85764591550488) (lf 31338296188937) (lf 31338296188937)) (node (lf 1126003273486450858) (lf 76972189941772) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725987057693) (lf 7969732111551181389844) (lf 68725987057693) (lf 68725987057693)) (lf 3260709)) (node (node (lf 778255) (lf 8043699236229295472668) (lf 778255) (lf 778255)) (node (lf 48933703852041) (lf 945859282216828988) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693637) (lf 801730898994544676) (lf 7315693637) (lf 7315693637)) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 10805813393) (lf 14630469672) (lf 10805813393) (lf 10805813393)) (node (lf 129206375243915) (lf 945864779774967878) (lf 129206375243915) (lf 129206375243915)) (node (lf 1892553) (lf 891802891542118436) (lf 1892553) (lf 1892553))) (node (node (lf 5033271307) (lf 112161125400616) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 138552156323916) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418129) (lf 7969741112153366380552) (lf 62127843418129) (lf 62127843418129)) (node (lf 1675407238753976372) (lf 990893079265837112) (lf 1675407238753976372) (lf 1675407238753976372))) (node (node (lf 1204243) (lf 963849490866044944) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8265105227498765598796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288969) (lf 6936723446222775697420) (lf 6510288969) (lf 6510288969)) (lf 8657969249)) (node (node (lf 12550627467) (lf 918833285130780696) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 81369229680660) (lf 516155) (lf 516155)) (node (lf 1135028616763637916) (lf 7453313349478921994260) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3227955))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599102173218) (lf 1080973869248479272) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 42336231399437) (lf 122610042732624) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 801732000385220646) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797105876965343236) (lf 12483584058) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 133603213615283) (lf 8265069182209072152622) (lf 133603213615283) (lf 133603213615283)) (node (lf 981902380672499858) (lf 7969822176946659196936) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16510550200) (lf 990893080339775544) (lf 16510550200) (lf 16510550200))) (node (node (lf 29139004497941) (lf 123154966773776) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813353) (lf 9298167937122211463254) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139083) (lf 846753703007846412) (lf 138003542139083) (lf 138003542139083)) (lf 3293453)) (node (node (lf 103914386186389) (lf 1080977167783411736) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 945846088077295652) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 81371108769812) (lf 123709890961569) (lf 123709890961569)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 878287698908119056) (lf 11208302727) (lf 11208302727)) (node (lf 819750800901554310) (lf 100067235512366) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14765629642) (lf 6936606350433440595976) (lf 14765629642) (lf 14765629642)) (node (lf 16175194319) (lf 945847186716491814) (lf 16175194319) (lf 16175194319))) (node (node (lf 918820095555379332) (lf 981891933230809140) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4094107701) (lf 8265105214304626065460) (lf 4094107701) (lf 4094107701)) (node (lf 729157) (lf 990866690986770440) (lf 729157) (lf 729157)) (node (lf 8658067565) (lf 111056043720772) (lf 8658067565) (lf 8658067565))) (node (node (lf 3691192343) (lf 8855337954478412857360) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 972852292678778888) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 990868890010124300) (lf 53332555816989) (lf 53332555816989)) (lf 3440925)) (node (node (lf 8117414157133615939732) (lf 112160655638556) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8486466154191170060422) (lf 97862910869554) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 7969741127546529169444) (lf 1990887) (lf 1990887)) (lf 3162443))) (node (node (node (lf 79791760533807327459983364) (lf 878297595318222876) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167055019) (lf 112162400469046) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 8117233999950018412552) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974511) (lf 7969822200036403380274) (lf 1974511) (lf 1974511))) (node (node (lf 13892968591) (lf 1008918477656555596) (lf 13892968591) (lf 13892968591)) (node (lf 103915996881045) (lf 7896125307828606435400) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 6789068428839538032652) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007735) (lf 108858899562566) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210772) (lf 98959536488472) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 76973062479884) (lf 1548349) (lf 1548349)) (node (lf 68725718491165) (lf 747678906567671828) (lf 68725718491165) (lf 68725718491165)) (lf 3211559)) (node (node (lf 1319055) (lf 8265069172313467502620) (lf 1319055) (lf 1319055)) (node (lf 14564270279) (lf 122608834625604) (lf 14564270279) (lf 14564270279)) (node (lf 6778560549) (lf 828752495953510436) (lf 6778560549) (lf 6778560549)) (lf 3342675))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 1237135) (lf 9298140883638609985564) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 14965932100) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 8117396144929766834212) (lf 1958119) (lf 1958119))) (node (node (lf 110510650499205) (lf 981891931620196380) (lf 110510650499205) (lf 110510650499205)) (node (lf 8633913991695749628042) (lf 131953878499386) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 738665110243147784) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255332403) (lf 846774593728774194) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035389073414974177288) (lf 1080977173353726030) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 846776247694688404) (lf 8265069196502723313736) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8191327264458147414166) (lf 7748299120674179547148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 909375) (lf 7969939306820854759498) (lf 909375) (lf 909375))) (node (node (lf 6107144219) (lf 12214255640) (lf 6107144219) (lf 6107144219)) (node (lf 1423205656064114740) (lf 1004396185324437524) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 139103053766861) (lf 6936741465019331723284) (lf 139103053766861) (lf 139103053766861)) (lf 3457321))) (node (node (node (lf 1335443) (lf 3195235) (lf 1335443) (lf 1335443)) (node (lf 1843361) (lf 837768490630152232) (lf 1843361) (lf 1843361)) (node (lf 8043708269824413548682) (lf 111057050402890) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1925227) (lf 945846087204864036) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 123158389325864) (lf 10403029131) (lf 10403029131)) (node (lf 1974417) (lf 123159664394326) (lf 1974417) (lf 1974417)) (node (lf 101553901350691461298487368) (lf 765686708007419912) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2023655) (lf 909828285167910968) (lf 2023655) (lf 2023655))) (node (node (lf 10403094675) (lf 8264843985735028801552) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 9298167931624653324364) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 6936777489418304241676) (lf 15101272279) (lf 15101272279)) (lf 3260675)) (node (node (lf 33537050976269) (lf 900819985864507416) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515681) (lf 990873288258060308) (lf 1515681) (lf 1515681)) (node (lf 778327) (lf 828743702544842772) (lf 778327) (lf 778327)) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 125356406513826) (lf 963883575726948392) (lf 125356406513826) (lf 125356406513826)) (node (lf 59928820162629) (lf 1004421478253002834) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429788193594314358860) (lf 7969822193439333613606) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 112709673787531) (lf 13826023502) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929061901273685835922) (lf 8855256909476329340980) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973368901) (lf 7453331357280361742344) (lf 5973368901) (lf 5973368901)) (node (lf 16980599019) (lf 103361341325372) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626131) (lf 7527082309176361648144) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511025036863824265240) (lf 1004384089891045384) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 138003407855771) (lf 972854491232108556) (lf 138003407855771) (lf 138003407855771)) (lf 3457297)) (node (node (lf 88521223348365) (lf 1080987063388209176) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 90167202013220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 972858889278717972) (lf 876645) (lf 876645)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 107212852920344) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174565) (lf 102266661453876) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 8117197971152999383048) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 828755794488393770) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 1135014320561684532) (lf 5301739535) (lf 5301739535)) (node (lf 4094074917) (lf 7527172402059630149686) (lf 4094074917) (lf 4094074917)) (node (lf 761877) (lf 7969903241739952013320) (lf 761877) (lf 761877)) (node (lf 139105067049149) (lf 118753162035268) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282159239) (lf 8855364976076177129488) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 738667311078342668) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398229021) (lf 6567779561946705330196) (lf 51133398229021) (lf 51133398229021)) (lf 3408159)) (node (node (lf 270351) (lf 131951865233436) (lf 270351) (lf 270351)) (node (lf 40136939708425) (lf 945857083193573432) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 765702101170208804) (lf 1925283) (lf 1925283)) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 1318945) (lf 12080021544) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 122610042732612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911047) (lf 7969840206738331500580) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960357789828) (lf 327715) (lf 109960357789828) (lf 109960357789828)) (node (lf 11142328850567594852366) (lf 123158724870216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750412305) (lf 8117306057544056471560) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 846777890384609336) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 1008926176385433690) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796951) (lf 9298122893429356281928) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 6936714439023520940044) (lf 1777753) (lf 1777753)) (node (lf 2056415) (lf 115455969345616) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 13825064984) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 846758100181942292) (lf 12685107357) (lf 12685107357)) (node (lf 123709890863261) (lf 801722102096216084) (lf 123709890863261) (lf 123709890863261)) (lf 3326251))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 1080962874132037672) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 1004421477716131914) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 8117513238520078680100) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 138551552344104) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 138553095848026) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6107619411) (lf 801715505831755784) (lf 6107619411) (lf 6107619411)) (node (lf 16577880247) (lf 972878680488017976) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 918813493921382416) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 8265123242996786741326) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 828739302619283468) (lf 1794139) (lf 1794139)) (lf 3326211)) (node (node (lf 85835946946058649289785356) (lf 963880277192015896) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 1004403882979688484) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 846758101054357524) (lf 1827031) (lf 1827031)) (lf 3359035))) (node (node (node (lf 738671712145571973) (lf 3416479) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 30239724216359) (lf 1135020364117164072) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162573) (lf 990910671653404760) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211023) (lf 846767996659007526) (lf 7584211023) (lf 7584211023))) (node (node (lf 112710479126669) (lf 15033983072) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661834789) (lf 8855337974269622157364) (lf 33538661834789) (lf 33538661834789)) (node (lf 761939) (lf 8117414143935113560072) (lf 761939) (lf 761939)) (node (lf 16846315707) (lf 972880879511273532) (lf 16846315707) (lf 16846315707))) (node (node (lf 98966516703378) (lf 8264952072126085890064) (lf 98966516703378) (lf 98966516703378)) (node (lf 1515703) (lf 122604673859592) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029675162) (lf 7748524300655548481548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375385)) (node (node (lf 121508719763613) (lf 927827290380107804) (lf 121508719763613) (lf 121508719763613)) (node (lf 113812943986823) (lf 91266713640998) (lf 113812943986823) (lf 113812943986823)) (node (lf 106994141370981130044981282) (lf 8117513229723985657876) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227975))) (node (node (node (lf 22541129293831) (lf 117658683621400) (lf 22541129293831) (lf 22541129293831)) (node (lf 1333096278779019300) (lf 117659824472116) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 131405532717255) (lf 6789068426640514777096) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946257) (lf 93463857627178) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956871) (lf 918844288233209928) (lf 9731956871) (lf 9731956871)) (node (lf 101716973740181) (lf 7527172404258653405242) (lf 101716973740181) (lf 101716973740181)) (node (lf 103366625961301253300994070) (lf 990866690986868744) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104999932092) (lf 990907372917112900) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 31337759301641) (lf 8265123208911926280208) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109979) (lf 891789698409218060) (lf 138001260109979) (lf 138001260109979)) (node (lf 6510321693) (lf 7305649324896429572116) (lf 6510321693) (lf 6510321693)) (lf 3178789)) (node (node (lf 778267) (lf 7896107269240841109532) (lf 778267) (lf 778267)) (node (lf 48933703852101) (lf 103360468910140) (lf 48933703852101) (lf 48933703852101)) (node (lf 8929278100447367282850) (lf 6936777502612443775012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539279)))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 1597573) (lf 1597573)) (node (lf 2214797329) (lf 13690830888) (lf 2214797329) (lf 2214797329)) (node (lf 129206509478091) (lf 14966161476) (lf 129206509478091) (lf 129206509478091)) (node (lf 15503777959) (lf 945846087204765732) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 107214463729704) (lf 1006739467) (lf 1006739467)) (node (lf 16040452267) (lf 119860458373196) (lf 16040452267) (lf 16040452267)) (node (lf 44535388905489) (lf 6936723444023752441864) (lf 44535388905489) (lf 44535388905489)) (node (lf 1024115) (lf 101160439021624) (lf 1024115) (lf 1024115))) (node (node (lf 10805715085) (lf 9663873040) (lf 10805715085) (lf 10805715085)) (node (lf 65424767508503) (lf 8265069198701746569292) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348809) (lf 738667311950757900) (lf 53332287348809) (lf 53332287348809)) (node (lf 137455464202462) (lf 8117540285406610391122) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 14698127515) (lf 16107044888) (lf 14698127515) (lf 14698127515)) (node (lf 16980091061) (lf 1004411578487455764) (lf 16980091061) (lf 16980091061)) (node (lf 1008927827197264028) (lf 6936804515414115024916) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3506479))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 918844280247222312) (lf 1466531) (lf 1466531)) (node (lf 44535388921869) (lf 115455096930384) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772246187) (lf 6789203551122010554406) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 12080144436) (lf 1155085) (lf 1155085)) (node (lf 102816619602099) (lf 7527082325669036064814) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605092909203) (lf 7453313342881852227592) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023641) (lf 8117513249515194957880) (lf 2023641) (lf 2023641))) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (node (lf 1107986675685179542) (lf 8265123247394833252438) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733439179) (lf 846753700323491852) (lf 121510733439179) (lf 121510733439179)) (lf 3326217)) (node (node (lf 85837127663780156267462668) (lf 1008918473160097816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 909817291058266148) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095537184) (lf 945837291111743508) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 1080987063388209192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625468941) (lf 5460866824533992112136) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 91266713419814) (lf 7449731119) (lf 7449731119))) (node (node (lf 918813498284261508) (lf 16913031292) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187621) (lf 8855355988668131672116) (lf 3557187621) (lf 3557187621)) (node (lf 679957) (lf 74772159954952) (lf 679957) (lf 679957)) (node (lf 9298289549712696230074) (lf 945864778902454340) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 7527172381168909221904) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 122604673957896) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321755) (lf 909804097791148044) (lf 6510321755) (lf 6510321755)) (lf 3522841)) (node (node (lf 121508719730829) (lf 100066027552796) (lf 121508719730829) (lf 121508719730829)) (node (lf 8486466157489772093634) (lf 93465736896554) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1876163) (lf 6936723459416915230756) (lf 1876163) (lf 1876163)) (lf 3375433))) (node (node (node (lf 40134926016521) (lf 107212853018652) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736881380318601250) (lf 138550545711156) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 999912930287337614) (lf 666607517010395144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242064) (lf 6936804531906789441586) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892706443) (lf 1008916280780783688) (lf 13892706443) (lf 13892706443)) (node (lf 103916265447589) (lf 8265105217603160948794) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415315) (lf 8117540244724680163336) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056879) (lf 120953527566404) (lf 1056879) (lf 1056879))) (node (node (lf 48932092846089) (lf 10469212184) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126003273486450842) (lf 945832893937762316) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8389369933) (lf 8117306064141126238228) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 86441664369572614215221262) (lf 8265060165114212745244) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99135164195684672269221896) (lf 1004418178241675324) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693605) (lf 7969795170742057713700) (lf 7315693605) (lf 7315693605)) (lf 3342673)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 1319069) (lf 15033172008) (lf 1319069) (lf 1319069)) (node (lf 129207314800843) (lf 972886377539240006) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974501) (lf 7969885242734605287460) (lf 1974501) (lf 1974501))) (node (node (lf 2885804043) (lf 113260637044776) (lf 2885804043) (lf 2885804043)) (node (lf 1071952929991475342) (lf 123159127523406) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192777) (lf 8117315064743311228936) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 101162318069816) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 1008885487810838544) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 9298122895628379537484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288921) (lf 747674508521160716) (lf 6510288921) (lf 6510288921)) (lf 3162371)) (node (node (lf 14698111115) (lf 963869282075574296) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 81370236452884) (lf 516151) (lf 516151)) (node (lf 1135030266232406172) (lf 828743700665794580) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3277107))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 927853678659469352) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625469003) (lf 120952655151184) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408036) (lf 828753595465138214) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887797112474236461066) (lf 13423370312) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 6863008549520194945170) (lf 8265105211006091182126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089988771729391762) (lf 8117396129536604045320) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615707) (lf 891816085010546748) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946361877) (lf 131951059927056) (lf 1946361877) (lf 1946361877)) (node (lf 31339772813337) (lf 9298239994716249522262) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733373595) (lf 891789696731480076) (lf 121510733373595) (lf 121510733373595)) (lf 3326221)) (node (node (lf 121506572230805) (lf 981902372551442456) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834058006599) (lf 1004418176631062564) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709958095064) (lf 891794095449096212) (lf 123709958095064) (lf 123709958095064)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981531652258) (lf 109962840309806) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120960038027404) (lf 630578719186059272) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194287) (lf 972868784883367974) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 1008905279020367907) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 8265123228703135580212) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973254165) (lf 74774039003144) (lf 5973254165) (lf 5973254165)) (node (lf 8389501021) (lf 972888576092618820) (lf 8389501021) (lf 8389501021))) (node (node (lf 5838675991) (lf 7600977371862391160848) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 1004421473286946824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869901) (lf 76973062357004) (lf 6241869901) (lf 6241869901)) (lf 3473693)) (node (node (lf 8117414157133615939724) (lf 113260167282716) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489704943750) (lf 1004406083345154104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892547) (lf 8117315080136474017828) (lf 1892547) (lf 1892547)) (lf 3195211))) (node (node (node (lf 79791760605864921497911300) (lf 878300893853155356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 837765199679471754) (lf 117659958689846) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523156041) (lf 6125057697579801018376) (lf 44535523156041) (lf 44535523156041)) (node (lf 1990771) (lf 8117396152626348228658) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 1008918479804039244) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 6936804533563976614036) (lf 8043699260418551283784) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 6936642381429482881036) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 945864780647383110) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252200188107210760) (lf 109955994943512) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064504349) (lf 122604942622732) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715726917660) (lf 747678907372978196) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 3260711)) (node (node (lf 1826977) (lf 8043744272225569259548) (lf 1826977) (lf 1826977)) (node (lf 119310502125705) (lf 111057050353732) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876133) (lf 7305739405685070168100) (lf 1876133) (lf 1876133)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p26645 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38622ddc5a30b75196632d86590bdd407e2d182150ade16da80ed01d203e06ac0d68c56a03f31f40d38c66a03b31c462e81a9199d406e0228088a0331e6c3e050178e161ba225fc693026a12fa80ac3b50c6e17ba809c049012540462ef801f04c5403e023805d01111e3e3de878ea01b04ac260500b802e007c044500980360222803c05d04c540162d685af0975400e30a86110e2d0ace11782b2a003132c26a8cda9fff0edc09584be9aef3ffc6b984cd1aed3ffe27284d51c5d3ff61db84be8e6b205439a4ffb808a023a7fcc33702ce023a7fbc3b307fa182c1ed4ff58466183412f4ff381ca0a427f8c637016a0a12333c6670cc617ba7f7c22d013609ea6aacd551fde352421d8d629fdf35547f784391a953fbe21f8d559aae35542288d409fdb1f3439c4441888210f477b4feb845a028c13d47c7902a1f1a3a6c8150e993fa633e8716848b012c1224fe788a2114c6344fe58bb6177436b4fe38ba6175436b4f318c2e3cc27f0c143036511e62d580f308f13f7e11383a89fbb19447edc81d107620e433c4fd98b461c7425285b89faf0eac22385f507753f56224810512c13f4e2f980331ef93f4604d802e9f9f17cc37086449f9b17dc315822d01363e0c13c87cd0edd3f2e7d287169f931ae438b4fc7814609e23cdc8470f3517162d582270b893f16079811a9f873f0c136826b1bb13f0e71f82691bf93f062fd85f31c353efe2f985f91dd53ef609a84c2863b0e7c18e407d806a0eec03e872d8e5a1f0a7ddc03507753ee61d9806301fa0f7a130c23300d20a6c1304fb786423cc27dacee708aa356a7d9c0ab084d3ec60cb8193084d3ebe2d78f39005606441064fad894a12344af479190aa1e427d5c5a30b7206c47d4c8191f4f213c3ad4fa58d8e1b142f740dd8c5e19aa06cc0d9002203727d1c23304c13e8605584289e6308cc7984d519aa23bac7cd8edc9aa3354421e843b1abd354678284551aa1339666b8cf1087633927cfc1ed02113e76364858b0ddd3e6e221843b1a853e6632886789f2f194412782909e9b16c407e8f4c9f2b02ac2154f9399ae33c422a8c629f233e4477584531abd3e4622884571a853e3e6ae8f1508aa3ba240fc821103d3e362ff8f8b809609227bcc6c3031e0d727b4c6d31d73196438b4eb58b5a1b5438b41e38d2604d416141e183c207e40f14beb8c0a015c1e3482d84d21f7611f878980fe1cce3b8872d90921cca390c5f10bfe381474d822900821c847c582428e4b045404447219d363aec7b487770e5a1f1c3928e910f1239f43428f8b0ede1c843ee879b1d3617fc75d83ab1c0a010411485f10bb2175c2ea85d307763de45f584d31d723ad475484c10c5214bc209800b01460ad4736835305091c963b98725105a3a6c75d85f10dc23e343228eb90c523aa27c6ce9b1d7610ec75c8ea88f133a6c2ff8ebb0f1234c42748da305e601240e88f7902a53e2e74d85ff1d761e246988e0505920bac17382d71b463a4473e8129009207440a54f8982020aa27c3cf6f0ee53d963ff88550e9d3ae627484e309a6368c75c8eb502563d927c2c6df08ae1912017c02f089e041405e4f658bae17542698f649f0708a401c82429f0318a43204f7f8086045406b4f7d84523dee17382429ef313a46d184d302563ad27bbc62b0c81171e37085c69eeb034c0dd81c704193dce1dd86451ee31f147b7c84310593db633682a88227073408980d29ed717642e9828297d70f845f54f69888e3aba3c4ce05007208a42f885d90baa11547b58f691eba090c73e8da305920b9c09482c51d220d4c1b08e6d013618ac13d87890e4220ac34d86449ed711541d585d70baa1dbc39087dd09d2138c2698da31d723ad409584c10a5e14dc754809d0c52104a7b4c22f0be217fc70282d704853d9e35a816b06692fae27484e309a6368c75c8eb517d63a8c1f18eae97d700942ea80210982067c25f85d1003200445f583db0a0203dc10681cb02993d9675a853709813d8e3ee88470f813d8600c801101193d7e0e9814c9ebb17ec17582429eb708540fb85b70eca215440b4f59880602420aac5ff048d053e0aa8013029d024e05480d28123024c00780909eab16ac2e246478d6e1c5a321c3b51ea90c9e306832700ca098a2e3c6470b8e190a7abcf4f02953d5631b80b508513d4e054829305053d460a580211e9e045c0694f4f824e04941064f4d8cd211e27a5c5b10cd211f27a4c5b108f11f4e40a87d29e8f1c2433c885310aa20d23fdc8470fb91f2e39087ca8f9b211c3c447238e461f7a394c7290ff51e7e394879e8e471c8c3e642fb84620bec1224f458c8a3d0e3ee884710553d0638c86788efb21243be4f3f8252054a124c23104911dee423877a8f3b08c42ff82488f171e74421878a849708c41254f3d846217fc1254f3b903a1d1e41d87469e7305940b4802a9e6f059c0b1802a9e6b1b240cb854e9e6703940854f3180d2098a797c5ad082a11e2796c2ef02520b0a795c45119dd3ca60c9819708553c9e22a8ec0847f08a411f4d279e523cac7934d0f9a4e0b5c6874f2985ba3ca2795c2cd05c237ba793cf271e530b4c1738dec9e4f37ec16b8e769e4b2c0425289569e47127c2448b169e432c4c24d895c9e3f124c24b847f12c93c7624a849909062c1a78dc06100ca083278cc04902a5136626384d91b9d) (q (ReplayFast.packedGroup 6 0x1b242c186ee8cab0e0c32a50938aea1c6c2dc50918d820d7a847c80309e5423603a810aa117086c03a8523211316ec817817ea10f163482950858ef21f22841c0750a46043479dcf3b0b75420679b83369d7303ac23648258daa154a350c6a302c213ca32ac6c1030a0e742ba871b042a168c40b88190f5e3e9c420835f06ba06cc0da86e51d72026c3158685023e02ec320882b0f9a1e6c3b6827905661a8432a8824a0ff012406a507d900a1d623b3cfa70ecd41ee37288518ec621420c7c18f0a6941e6306907780ba3e8a83ac60d1f454146828817aa0e7065c2a8507189ae3b92837c61707b941b6101811aa0d710542a850698bee419e7c190659f0e1912831c4151e9941860d086d50aa1417e1e584768def04fc0d9467b82f61d5c40746758cf61bdc33a505d842a16e2826c5850b8516462c8904ca0b71d1c0855059a09e19e282bc0ab01b5415632783bf08d9414e11285c2a0a33e9c3a8504fa08616ea826c2210b85412e1df83f8a0933e6c0465047830e1afc822c4af0a65410e40f883ca0831d2c085503f8cae0a4281ec60d200d40ee085874b0cf140e60da810d0e8e1d7a81bc6bf0a6540867ec90159e76042a0edc0cf03b53fce1108f549f8f013479e4fbb88ca118420a85989f571cbc40b4f9b80b2016c106482783ee209a41fc1090cee1d2e3a5883e9f23197423d4f8f8086034c7c2c01901113df61e5850a9eeb039c0854f73808e3cf27aec71b0aea16d27adc7b710453d4e09a869305893d46007801b02a53ae62f986e490b701247a8485980923dd242bc5a31eb521561d58f728f4b08cc3d24853842a3eaa03ec3ab00f920b6019882c909f17cc7c2484d9f223e3a424c5a5204111062218440908f1b1c75c484587423fca421c3ab1f7520ee3168fc6904300f47ae48158bf63df2406c4351f35044e02181128f7f08d47a942af845e0aba11dc22904750a3e1d0828e84ef08b413b427b845a09ea13cc22d04f116e62d185b887830eb41e043c7875a0f1a18fc39f063d0966115825884af08ac12b429187420a42208c3af082109061148240847b08a411e42438452090a15ac22f05690ac611782b087770eac1dd43c3875a0f0a1e2c3ad07890f261d683c889630ec425845358b4a14d2235c5a908d514c62d285308ecb1efc3b247b78f7e1eda3d3c7bf0f4d1e663df87988eaf1efc3ab474b8f7e1d2a0fbc82103ed1d8641087608f7b2084406474990421d22006c7bd00191de63de87788e7f1ef439f47378f7a1cda395c8150e55204e40a88128e7b205439e4839907620e23f6c83b0fd91e5641d87948f0f20ec3c34803908a200a3ecc8450fb12106427884c900f213c40347e7909e1f9a3d8c84f0f61209642a88248e5f2154397480590aa20123ffc8550ffd1fa642a87e88f5f21543d747a390aa1e8a419c8331081204641988108f7720cc3dd47ad90661eb23fac8430fe91f8642187e08e77210c39d47f390921fca3d5c8490f551db6423876c8e3f211c38f47f9908e1fe2384c85b0e1120a642b8708904f2164384482590a61c222e7c8270b9d1db641285ce8ed720a42e741f78ed607da3b4c76903ed1d963b681f68e5f1d940fb400d8e5e0032395c72b00191c9e393800c8e3f1c7c006475b842a168c2dc8819109e1d6c0c281b30d82205c42a87af05b20d727bdc46508553c8e11485f31ef50d761ce835c86bf0e741af45338b4a14ca276c5a709d913c62d384f089df169c27744f38b4e13ca236c5a908d916de24a8f22881f0ebc2074413875e104a206c3af081916d62d185b689bf168c2da44d989be1362803c233200d404611a9014a01b0edc8064fb78c2e3eda122c23104893f6610d8fd89fd718b47f54fb1876a3ec27d9c3b51f653ef63498fbc9f2b0ed47ca4f838bee3e0a7bcc39d1ef1055611881549f430ed47d04beb875a2faa79ac58b1e690bee02682fa848f08c4123447d8b6211f213fc23504fd0a0e11a8282850308d4140454b8b5a152a216c3b50859109e1da8426884b0ed42124f2d846e3cb223bc5b108ed11d62d8847488f716c423d44bb876e12ea131c23304c5097e119825e84cb08cc1324285846a0a1215fc237057d0b0e11b82c289870edc26144bd876e12f212ec23304b90f761d983dc8a1b16bc286450b8b5e142a284c5af0a110b1e11b82c6858308dc16042c5846e0b12143c235050d0f7e1d983de87b70ecc1ed43d787660f5a1ecc3b307b110a61da842888570ed421544c1876e1302282c5af0a09141e2d785068aa716b42a9454f8b5a153a2a6c5ad0a9915462d685509e530ed479445c18b5617022dfc5ab0b7d170e2d585c2a00b0edc8024ff1846a3fc22f6c5ed2021078e11b81e2864f08cc1935035808a40240a5503383aa053a818c17d205f206c3a9c8450ea51e96306826284c3185c13047678ece07da3c2c8450f091e0e42287a481f31e443c140f581f203d4015502d9f52407a815c0170bae09227d6c5df003e3e8a72ac4991f59394e72984c909c213746db4e539ca6135c2698db89ca737342748eec897f0edc25f4d839afa39542748d829afb138426e8d7c9b0340ac6c084e91ca540ae26b84d31af940a6118860d0f3a003c1315027830a06ca812c4d71ddd408e10a882303661d8e3df8762a043063c36184af0a6535de36583748cb735dc70b8d6d09a2) (ReplayFast.packedGroup 6 0x3cc7c84f358b5a3cd2900c041077537666b284e91bb147fe04d91fd8c5609e28fdc5370855054e02681d505fa054a8fcc41901ee11da8f8c05f07fe3fea869c6b521a5182630386090e2d45f6306917c8fdb16e43f6846c92bb47c44ae51f780f20d0487851f58d9a47d2671cce307e20fac76c4ce399c60f8c66d51f5832e12cc2c4854ea3e347c48fa848b09462cca8fad1f112ca12244b951f38c5e10b28f8c4a1093e121c4b351ef80c6083278fcf1f23de25842458b16a3df1284243895ea3db47b4250849f0926258a8f6d1ed12e612544b051ed8946125c59240ef843a03bc10651eb9952318c6788fcd191545d617591749b230b5c1758d908e6709a4399807aa3d31a3416248718b6203cc106486f90de21c42f751e78c6e02d42c9858b0855479633085eea3c7160420a85c303f207f42a8870d1e914786059853f0855477e0548284a3bb1c3437451db843a033c7e251d9843e0ea23d8c64f0f61475e10a81b296f32de45b651d58d0a0aca5d6c2eb05b22eb28e9c48d151547460e89012a39f120c5255149806245228e6c6eb0b3146b62d585af2359472e0e890c8a39307440a751c783a6053a8e2c2ef0252470e0248150a38302a41414b318ada2cc28dfc05d237b010c39251bb804200440a6482d80a620b28dcc7c90e7e451a8dbc2c9029d46d623491a6a36701148048150a363075417c814ea33306948cc51af809a0bf479e51ad87c214b23f7c5ab0b5e14b2235c7ef08d5462e2d785b123153cee24780e704363cec08551aba31a302a821c129058919de8218676a2db17f48b651a988b63eca8d3c0570c0a0f128d2c7e122e1468e0af82190a321c6c8d0d0310b69467e2d785ad0b62109c21280210bc6130a8cec5ad0b62466e05a86370859466636c8598a32f006406951958b5e16b47de5193825205428c5c3ff2315464610a8fdb0b711ec638e84a51fb63f62361c6c30f623de28c7c12b098546362d785ad23192de62698b78a31b04ac25e4fbd876e3ef28c5c05f07b1462636a81a106f141be034906ea0db07e483643218c1a0c828a1c09d0c52450a8c3c60b07b546161b08ff0a3071ac42f751818bb63e8a8bfc637085545f61498fa2a2f345e438b517b832e154a8bcc6a90a5945de1b082c4a2eb0b5c6c95171813a18a48b843218642098a8b9c6cb0dd545c62218410a2df1c2c37550f38d6a43ca8b6c04104853d1604e862908863d14208516b807200cc62f51698042036a8b3c5372019094e129876ca2cb002c15a514188b645028b1c04922c304ac0a6515f8026008406b515d80a605c403d4f5f80923d7a41fc63d107d213e315884ea2b708f48accf870c811c8e3918410a2af090484283baa2ab003c124515382461c7a8a8c129058d453e29b84baa29b003c0a8408180aa02028a5c00f003605428a4c05502e202028a3c09b0179451631684108e671ccc11f50e1a1c23c7c583848512b5450e3b787770ee61fec39e8f6f082202f42488640a28314dc7ca513f89ea44f602f83dca277028c3168412a2731dd4419869ca26f04d434982c6a26b3dbc32251339ede18fa11dc23b22631cec05e512f8a6e1672896c04d0f3944ae04d80c0a2530d54893c62b1fdd1cee39d8772a24b074c78c5123815209fa890c4f51ffd447e27a83fd0c160f7288ec045162704ac0a8495d92ba2c4c583849112b52c4e252848d12b125764ae8b09091e2c4a88dd085047d1a36348868ca2331b0437251179b3e0bac70051158ca2128c33c51138402154a888c1ed0215443e03a8cdaa21b033c10e81dea21700cc13685fb05c20204884c7330481441e0d086d50a9d441607680ef0055440e0c286c106b9440611385c2a1ff08842e050fd844a3d5287dc6a302c20c7a3d9c57503691e0e3c187b2a0f715f483d47b18f6220a24c7c48d131d41ee1c1907aa1f320e43af50f7a1ea2abc2ae89e8a1eb156c2ba89e2a1e705ac286508984324222878c21902fd29fe0ae815f14fd3b866aa84411dc21154784412f826604bc10650ef8ae215cc2ac8a06a1db266431e8996a1d701140a650e9832a0832873c19506f143960cb841b0aa142de1418661216d438e33480fd08f5433e0b090ce831f1b0c0c750e18902126c2498958a1bf061c2b18fe08ed31da408450dd8086034a7d5c5a30a32057c7d585baa1b701d40bf50d98c6a0a1286bc13d042206ca865d0cb036543560b183308fdb1fb440e4f79855a3de2869c16b0a151e9e3d38708a1a30edc1da854ca19f1a8c18e508fa11e1faa3f7c7650fdd43361018f48a1971d843da507b830a1b0483d81b4a1930124069475b8aea1d6a80ac0732029431e0c38532a18b080c2a850c3817a1cfc3e4478d8e561e32860c05f1ff542fe7a78150a17b01147cd802a9d8b36b42748ec4a177011485ccf9b011142de31b8f48a16b184c1ee506b8d9241aa859c3cf08ed42c60228150a15f06841bb4f6b9e7a091c0088f6aa15b200c40d50ab8d8e0a12854c58d0b85429e09f81b0a14b201c40c50a38442163c2e14faf895e14c2393c21700e6042a0adc0cb1f5d05660ad815905661e7c3935091830a42420c9c191032600aa848c383212142860cb81dea13f0834195829e8ed31d1c3b4509d80ee40ea0c0c5bb205e060284dc73f10611a363468716a1333f6440e88390ce9425e3698378a12b))) (q (q (ReplayFast.packedGroup 6 0x38a41348e5ea63f4c7c94ed321253a322a990c26b04da376a98fce431c0209a465c531d8cc23e54973529d84ce326a573c489147d2aee573929d15754c6e0298788a633014c2fb878980661e24120531788de0372041c843006a020a977c23725dd4c56341869ca5db1a4c976423b813608ea989c03d18e54c462fb8240a61f17d47e0530d80aa014c72c46678e224ab428284b30ccd4c2e38e8fdaa61304bc25e53078bee20b2982c0150046036a981c1870aba475a980c5fd22352b960c3818515c94bfe094814ca14f084485352fd882a11da97dc0c7019a3cda97cc1fb040e046a7adc3b30809214636081850dc91c5638681990e2a0dea372c8510dc93b8638a82c69aab424c7ad909088833554770844108ae114c77152f780ae096237bc57b0ded4bd631e9118a5e7161483952f1890a2cca977c71500554bb609a84c0a5c3438478f8956a4b349647aa48f98086022a47bc1f90b8501ae1ea806a91e333b49708eae91df23dc47788f1092623e2948c70d0e224a424d6d2ed135a26c2976c49f091226ea38ac715025a49a2975ce0d05ae3a0a974c43d1b794b9e079847681df03bc0a552e580aa1f7601987dca5c701949684ef999c633b477383e71df14b860b88dc6a5bf183c1eb48ff8ba223fa73bcd9705b239da96ecdc11b9610ec6da48ff8ba619aa477c487090223ba47bc8ff120a11fc47b457d8afa15a459052db8bea4862968c70d0e2a4b4296cc0a7014a083296bc13106c60afa96ac63105054b4e058820ca5a3400c13252cf801e006406d52cd8092036c010814ca58b4b143a752898a3e15bc94444098906102478252cb80b605b24d6c48d13594686025809290a715cc42943f78916085c03a83f68a3b147c28e898aa1f7093c87d47eb8e3646821fbc3bf02be148475c87eb0ea61f64401817b07ee135427752c98c0e1892963c4a125314b160c3872ea58717742f1866aa58307ec28450af857a42ba926c3350666059c7d1520986ea48241bb47b58e3604f42ba924c86bb1ed41ae4fe1830a0dfc7f052bf8a5643f28d0c2190a3e05042b691a0a57b08cc11b8332a49b08442da881b10321d4c7d3924d02f920a62d390470d7e201c41452bb8af64ae68268383030a432a8f2c66523c94ade2b7813f09be40be817817aa42b3b3490a8ec6a56b005c01280daa5671c547a7814ca56301240a652af8a1214140b483daa55b0edc1d98504a55708dc1db86930bdd4aa6434886b0bdd233e46688cf0bdd4a9e15c8334a063147c10c813f2062407a952c711069a1af2951d27f130a050c4bb52a185561a5294fc38d142503fe07f820ca53b093c6c0529b8ad615b454e52999276121c49b529787261baa94ac0ad05054a4e7fe8552a523154c100850ca3ef05748fb508f84320574944416181d60584847485190a206ca847c3bf0d46423a947ca69069629ea946c58b20e5492e09e924aa51702ec4ed5289a062137a943c16b06714a1611390a8a4970e14925528382c213c2940c13f028227b293fc13f02822752361c39f0d85408e81185b8a4fb1294246893aa2eb45d46b882d91be949ee02f8476a4f30e441cb82c48f4f0e7c35187a721f549de38d856d0b69423e847846ca4eb12bc2785273843a21c2938c15d211149be38e85ba9be705740be4d919b2237ca936c5830aa14426884807aa4b7496c678526b9e9e05b2934c131041949960799264a4cf122424f8a9ea4cb029c0558871248211da931c16b066d498624f893ca4bf0104120525d8036022a739c4d31ce5446e020911aa26744cc3b9525b9dd60f9c77e525983f6142a92bc4a3091224ea92ace9719720f9c750523f826248fa34bc6970ed9446e88d916aa4a7123450f52518072451c39dc73b047d07962408a428373100c04741b7836e07940dc524f8e1a1baa926c1eb0365492e2ba90931f5206e23adc71b0eb5492656d8951091e2b8291cc06504c537ce6b782d91be5389605392389c37117406b4d179c36345c21e8e24a42f485c70d84491a2d491e2c386e88e5b01a47d140838e5a020a922c053243125ce4b389730902258a919cc8b24663852921c1d701a5490603384fd07b948fe1b182c4a47b004400c808ea32f003c8cb523b859a37d26ffcdfd1bfe320a91cc1c101a5488e0249222a46f1e043e98beaa46b029c0e080daa4670f9c70e47d7877e412c27987ff0fad37fe1f38dfea46300c4643522f94ee18f4535522da06216ea915c3bf09e548a60a0817ca44f04a4161522583ae0362911c1d10296488601080d2a43f04bc26140c3943e25ec28c8a1a817f030c00180bea43300d490c521d8802017c8c3521b891e2a8290cc07f0e5a210a69cc45b1f41344e69c843b1a6d34466898e1308863442689c4550876344a90bc447089e344290ac43d1a79484e05480d6a423010c06b520f80be0f6a906c685023e0ad2905c11f23a9482605882828e6700cc399515b8bee456a8a1c4352285060610c81809f5708647d55083842e420a903c5930de121562fa8854a3ef148c8fb515d84d645723d9c2150f65422e250908a8eb70e043ad5205822a4372900c039047d41562449054a08f158c8234f9787423e5a8b5c5fd2401440e020916aa09b0e0c881422184424132872c58921c9424e10a9092a0d7161c835483b845a20ea410c2291041480e023879c9f23) (ReplayFast.packedGroup 6 0x1de47918b8ba2d61f243bc916d10420b845c783a317152eae000850109a62ed48b587c10f921de43e58bc1203620845d54bc18b52169c028805f078630925dac44518651a262ff8bb4800304042ea85a90b4e168c26e84e309d2134c3448447273612a43f887f30f961f0c7eb8001078617fc5da8b81177a44845e04689820217c42d485a30d1230cc9c183ba9867112421885d3178f31545be8c3322823132344c0410a0317fc5e340ef8ba6140460a80ef089e112c21a8b6b18222ffc8a08c090d123d7e0e98fb68d13174c8a08c09038e1ff43bc85ff17620f842f888211722053c88e82c9169a00cc12141c78d0616942d384b1023a04847af8b9081df140460a85ff17620f842f8868917f60fa41f58c0d169a03bc3b787770ee61f2c39e8f6f038e2dac1e4c1151eb1071e1f58b4d0b52169c01c81c7228e02f45e88007079218145e4928d80ba45f20e3c5a90b4e128c3208f770b922f441e4805100ae45f45e440ef982a17fc5d885d50b42071c5b5882100723e0c5c88f2305920b5c0228ffb17de2f649ad8f5900b648fc07741c78bfe2ec42ec85d70baa168402188211722447460884cf181204ac8b08ffd038e06ec27c92d92179447602181d321834d6c0a646898a02447460486891f6f135c5c846898a0244746048c150bfe2ec41f085f121822d340198fb716d64ea40348bc904d21a243b7823e8d1301243fd93a517fe133c3448c109f6f00cc34185a50b4e04147db876f0eee1fe439e84b1001602f27dbcf83251a0b8416b826917c22f647db8bc8a75300cc34185f100924ea43b78fd317de07449d58f19275b0b2412153ab82522f6416b8242a75317642eb85a50b4e1fec3fc93a509622ffc08e80ab0055447628083e118a230341fa8b4d00be44747fd8b90a23b14041f08c5109c23032628c5d50ba24ea2280c3e10bb2175c2ea85d10b420fc41f783e318a244745ae8c1f243a017c2698c450a0213a42718ba5201a313c022812b0a7600ac07b820d0396458288ec5d50ba244745a884d316b24ea627a83dd00363ff288ec5ff27522ed460c84d31839306602085d50be24eac5b7911d22da450c27184e91832308c8b38b94a23b0b24175911d17294eae27184e91846458c5ca53a98ba244f427a84d309d247c45d04c518ba230945b18c51227a13d42698c4ca74f02940558f48a74b16a42d2862908194e8e04e840ea743011c047539f825600aa9cec05507854e6e2d485a322d64e0e9c184a8a70f16a42d193868d13074c82b42b38d120aca856c64f0ade12348ae44f3a4de42b427953998e3a16e2970c4a509222b62870d2e121c22c042478afaa72f160c88053958d561c5a8bfc0b522fd0f6e03483daa727187c30c85eea723005401180d69e373c6c132538ba7160bac16b8d8ea71f24ac03a897c8c2f266c039894487b7185c1ed538d80f201dc48c46b18d62142a86cc36921b14e2e6b682d91be1432e34682c0a12306148659090a7131a3c34587169c2f133c70b4e2f89a638ba9c3d16b2706129a9c2c2110426246a4d5c9ab12ae01cc51b53838fea1f1281fc0eb207d4e0612788448d4f1a9c35285eea6ff0d44827537d8d520f2c7be820708f5413e1ca91d89f33413c7cc50db842e436a9bdc61d26f54dde38e9376a6f718847d253798796438a9bbc21b094a16ea9bad20302354dce011842a8a03140403383dca6e31aa4285536f8ca203946ab536d8c261c5a9b5c233053d023600a801d01194da67f8829ea1ff163c87f43d980c60f629b3c05f01194c2e30f86191f49464630584010c49457638e9190806300c48ae516383a6458a936c6c924d94a9e35792a6a15f1b548574eb98cae3ae2946c5f72401498e364928ca1cb1ad4931472d8c2e1cb284ec6d121c911ae2d4846a9aaf128c84e415982ba05626a8d30b24dd20366a8880d1aad4d8e9b19365a6ca111c2278d2aa6cb34bc22a8e96a6c73acc74f84491a694d8621a8e94a37346e41dd535f843240ba9aec453088a34ba9adc0130036023a9acc53b03454d5e288851f1321415e22d9056a6a32a5454c848d1535355e6ab843708923b8a6abcd4b0862355a51dca3d1476126451b45b7a6a216dc9a7848716314d56303866aa6a70f2c86953518b6e4d3c5924a57892a295a9a7c5b7092611fc599534d8c1e11bc90751cf80ba4ce28abc0b30a8a068a6b9c5fd0082455a6a0cd411441351626b8d44947f134c2748d7283cb079451f8499239d4d2e1128fc4a69303ac7cb46118c22097a9a3c511138519de38e86770b714d1630391d38bfe18926f0ca9123a62a3a650cca11c1237846484ca1a68a37841338ca0a68b33041348e4a9bc309b41358de0a5130574929c215027e4a220f2ca4d03ca295a6a0d25314312036406844f088e350251fca41091a28fa9a1c15f09dd4d061cb924ea28b03c408d49b3935a26ca6f5c0a32289379e6f384d31bd54cfe111933d872e0ea26d0cd9909a63682842d16d210a45aa99dcce50862111c67453398c223e8a99bc61105363e8a99ac4e92667135c74c5331a66231cc2698c78a66313a4997c4d719b14c6e134931aa65b111c96d5169802645a2995ce1709ae35b298cc26926314ca60298732a64f28dc51e848314714c9665e8e0504d2391a991cb0d0a2a26c2480d3230926127c480532391fa1254488532199da)) (q (ReplayFast.packedGroup 6 0x2fba5b1c52716c52dbe305847a96c716942d18b411622128c4b78fc523224b2423d4b5196d616942d1852508062d348368b629603149c41d8aa316a22c04059842d04062dbc27a847b0cba14a400092c896df20ec5518b51160202cc216820304020ed40008b6f08f613ec1e985a30b4a24342d08b7109d2134c0df8ba096a320ec1da80010b5216942d085a303f607f42de890d165e2d445b7847b09f60f4c27484d31742072c5b8cfcb0b312dbe388846f0a192d46000883b0b5216942d185bd165e07f427a847b0cba14a49644b0190762c0427c84f5076a16942d085a3041a02bc293890d09d22d442948b1096a316841f183f1172a2d4409590bc960320ec5518b011f2a109426985a50b42168c5bb84fd0892307459083e30a4a2bfa580cb0110762a8c1da80010b5216942d085a308b6134c5bb8527121a2cbc1e0841909fa143479c804525f22d645b1c10512dd13f627e847104192d262748ba09077149c41d4b0189d2134c5d0483b907610840008aa316922dbc29e85370b42168c27484d31742313422388fd160201245b84b01876a168c22388fd078216847f48b77076a168c47e83c116fa2c041e5840316c52c062d188fd0b422dc4580804507e22d625bec5a323da3f54580840316b120ee0008aa316922dbc7d0883b088e11245be4b6f8a7a14dc1da85a90b42168c2c08587082a240c59a84e909a61a6c6268ba115b20f043708b6f17e92d2629e853715460ed400085a90b42168c5a485810b0e10546048c1512062cd426b86e107821a6c5c88bef15b22dbe179869516cf18242f74b498a4e2d225a9c015004e05325a4c53716a62d245b3883a96932d4c00085371812135c5c8853d15460ed42d085a3084214a448083c116e201145a48b4d16020fac5b78bfa9203240447a4b71876a0f0479c850d16df11bc38b4b4980922d225b3caa3076a00042d485a31f42240c5998f1d093a259420183fd07822d8e97c850c96a714a429e8aa316c62d4c41d4b638b4219748bc4b539f422d265b58b45889e3052551c6330c5e1684293852922f120ee2d485a30a4e2c5a417cc4d09a63052409c4f50a6e47ec2f184ba90230a4c39647fd8096034a207c5a90b4a103a3fcc4db18211fde8f2847508f602ac07d802a8feb2e9c2708c4e8fe7136c2738ba48fe31fd43e7406f807601bc7b183ba8fc70ffc89f450196e230c42808c2a85eb0bd48c9478f8b5216942d385a3166e0f2c59747058cba11e21e0c6ad2305071e1eb920f16ba13d45ac40ef80360532000c5d300020f040778c15089e10d45b58bff228230240e387fd0ef23d7c2ff8bb110422e440249056894f0754179814e81df0f0400080ef0b52168c60a87050fc61dbc3f8882b0952129c080866d0bfe2ec43f9845b17fe18a47e78bef03ae4e943f2878f10422e448098bd1178220ea3f9c1010fc620ac3f98bff0c5248947e78bee8fe704042e9914118123d7c06c47e38ba61fec3fc93a517fe45040e38c088e0b00045b58001182a03bc2ea85a90b461c1425487f70e7e1de42ff8bb100723e0c41091471e460b2416b8b9117a22fbc5ec812922ed1c160008c15078204145a68101012217fc5d88105169a100c3828c0c8f8700440444705807217542f885a909c213245c88c09201a14dc5ff91430aff3d1434d8f82878300042d285a3182217fc60a8bb108961b7c3828b6b078220bc41888130ef215fc7c18821034a0b240a78b9087833054077844b0dbe133c60485f10b52169c2d186450b921f7c25487f10f960f043e18bfa8fbf04040828b4d0122100c5a24705800203bc60a8c1108961b7c2d485a50b461c145ff845d274a1f8c3ef88110fe615fc25481a502020362382c0ab00021c145a681151822305436f8f7f16a643740e884e717211c160008c11182a112c2678c090dbe03bc5a480ab182a174c2d48705085a2a8c2a186e88e0b16942d384150e0a2a341e58aa496a716a42d285a30de22acc55191e3155d2d260008c110ba63e8460a844b099e302436f80ef0e0a1f0e3e18b4589b630323f0c04917211f0e1fe8c508e0b174c2f885a90b4e2fec871805523820f0c5e887cf0c5644d2344c0ab0092035a339c0ab01ad103e3e787cb0fc21f042078003077514068b18b98851f14942e241f5808a4582037c5a90b4a4e8a000c0ef0baa00042ff8b810f821f2434487fb0ef201bc5b18b49088e4e942698b5316b214dc8068821168901be2aa87c30fe61f043fd877b0ba616a42d184d303ea111c9d284a9020a01bc5b38bbd22822eda037c5f1051e01bc88d428f8f8200d43e485a70f9616a41e18779051d10360e990c8851f3c8c3fd93a509a617548b68b8b059230948e38b7722422dba12bc68505ae0ac20fac5d30e0a16a42d281f50df214045da939b270e04145be8bc70ce6103c2068835000e028c2e4879117ae0a3c3df8bcf04d2095a5c0c5f1170200d442184d31fae2ed25c0cb63169201047eb46898d12138c5b046898f821f2c2ea85a90b4e134c26e84e309d2313c6248ba722424e74611400181de000402f80510bfe2eac2d485a709c613a42698b810f821f2c1e18689183230725c0c44722d63f5c5e28b81177a00ec8b18b668003000480d8b8e984b13742718c4f188a459c6164b8f8bfe2e3c2748b8097830a241544b8f9756111c020916b0f92) (ReplayFast.packedGroup 6 0x42d485a70b462cac48189050d52151422f854b0a9a0024100860b0a19117e2d385a30b5208845958543166a14a42a289bb0d36001428784b30b52168c8308af5160e2b64482890300e227f483986d1272616dc4ae80cf08bd01c62bd80708a8b16a42d182210b4e2cac2948905120600042d08545096614e434486090c491a2632c917880e304fc03845458aaa16a42d182210b4e2cac2a18b35137614a4583869b15b2001428785450b1227f409f81ef00e22bd20f9d1431f0507be0d0882480e307bc0f481f30df20e0c42881b300e241422a2c5a3044216a42d38b2b0a8614a4583890512060014000859f162e4d3c8bd86190011150e2d485a30442001493186c90a86161c58b85450aa6066c27ec5a30b5227f44dd84fd027e2ffc5c88437029a01245b545458b52168c11080050a86161c58b926313fa26ec27e813f17fe2e4421b916316d5150e36486e88a0312cc8f24221800a149c2958543044214042d485a7161e2cb48f18b1f092a125c59f870512d9088611385430a56149c00285a90b4e170c2c08221136a26bc4dc8495092e270c382891c84430014293852b0a8608842e185810d12155434d850f0b4e1b94569854506a20df41d446e58b860014293852b0a8608842c08689027e155438081ef03d21be427e8bff0d7610d41d4837d0dc91a262d485a713e627bc4fd8495092e280c38289248a8b04fc34d870103de07a40f986f90b4e1bdc372875d0ea605ec0388afd09fa10d45ff407187e201c403c8bff17222fbc21a93a505fa1f945d887792621150e29385a50b4e2a92280c58311ee49b227ec44509a6112421884e90a01109615592b8884311d47a484f507a6080c004855287874a4423a40098d9a1b442f74005800a440400083b50786002427e80050a861ca434485a90b46002458b85a51642108447e83c3000a0ed400085a109ea12d42a284b323ca1094271847b174e2dec0fe80f31faa42f45b047298b52168c58b85a5164223f434484f5096a12cc3fb842509c601245d3468989a6138c624454389fa0f0c0048005076a0004608854316d61a242678c088d1316a42d18b170b4a2c8447e84f5096a12cc3fb84250fc1150e0028009078613f42d485a3162e304460a86df099e2c9c60491dd09ea11ec07987df12c113f627e80050a850f0e00480050b4e168c1e18b1d09fa150e608844718a913f6222844b182912c62d385a3154d002600484150b4e12c42d480050b46440459544b18a4e002420a841b000a00042d485a10b46240c27e84b11892134c60844b1876a12c227ec5a90b46002420a890308360ed400085a109c6133c60484b18a8612cc5b3442589d2139c60843c3800a440215ec0f308f500260028009076a00042d485a50b42168c2948527138a243459784170d76047432e939314aa4e243468f6715da0d045f384cf17d904762d185a5162216a45978b41094625bc079862525922dba004c5a50b4e168c8808b36800b16942d385a30aaa10940028009166e163c4ff89bf027e16942d385a3166e26fc2958b0b0a1e07bc0f481f30d76294403c817b0ea23e9c0d9837d1fbd00262d485a70b46160420a8b2a800b109415e80050b52169c2d1852b1655001615e84fd0a6e100c1fe83e10b52169c0028c0916b2307401a805507861f2c3e08fd71899001615e84fd07fa438c20f800108060f841da85a50b4e1a0c4b488fb0faa1f4439b87290962134c26b8005001204740918b4d17222f64344807f0c3a08dc2018b4d0bde2bcc35d8bc904d62f82344c101020a1a245b54af384be3e8c15c914c92d3134c5fd48fb8b52169c1e180551077134c5a644fd857a10942d285a70b4614ac59b42bd884a16a42d285a709fa20bc15e8b1b16522c2c24a849716723e444b4482f8b52169c2d18b1d16562c3424a849716763e444b542bd8a7e14f429b84fd084a155400085a90b42169c2de85830b0a0af44178b0507722fec60483eb09ae2d345c88f9b1ff520be21285370002155429e85830b0a0af42de883b08e620bc223844f18122dac26b8b9100924aca41dc5a10c8d0af61da85a90b42169c58a88fb163e27cc20f869b15a61a9c4da813f057a479438b42bd83d2169c34a82ab057a4ae457944fd884a16942d385a309fa2c745808b1a89fb10941da85a90b4e168c27e853d10762c04595846f0b4e168c48480010b421a9c38b4b018a7e10942d085bd154611c4305924104192a8e30583d69077176c20f83d689fb10942d485a50b42169c5948b0b08de125c4b484fd0c66191a27ec5a70b4a16a459485a3166e3e549a584a98c1644f2212c5a50b42168c551883b16022d442548f95084a10ac057852916d62d8c23d84fd0b7a2d145904b638b4a168c32e852716222c8424a8b4089532c042d485a70b4610bc22d8b6b16c60f841fe840317f62d34082805509521fc41e14b639602116c41d8aa3076a00042d485a50b42168c5b88527121a2cbc5a08b110782128c4b780f316c6087408c8b4d07d62fec2cc846f07a63f2a5b8cb0110762a8c1da8527000216a42d285a3165e197430c85a30b4a24342f785a50b42168c52a86bb138a1a345f08f6706822bb25a8cb0110762a8c1da80010b4a16842d181f9040602cc215842d08b630545a88b630cba11ec27d83d30a4e24342f78fe90d8a2d0c3708b71038a)))) (q (q (ReplayFast.packedGroup 6 0x13f41e98087008a010c4b289bb149640f43f98d8306821fd41278537157a10943338b350d32188c7e48b3317ca2f845b4849d00dd0f4e0008071011a16a42d184fd0b4e2cac259890512060f4c1008f39081e1544211861d0bdd13f62d485a3120a240c30e8008881f169c2d185a91656241448183d31e7205a40028071011a434c25a8537084a2cd434c861d247202242078589018a203458b440f8b52168c4dd808d07c200142d389fd029a13f409f8d8317222e645ca840f17d5109603885a90b46161c2c5841f89fa2c5a1e9c0050b4e168c2d493711655071e20d8424811b00142d485a3011a2c1c382860b0b4616a40468b070b4e2cac00281c70d524aba0e3d20f000a12b439481c707e23032046c071000a00042d085a30e020edc2a684b3011a23d48f2841f09fe0f4c0048716883f479423a847b083e081c35885ee811b001404687058e0a30341f18c1e8e0b0fa41f78bfa811b1c04038854d09660edc00280010b460f4c0468415083e14dc2f788fd07721fe4606408d8a9a0f4c38084ff00e20edc00087050e5213ec7a480f30b420232382c54d07a61c0427f8071076e001400085a1181a0fc45ae84fb1e9203cc046c717011a00222a6c071000a169c2d18b0d0e0a10542a6860b0e6d15362d385a30a991c162d385a30ea22c32380c0710b4e168c3808b0d0e0a10543a8c82f0c16001439bd13d0e5230341f88b5c8e530fd41f78b4c8e0b01c400087050aa6080c27d8f488e0b01c42d385a30e02242448580010e1a002430584748e0301c4002850b0e021c44386846f22261422380c0050a160f4c1d980710002168c38082071e921054382800911ea23f4439852107723032382c0050a161c0428185a10e2d1c0600286888df3080c23885528d131aa4284450b8a0e1414103871108f501c61108071000a142a2a5c21d1f89142e2d285a30b4e2cdc3548505138a1e3c5888521188a134c60644b79eaa1aa4960445fa6e617ba038c071044300142e24071800a00042d485a50b4e168c59b8b2f00e22c4411083d507a613fc22f850b01e603dc238896f092e128c5908b41096e004c26085a1271112de2d185a5121a169c59b83b70b4200ac25b8135025617bc3f988470fea11845a1859903ae1a6c56f879d060d142e22f85a50b46169c59b822109fe01c458880050a962c8428583b9201a30342708b908a171684285454b8b5216942d18b2f08be3d242d38b37044213fc1e9890d076e00042d084170bde142e347871688bf16942d180710b52152c59742218b4616940388b110b522cbc1db8001044213ec23d42218b46169448685a9165e169c59b80050002081c07986b10a1625bc38886ad092e11d42f78417164101c62d185a50b522cbc3c790e3158200142d38b3721a62bb40008071164208845a0849d12de03cc23d87110a164b8c52a824f179a13745e442218b5216942d18b2f0b4e2cdc32e937c80e3168c2d285a9165e1e3c8718ac10b4e2cdc8698aed121a0edc8fc8071040e3ce40b4847b25a210140228a55023b093c6c140718d623df438886ad08ea105c2f740058b5216942d385a3000a08840388b37165e3d3408e84f508ea4b9c32e82a8823b001411085a90b4a168c0388b2f0b4e2cdc22f878f023a3d2407986888dcb1b945a48c088dcb134c7db46898b4a168c4b78b11138a01d4048883b16b104762d285a3044201c400285a7166e16a4597845f0f1e1974000811c88bf11d423b87110787081c2864071800a117c03883c307fa16de23a84770e1a080c2a943c388be00142db8475000a117c2db854525ce0edc11080010b4619741e185870a0212cc8f2891110ca127447e45018b4e168c2808b3a8b6f0ff403845018b4e168c9738545084325ac2c3849d16390f0e1db807108be088400280010b4e168c2948909167a479434d8add07fa169c2d18f4d25ce11dc4b5820701f6168c2d389c1157e1aec20192a714a64ce45758073049e2d2a038c45f0442001400085a70b4601c41e183b7084216dc59e89130a0116de22f8005044201c41e184210cba0edc00085a30b6e15142c3882f120214022dbc00508be088403883c3084219742d385a309ea2c3459d8495163a10962c3845c8843169c2d18f4908ea080c07984f512d62cf4586849720d62c721e1c07108be088400280010b4610941e183b30b6e3d24210820312261b242a945b788be152e00084fb8cba4b22212c5430b4e168c59e8b0d0d92161c2a98b1d040612547a4865d167501c6110852d000a16dc0f780010442117c2a5869b0a1e168c1e183b3084a3d2421080f311ea23844768865092e21cc47e80710b122222212c00508be16dc1e184fb076607bc110800103d2168c386917b084a23d44f88af123ca1a544d882ab027e4aea212c0010442117c002854b0aaa16dc0f783c3076613ec386917b084a1b642cf85530cba0f5434d850f0b46128c34486e511c223b4444807110e51b960cd819f03f20ecc01580cd23223f12212c65d0e1a07a42d1891115f228248f28425138d1a2638681e90b462194493895523ca247c212c695027e10922dbc001000a088422f85a3076e14b427a84b308ea4b9c32e91e511ea219425189108a9b11d4973865d12d6128c59d454b8a86151427a852c8a8b11d423b870d2189150e2a5854d0e1a433222fc221000a) (q (ReplayFast.packedGroup 6 0x7f43c78f55119d241e01280170bd2175c2f285df076a0edc8b687770f8e45ac217890712aa035c95a883f0b8a231c46784811e223c2c0e984d51b8d2bc61da8edf07663b647738469118e2af441f831505512bb601985f722b208fa45fc629087619023fbc3b31df222fa198c2b706660cc438587f6917f3d6c45f4a538bfa08fa483c3b5076e10e42668f0691af17d43208f711085230e38586bc914b181497b487b876e394a41fc3b3076a4b9a361c575042a1c6c2889047214a16d218ac3b3076a294206ac2a1062a0354151887b004a005c361858f0cb7035c32d46c390c2155455e86c281ab035443081a5004a005c06983b5107e02ec44d483f957a231c07388d704260ed415188d30922193c41f889b88c2230a06ac315054603544308555157a17a42eb85e50bbe233c10989070bd2175c2f285df118e234c954889501ce40547ec46c38d86234c3d888c68d8717a42eb85e50bbe233a06ac1a5004a005c2c680d50b1a196e1da880d118517b60fc83a888c7175c2ef8624862b118c5298abd0bd200a42f283b720560a8c5788af315da0df41c783950dae0b140b385ed15ea196c39b8d8104ce22844558897115e229444c889b0b52193c38c83150d852bd6014801702a12bce10f839907512bc61d18aeda6fe00a400b8151004a005c1da8e1b03c12bae21d8f0288c7009400b80d308c5241e24784a5120d2ba61a88fde910737e41668e0688c70ed423184411185219e433888295a71aa49564ac181a6118255fc38322312af633483b3076a03f423e4abb9e2e134c7794aa5876e295678b8ef309aa3742433c86707c2007c00b885d011601d452a8aa519ba135463e4aa589a213346394a55876e31e467a84e519b1294e0cb90d094a3197423a4a4b8d961bb251bc0fd1e9508261738df682cf0d3c3558335066608240b393370e2d282635583330c1a4932501c68f097519de24c863d0ced28066888d1693ff004c00881c5034527f617382e905a6359a4fdc9850a4629a24f9cee709d2371a4f8c56d148903fe96c80fe93df14dc2cc49c5927e486c55849c388763a9a4e0c51f16751a260b28688937f2b8424d89508eb712943ad49bb9d8a138426e8da89373136c6dd46138c261aa41ef49b1889200ec1dd496f889e347a4b6c09d017925ae75784471d7525a607980ed085125564aa8431087a356a4aacf010892354a493c35522ca09ea492d2bf011124762c984649227100487143f9893e49bc40d87d907f1244629390fc921b1c7424f85231f310fe624f83f892132424486892900f2245a486c07700ea25ea484ca15126e01cc4c546b58d6a4a1a482c53725d924061e582bc8f070ab47bc8783219d23f622a844f1d1123ee945893691ef18cc29e842a91eb187c35348ed816a18dc14148e1a7121302444c537098121ce16b82e705d636320dac185070606d238fd129059e1f343b78f8284ab1e6c1158685023e1db438f825523a9211e34682c6907f1c6441f483b85323e8a417c363058d209611280ab08f2199493290fc83cf01149cf410d852646043df4107820e079c08647f9873e05743b247f784020dda29ac5b9214a14d23fac52b0b891fce2aa91008fc31c6497a426f87964b9a07cc0f904dd1f7e25290988fa309fc05692d28f87148c2dd478f8ca21da638e8767a6ee12947ed47518a7212ea0f9c5f703e51cde99a8da08e532aec51b42b3889a112c6a5412382460aca382c711239e0cda380d26b041916de22385b68df3112422a8e2c8de73ed422784471a8d07ce01c81f28dcb08d49b546b1a1a61cb4872469982c649a4333c6ab066917067c693748b6f213422484451ac5058632b81608b4318ac322454da13644aa2a2c22d01361c7a2a1c499153d142e2488a9e89fb13f4609450180321f0a27ec4e909a613f45d444ffa186210a27ed18d189512e624c9398896b13a42698d94896317f41f9911a884b158442444238ac6431a210c56321be41f4424441f81ca1da2207c0e50ecd0f4e354850487871bd437984af09e214cc1e0c807100108861a8933c83d34b140be41c7844a17020cfc3c308f5066e1a791d8823b0f2c285408d8d921bba038c1a10daa0dda037c6a90a523df2002c1bf02990006110806f011a00041e584b08003066c1db806f000a01c40e38f4d011a00042d085a70b4610142a2847508ee14ec388865d03fa081c07b8f7d0a02242455f8b3d23ca1a6c25c8add217a4a94529903d023a2baa0cdc00500e2071c03785b7000a01c40e3806f0a8615543728137011a00042d385a307660f2c1e783cd0802242400486f90aa645ec7a4819f0336280432e802b03d22cec0248b3d20da10820f4c5a70b4624240f481ef1e922bdc38891e525424ae2037c071000a01bc0e3c1c709ba136c2648c110a6e30220e3cc0d09a6138c6228537189d01be2d485a3000a01bc04684050b4e2cac1e084ff038e2cd434d8ad906a21af20e3c5a70b4616a45958071078212d44818905011a001403784050c16000425985ef24c6071c20f43c18b52168c000800500e201bc04684050c16169c5958903120a00242a982010d1101be000800500e202342d485a3120a240c2d38b2b0b42487427e806f0a0e1414372820103f605941e08553084642f2037c5a70b4616a45958071096a0004002808d12060f842d090d315d2) (ReplayFast.packedGroup 6 0x8d418d8d77117a061411984b91c9a06cc2da88c10b0e232c2658422804f08dc11a831b1aee22f43bf82a504ea009c329c2a50ca61f4c45d4027802a008c069885f10f208dc18d86d9004e08cc71c8d1d0176393c2fb906705920b543cf477f912208dc11a831b1aee0a9411982ff06e638cc3bf824f11751ffe0008bf28fef00ec89547d3849e224218dc2a5046e009c1198235002a1e0444888d5049e0c6c485887905fe179445a8385027a1e7e0a58d7a86370a943c08891049e08dc11988bd05fe0c6c45a82ad1c711e0632988ba8eff08c411982351c663794133834f1cc91df615388d08dcb07ec1d446a3843e428232dc2ff1169194e11b8233069e0cca2f2c5eb0bb2179c2f092a8896f1aec2e243f585123db21c0c26b1bb90bfe9bf823704620d445a982fe86e722d445e837f10f10c6e45a88d5070222f2152c2a511210c661ad83190636209a152c8b1054622c41fa88d1054a12dc1b985e506a20d3c00e8015011208dc42f88bd116a22ec43482ad00e632ba2f2c01d046208cc00a85e4896f0fd446882a50746194a152c2a51162172c32d84b710c9196e15288b10b96129424889028ca70a9445885cb046208cc98f806d10be231446685ed81ce193c2f4c71d043640ea2f2c089263d12de246886287eb0a844584373846e08d41b9837504061c3437242a587ea22c415285cb0bd6009c00e85e1002a14ac49285bf080a16041ef84c1096d0a9615285df8bb2178431242a58b96008c2f38233046a0054152865f21460a7c06981fd0b86175e2c0842d08c10fd645883f51181102668d8d0d04d2316a1fac3f50b96179c9c88023085220321fac5e70b96008c21482a501e21b94386880d260a0454979859121fa0fd420488d10b9f18f446a4409846208cc35d8ca087eb179c01184291152227c45183f50811172e07e86690dc90f061e08848873f0e7c351871910511096351842482f3085c039817888d702240398c848817198c14f43bf802e4c2c7f442b18e160e342f6837684b30efc3f487ff08da1c0c915422b871e46220c4c2590b960ac2040c68507ce18142fc80350756014c11582cd061a22943c0877f0efa1f4c39a87c70f3e173c8d3808100fe0eec8ea82b10ca6102c24280e702ea05bc0c4846a8a2713d4837446386ee0dcc31a91c087eb2274454863d11590ede252849912710ed677c83b7076a0fbc1f28ce087e7005c36786d327250ede1da8cd307d2335a1dac3ed07ea0fcc76a43b389ba132477741a98ac615ec2b78b42805334ec76881a91b55007e83681d8802f007c0148017076e0ecc1a8937f029a1cda1d9c8b9002e144c4308029059205441db801f0d761cda198c3e31b210c561278c9481ab31fc16b8c9281171a8c57a40258ade3f8200fc86b004a007c95f85d70bbe1894153801e804b0cc419d85e90052177c04582c5004a1aac06a924c81170c54045866d08c5022e18a851301161fdc1d983b7076a43cc29643b5803e0a9c474834111550c5619880290bd20c54163833b002e40ac827814d06090c5618a80d5003e022c311883f0676175c7d6876325f23e2c06783b5253a234c2f485d70bca177c463848d119d0ed645588a7114242b443b43158116007c19d80d51f5a413c3b192b525f1022e00f8115076a203444d401f803e035457c4025804a225c19f8898804b0d0c1a088d8803f225406a82a920563eb400f801701160cec94e831510ba219c00b80250cb5219e0128017076a1174921846090bb009400b83b51fbe476456088ee8f570d143b8c7ab0ee10cc619d84b506611d8e3558336835f1cbc3ac81ae8d871c6c2da44b5871e4762198c33b16020edc1da81ef0052005c0a684b5071a3f7c4878599066204fc278cdcf09a636ea198c5130052005c0a68b01076e0ed40f7838d1fbe166455283a90446083c06a888d10fa221c445886710ba49dc294881b102e22144018791095e057c27887030d462114440824d066112d619d8b01076e0ed40f783b3096a43cc36183430d3622ba361c8e710fe237446d8211030e411c361880f11ca1d8c7ef837d0ded12d62f48029002e053406a801f0bbe0edc16182651b0223ac19f830d10fe12d409f8d8e91d70cec58088eb0d362362580c0d5004a17943658391075207e414183788b4b0cec57941e98b4a07a2487c90f0aae15bc443490f9116158c48741e9827e07a2433c029002e053443343938726292a212caf50782109257bcd4309a6356257ac4af25052b4e2698db492ab0864916490b871e2552479d041222921d61c1902690df49e41d444d9867a43ea262c4d91b7613146db486d877e3ae2289c86f10ea21bc47985150a2621b2479c50f15e921be2878ad315ee242c28785e90bae17942ef886f0a4223cc57ad2bf15e92bde2f485d70bca177c57b4af98c460aa243ac5110a2a21d257bc51f10dd2bd61d9900b08092bc635586bc957b081438b4aa5876e2af455284d189a213947764abd876e13366dc8dcd099a37423c5c5fd24bd0cce3558332856b0d5415a878b1fd525ae1f1846913623d8c8b84861a05621824aac19506e5218643083e10fee007c00b808e920f25ac74d48b385ae39f243dc5c50b3121864308029002e054443d486195e20b242f485d70bca177c1d983b5120e388c70f8e2908d2231c55e883f062a11dc459886111a6))) (q (q (ReplayFast.packedGroup 6 0x473246cc35102a923361d583ad17f9114e22983a31199234e22a930088a7233446984530d762fe2229c4c908a5234e22988d105ce232a42ac6e110a9114e4688453177e0b9c5fb4453895a463422948cd919a0b244698bdf05ce0ba45d78fc71719234e46688d1175e0bac4698b8c91ab008414248d3835213f40ea91b6919b2334468c2c902a9233e0078fa2919b233417082e317052336170918d177e232e2698bb291931e6c09148c79f1a2e0a462c30d02450fb61f68b5f07d630f2460c045029522f6306862487db0fb41f48b56917716bc2d88aa289ff041427f48ab94e229cc2ad8a7688a716b42d784531f7a22ac5d148b98b5e16c41fe8aa2886730048ce8bd2835306a42aa870f0dd106a621985ab0b5a06a445c85570ac2282a45cc5ad0b5606a4503856d14091bbe008802102a110ce21983991172158437785ab156522e645e86ef886616b42b6855707322aba219c5ad0dde10cc2b68557155d10ce21985ab0b5e16b455384af155510ce219855503fe08140ee918d187110ce3778555040a10cc88688b9117622f62d585ad155522ee2d58561156522e62ab85ad0b6222e42478b30917315b44b846ef8aaa1c3c37744338b5610cc54c85ad0866155c54b48b58a22147c4da48b182be2552457c8ad13f2156c4fa48ad8aba15d459148ab85d62efa229cbad17060b5c5c4443f8d061a14605919517b510ce2298433089610fc6144433986a10cc62144538b5a16c47d98453182e115c5b6445388a2114c5bf48a98b06414a453c7110d791b9638d908a85630d2c15886e50669228e372866691430d4499f489f808642e2283c1cd0125141628281650a0d227622d922491371dbc988489985d6362a44bc6c9248d225635486bc911b1c7433c488b9cf6380416a8d9e86630cc49c548878b423d0c89d486382ba057c431458981be22420edc589032e076a442d357132a1454553488180ce47ba43fc6210c3a0a9243ec71d20b9076e10e81da90ef0b646f7486b87323e72434c0fb00551ab6252821b2041141628290d30d5a0b0a433c6c90dd507be8838d3903dd2196063811a8cef15c433b4863a46e2292430c60f26d90f061e0808a802f005c47a41e7802e079a004c0170011056e00b815a8327005c0c9485f802e4dea42ec01726151a9e00b86a690a3005c840483f802e4e4a40fc01725dd1e5e00b92fa8f03005c8f24659802e44122f7c017217917ae00b86588bc3005c7e545d9802e3e922e7c0171e6d0c6600b8f388057005c01542a5802e17ba11bc51f2451037e41f8027003a08cc00a878101be217c1d1886901120d0442e40df8f0217ac2ec85e70bc2037c1a092a8846310541ad40df907e214443088bd0f020a940138233072e0e8c1ca82a711aa21e446886c10ca21c6418c88c901be232c2b48e491222166206fc2a710a2009c1cb88d511a21c643c0883f10c222f436082a50ca20c6446486a904660e8c72585cf118208d471882371c6e0d641ca8879059217642f08761119a08c43cb8f97207e037c46284150d7a11dc3d9c3fd0c491d862c0905284631d8440f823104663754013837d21261ecc24681f3118a10547204861871a009a428c781116a0cf441f8027046e08cc1d1885105ae38da42ec073192920fe1198237054a093c45d883f0665214615282310466093c19e8dd4907f0e8c01342ad855a1182235c51f08d5009610a80248767136c1d9482f8bea25aa3e1c2190f8520a610c890c8ff33c7c87047d38082294a3a8c68f0ea11ef6098882e8f6b02a486c47a780022e7a3cfc00118091dfe0008b548efb000461f473380022eea37bc00116e91ad60008c408cb700046134653800230da2d3c0011835168e0008c3a81eb005c14482a501e9132e1c1885089730854811446b84224ada0acc22f02b108ee01c823a88bf4c7415e442384221bda1b9c3e1258d0d5e1c287b48637084492543198b4e1e9a17fc4a121050ab62328589085906e600e801503710a2e71a82691951009e013831905160a9411b82331122093c71c82ad0cb5009e013819b11750a2e145835711810a2e013831b0516164446682ff09321df21abc027240e0c6a145c2ff004e0c6c14580cf12390a2e4608373046e08d418d8d77117a0bfc0808027054a0e8411880230466164446685a30e3a108c1ab83551c763a346fa828b0bee23f46948f7f195e014c399882d04323eac3e188c910461ad43fc88ba8847230411a8e750846349422a8e6e884708d41188de9046638d40118f7f195209a444843738efa0bfa1adc0f31e910bfe42f8891004e0c6400e801505fe066c04488bb054a08dc119824f116a21a4156807319250c6611b8235063635dc45e4027804e0c6c18c9087260a005c18d9087118217ac2ec85e70bc2425422f880c8633005c00a802301a6009c18d85eb0bb2179c2f09285212a117c40688c0851b00045ea427580022f72013c027046e08d418d8d7705fe0dca013c8cd0b4621e410a8237046a0c6c6bb88bd030a1dfc15283a1046208cc0138dd71bde0a34145827511a21c7418c878084eb08c400e8015054e217c448846b10d1009e4668879046e08d418d8d77117a1dfc1528233004e194c71c835b054e088c46883a90ca21c7419d856f04ea1e5c14881f10bd617642f385e120624aa213ac7bd0ec2207c38e8215046e) (ReplayFast.packedGroup 6 0x2cd674f8cc107ce3a924fac9f50e7127fe1b5854113fd2cce6cf84e91d2d056e062815a86d318d41b44b31808638944234a078032281a597c10d07bd0da61b48280965b1a347fe4b2b88323d22281c50308e20832594c10d07b9153e46d825c86731c2c1b283388883153c2204b238dce0f22590c06104c52c7e6f682d91ad11fc606587f096371324131450583c6141258ac4e909e12c4636782a4961f14dc8cd4b0d825e3ff2585cd0109a6341a583d2e91b852c166808d0b0876340a580d0e3233527be2cf89ef08c12bd657a84e709d23a7257acd9909c63692564c4e909ce3bca560c6b30d5e0a92552ce5515492abe31983c8954b126c4b94a97a6be1f0a529c4d31a9d281e010816c93f316c479649f586ce08324b6c96d13ea33141f18cc293eb0fac1f88ebe936b3a7c1f88eb2935f316c69583e71a59140e033850288c702a4231827e814f029c06947f184c6064c2e7820c8c6f0b8c6b841ef815218dc7f881ef085912ae3f884aa934305b4106499f85d6365a4b8c12911e925b67648cc907ce3b0a4b5c6a708a514ce08b810f041913b640d88171006201427684ef0dfa07ac299492580b249ea48ac9251232050c48a4925827e0504491490f801223ba1b9c373121d143618c850c923b4d04229490b825a05b21b9c37312162a2a1b9c37309162a7a487d299127924361b181a29217123c547473b80721cec01c896c92070bac6d548f58b620b0a477c6330859151e2a38abc91d70dc414248e99c5a38ac3718e0c8aa300242a8428786e20a1a116c009045906761f983c8833306740cc802a8a07140c85a48e79d2e05cc6da48778cb2046a439c21900f20fe215bc87310ee35aa158c2b7071a0ac2472d01108c123861b08f5291bb0a4c47648c5859a231246dc06500c20832466c2031f623ca4330847a89ff00d422484fe89fb016c042805909f9232e87284be8a87120c2a148c785b2482a45dc045082113c627884cf09c636da457c3910dd9227e058820c9103039c3278d568a9f10a421386330a9d21861c88ac890b717dc11e410d821a220242cc10d2171211e086889e8ff3043443043bf821a0efa3f7c10d219503fe08680fe8fa304344704701821a1c023e7c10d217d191e08686468e7304343e84725821a211a34cc10d0d311c5e08693088e1f04348f4469d821a4b62346c10d271118260868f1a8bdf043482445e1821a4e522e4c10d0c1117060868fe88b63043434645af821a43a2097c10d025d16b608685ee8b57043485d4595821a427a2a2c10d1f3513f608688588993043480144c7821a3f22229c10d0bc110fe0868f68882304347ab440d821a3d3a1f6c10d10b50f260868716841b0434106422d821a4e2490f4205a1de22ba0d4c60b0fc50436086840d035210fa0f9c5c9082104360f985fd045a0434224803b08a606a410283bb0f921de48b642058b62081490e822d03e60f8c1f78c20835308142d585af098d04361e4810d16ca46345bc410d879208b40f982050b620fb490e81a917362e5c21883e308d213248b587c10f961fec8da8deb170a2e1c02e810c89930f2446344c7880614b221fc3c903e623742638bc28353081402181a909fa04542a28724881b480c10243c989d207ca116c4c9187a103426487ef1879082e28f8adc83ff010c08a8f8501ad07ce10284c9181e0f242648c0f180e08b46008c17081a114c10585ab03fe16c45b6846103e61fe42e08bb2881b100c102422d840a13246078403180e0fb45b68c17089e17cc8ce8bd30b5616c4206810112ba19b47bb822d105510361f68b6d081a46745e98c170c56165422985ad176608b439c882b228e3f3c01b8bf105fa2e4a116d19d17a6305c31585f3045a0fb45b682050992303c8c58bfd119a10fc3e6876d23fe1804302828920ee2f2a2d6cf83007244c22cac2050992303c2298595080629a22cac4c9235a303a219c5dd0baa1892206c09d013610ca17dd1b508d246943e74205840a2d3c17d918d09d22d1a17dc8db040b08141f087ef0e1d081645d845305f60814136878b0eea20cc2fe85ad0b5610340d484fd0b2a1b6438785af0b62134c29686230d3a079433f9005187122ee2d685ab081a06a427e85950db20bec102826d0066114c21f85fb117344e4120440d85f608141368453085e35cc01985fb04821dcc7b787770e7a1cd438781a909fa305c45d83ed180218a445c8fcf17fa2fc402a914903ae1e245c991bb0202103245dcc1716da22ec230470f85f60cec3874205840a232c2748bb29197081446588dc917746745e98fd1180d0fb60d484fd0b5a16c48d442fb85f61aec17d84c9040a2f0c5af83ed0eee314c7e983a317f10fb661e820517860fb43e38c0f22d6134c2178431188e467c61743ed87c222ec1f68c2091bb2efc8c68b828993138426e84c923562e4a389d3230a22147c4d742fb85f613a45f1470f8e261af22a2c01908190bee5c6918d17d2134c5f1424b85e20552102c70f1f8e081417d85af0b5a1c3c2ff824b002612f439b93310a8a05c42698b9285f716bc2d6870f0bfe092c00984bd05f6151246dcb5b09a62d3a387c20503fe0ea410285ab035213f42d68397209e16622a2cba309d2302a17dc4530b5e16b44d084af133d04860908544840b3e340aa82f705f607fc10281d9035213f438785ab0b5a)) (q (ReplayFast.packedGroup 6 0x305e09882c6982b068c0864b4583a201245a2814d021e045c2064c1385263fd2027c0cd009d304645382bc981f0a8c3964c0d85ce3a3a1f6c10f07d930260548b83852e4b52561c2d71c01269e5618a0f134e2b0c0aa8b8318123812605c9c9215a2862604ca0f1186229c45982eb1b4604a42f088f497072e0c561caf115862bc40aa8885197a4c943d28ff50536006c70282a111ea22cc5b4c98500e624ca1c0cb6907012b0e5fd8ac3130925c664182d705d632ac4b88c6e910b1af43548884980f099c6364c0591b641d2600c5550dd12ffe8ec814e934f2bc45fd499b893e45724bfc99b12fe0cf41a189a69467182c312497f92fe0cfc5194bfd97ee2fee5fd8343067a261a5fdc97b067e28421c0c38119192fe6078929497ef26145078ac3868229924cdcac313360d045144bf585c20b74707499f933e37ea5f9c985141e01e45344bf19c0a0b9c7484bef82620b12439ca891536263450b887315312d6e11183a8889b11345ad8e9697db127424c894e86eb2cdc1ba4beb88923b1a5f4c4dd13712f9e7f88f4c8a7b1194230853d11dd2f5e35d90fc96772f5c1ee490396761182426ce8305aa36aa2dbc9031c190ace42685b705652f9624e92f085670acc77b844f1a9128fe51f932a960f2c1c2ce40a39cae39c476d80a31dc52f8e02281cb037e21625f0c52921a52f7e294937095b312642418ad897bb1a3443f4bdb90be1baa205c5db200e102a58ecde7147e385470880a31c2527f62698e2692f3050c0a08978936f0b9c1698df0856f27f415b48b5916a2c7428a89b68df3485c37c4bd9962e090a5ebcfe50ff10f361e68417054922c610088b0839f073c0e2820c94af124c52b4bd589262b82243cab1090e2a825e9c477057a19848f04bd1839a07041064bcf8262435258ac48115412c1e00483c889e32c5427384f0960b2c14583844308aa36ca5dac94f123214644a54adb8a3e49c2098c131025a0832557c9c70855290e3178633098d1be670a86f91a2928be5698dc4945b229c5da49c78c5e2aba4dec92b145e1294516496195b625824d9ca3b1486127c52049ad936626b44de8487138d2f363c082bc897b14dc25e4ae795ce290a56dce5512c6123c58c494995b61274241894895b725442428ada97972b4456b848d15a92f2692492e1129212344a74bc785a60b9c6fa4bc595c2120456d4b1b8bc22c6a5e1c82914c1082e28a820a978329ac50b834313192efe56b8947094a2b52592cb2511d92c5e0208b1691fb346447e8e3c949b125423f8a4c977b1a9c35e4bbb9da235740d38dc891cb176c2e985e311c92ede2ed85d30c492ed620082bc964b438c32149c193824d1c4e349c18a2a270258bc039007a34024b0c961162e124459243b795360edc54c4b0f88c22c3c23245d78bae11925d9cee7210a38a25d8c78108f52ebe7f284c8975b004c8044bab94e629bc28c898497530b9c84248b183f6076227fc3f109fd13f600c84fc8caf146445843f78cae0fda11bc219046d235e22a88d6972310045c84ac989c22b22439c52310e522b62fb85a08ae715cc456486581da21925d3c2151eb9228e1a788a296bb1a445ae44a9880212a20f4c21103d1235e31588d688430dfc2104ba187064242379c6f31dea35842248f1293872e8422389c297433aac2188eb293732e8427089b897433bcc2738db88897112c5d04ba58c6e445a5d1c3050f7a0c225ccc18521ad0cd619a92bd0b9d112e5cc844508963a7a2a9cfff0aa5214695e885097333acc74b84511d6111365ad8b99089a34aa5d0cebd1d3a111c75843e99d363a8c6988ebb1d5e20bc7544017802e1af21f2c3e91d2e0f947504b9f804e19625cdccb308aa33025cccb5b1d392e5e42e86ea972b2e54630843b18d12e5622a843d19d12c5658a902509e12e4e155904c972341e487284a896ef33bc0b88dc896932ddc53442f5809a0bd212ec25f16920972213c0b3084d2e3e46d8fa2971b0314065802a971710d466a4aa7a5362a62389c24f14c9145e3898517154e265228ec51d132a14845474aa78a2e146c5534b89933215c44c64b87828e05240154b85843a033c08d45178e26145c29189909707287c5c0c51f12f52dfe642908519852df65be826d04d6375a5becc8504ce325a5bdced31a7611547614b79888e113c69b4b7793162a4c547835713b52dd63cb833696e309b491983f107d70fac7084b6f9f8632ca5b6c04521812dae899824287d30fbc1f48e9296d309b41338c9c96cf07042994b658ff22ca25b1c67d0d7206725b0c22502350f7e9d383de96bf12fc7294b5d86de04c41634b2fa0da3f1459749a18a8a26824e6c56f0ad627323cbc79725f12d6e9ae8eb1089234ca5acc59908c92d5e66184e918e12d56019910896a3103495848cf82520bcc0a84247848e3cf42e888ce8e47406409144aba36a11a4255462d9ca210ec72d40a38c5a028c234872323690a0631a828095830a9456085b124992d3e31a83c8969b33c41368e2c9697344c2218f26969317448aa48678b2e219c2cf42f785e20bdc19a4b47801e41d2183c5b1060d18de1708636968b46ec8e54b41a0e236d259fd33107e24cc41f58b3d9b62135c76b4b3b88ca16048cd4b3986c20b042f191de966f1b4c367887e962305c46e5422d845a0f224dac9b5198110fe1e4843f1621) (ReplayFast.packedGroup 6 0xf8c1f88c88884b04a4387440f82e228ba069c4491e1e13546e540c99b56111c6d740a387c631d2000c0c9054e089c7ef867d0b86005c00090330c46149c323875112124cc2000c0c9002e089c2e1867d1fbe0a8c2c482c9072e413c1c680d30c32187c31185270d6e191c58387510002103c18583330ec62b041a282f105e649044e387a908c21dec0518d81167e22945a084e91b7d103e30c85890c3e19f400b86470012143c24740018192005c33e82270b863f7c29386470ea2034c000833305e61022000c0c9044e170c00b85270cfa191c3a88619054e162430f8009209e3f7c1cb86b7160e034c2aa82a3188611844e3883f0b62166c1c6904f072e005c287931f060a00043b88137084a0d0453f893514f2275c52e8217073a21d4572840e884b261c4c48993084a2642051c6270192089c2e1858121ca2b0c2178fdf209e0b2415182a70b1219b46159197184e22746c08b1d1ae62d048ad80a28b3744b4204d33104d63602069c0c91fbe0e348278397002e143c11385c30cfa0a8c2c486190c3e149c35b8647160e0024069840908c2271c560848f9422288c5098a1d084a286a069c0c9044e170c00b85270cfa191c3a882a31fbe1adc2c4904f072e186430f8b07071a19b42048461138e2b0424780d288130a9c2c480c9209e005c33e82270b863f7c1cb86190c3e1adc58385270c8e1d44204448fa25a1cda204d197184e1cda069c42f0592328498f930f16de034c230840911da00ec1ef862b01362fd461944539ffa1cda1c0c15d0dc9073e0e7859e86330db4439428193ca248424789de82d316240ce870e80d705a4035419f9d863b2c21d8ed28193005c311819f01922ff400b8c4326fe0b24064867d0b121adc0ce83c90c3e18640048453181631142cd82b3054e19b453e838106822632064c0170c4603240cfd0e50a59032633e82a70b12005c35b819d07920a8c14086230cda2d640aa80c926c6311c4848c5b1906330465189710076035e3158bf4819319f41538589002e1adc0ce8b590fde0554151861f0c320f2400484530c46302c5a4821f23b2488c0eb81c10192457c3e8873681931adc1e486230c3e1864153858901a2032422e890f138e20fc346852d0632035c0cf4b498736349c5078a7312662d24250931e96b3187c15385890c3219f400b86b707920024229862326fe310c9b18b590b36242454c8a9d21ea32fa5acc61f0b12186433e8b59002d311e4848cb2988b187c2c4861916b31adc1e4800908a62d62621d37f0cfa1adc2c4819d1f1a034a620c45519b930fe2748c7a9847308c50f4c3d83a641fa035c0fb00d52d3e5a791de9737285450f84a1125110ae5cd8c5a815f02bc2154c379ee20eea611c48f143130461cb859e952b0bf4819447195322a54247893881ff0b4c1748d8a81af043434e820d01fe035c238845c923f084c48f40d39832034a605c50f002d2fd62fb915904852fc61758c6e95871a3425d4a8385c20b346404a379cf20b5c6fe49c38602454418449ada26608fa4d3c9c31d3e4d8474b43df9bc638c41348ca284b73cc412d816b07be173a478c01b184522165108a230c7a285a3b8c99914460d04541434986921dc412048738c6a1b5a34fc4c9171d19ae1129144802f171400b42c382620b0a32acac31cf518965fa8bf08c27182c59444e584ce326220bc3c90b9219aa1edce4504d2380a1dac669146e03f49b44381911e287c44989291392288c5098655174d005e4428417076a005c1c08eaf19da2424608860b0c4a17fc714826d143e25ec510821924de207441c888d0ca20a845064381882e005c44283b507b6304430586250bfe139461b838089cb285450f849f14410f6e20b8017086622141da8909055233e466d90e3088e0ef443990630d7a1aa426984bb19e5005e4428417076a119c4d382a7121233e4153890919da19b42c482c919b617d422380170c4e178c320882b10621fec3bc916d191a3e343ce912d18ca004c63d917109ca40046738cf7111233ca1dac3db0c260a9c4d68eaf19da23c48968e2904da285434f83b4935b3784671869f912a2a8a1edc613054e25ec4c589ad1d5e33b41358e5f07b60ed2309c90906e633b2279ca1f1816288220bc4f30bfe44b47c688850de6188c309841711e21a7c61dc2231f891a7e2c482a9076e1a7c7a6441789e617fc202860b0c26229c4428f8d0de644b420b461389e610143ce800f0c261af220bc98d08c2105c954868d1ca530e670290851d3530de1508af11fe9263e4ca898f132d13ce279840515e23cc2279c885070225ec44a8a1b02be287c10c8623144218841f089a7059210142798101186e285c24c8ced1c523c4c98c8e5e986f0f842c489a7059210bc5d98d41114e0d6c34fc417177913ce1de8a21143624a425286bd0d3e13ca61ac4dd09c23662619c4ff19050e061c093249863074406c4c2f8446046a614c66901fa0a7a069cc290b62034a616c2a320e9304e149917d18260064158827e98570ac48914c29860a2d141804c27809230640a380c90055309600c801b26b20432611c0190346236a077c00f01dd034e1828ba3058e004c010812d0a66034a610d0e30551307e60f8c8f04ce327a60fc26d04d6377a60ecb5b055109f613e82a89197232c89b4c1b83aa46ea60cd2b12376049c09285332191))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc9a28705008a0cc41a883a30d7617141a785f185860adc261c98514d2296c53a882914e50cc63828045005a044423d82a7259217c49a2843326b6438c83c8331061643942614beb84ce36025f4c37d16b5130e97e84c317d21cdc1708a3e97d3130c3d5c453147e360412182670f55266e153898b132a265c4cd897686631c14022811108f60a9c9a2843302320cc41848305071a3b82198c11108f60a9c3828045022a4d14219935b02320b0c23292e711122fa4198897f0e6d2fa623292e711122fdc39b4705822a044423d8465054e4d14219935b0bbe438c8fc92e70232023c02d854511122a945f48beb0e0a2e8c5f68bfb08a52fb6507898514ca0d042294beb8d76394a198c331174908f62fd823c97d31aa4286489b8ef6226a5f3c51b20952bae2288aea82970124067814a9607024400b42d985b2483257dc29318263daa4abcb0312ae124457d4be5952224dc2528a8e86530ca412f4bd5842602ec0d84283819e30620e5c6350505052610e81df028e05240e54abd89262af454447efa49e1fbc3754b95972a276a5cfcb9f092a2f525cfcad5093e2b5a5cac49f13cd1b3e7308cf1263638b2231c95105860654367846306f11c5638a802a957b2a4424c8a8e94a7033c00fc21d003d124e2498a5294df4cc498d8d8094af183c98b4493892612545584a539532127c54d4a0180ce05b20b0ca69130a29bc28d816092171414485498f854e263a27cc4f916190c662d88319079123be44b88ef0dd126ce4e3896891fb138c6e447d1a01a4b0c3e841cb83aa2e7c0e547f98ff20f72167c9b314ae280416788fc936728044168443972a110a4adca5308aa134c77f484d909a26ca143c95b147d02c60588abd0c6a0a1a5e5c7371b02099c51f499197ce26425e2cbc50ade15b44f44463a382118c2f182c2978f17e47e04069846601a40154bc5956615ec4f24b8ba63e13ca47fc8ff25912d2e5368a73091a29d2520c3e71b7d14fe1738a40884f14fc2134b158c162cba56cd06f053e30a496f4a57969648520b0ca6d14de29940b08a5a94772f2c56c8bc4909b295c51d4435886a37aa2a1d3510a862c5455843cfa1ee0f3a168c84d1bea0b447064b79944615d450f491f8422247a593cbe320692aae5e389c894173ad41928070936f2de44db4a05888e31a24fbcb8b19bd26de5f58d3c8887337c66a844318bd141686985048d230824796857c8acb26dc3484377a53615dc559420586ee08144fb8a0b0aca281254bc71d0cad256e136933087d70fac91945738a1e2fa21bbc57306ed049e24a895a800b049c00240fb81f642ca3f8c39122e50a76318829c8edb08743f8425585b209522a9c0090aa5110621784408c9b148c54b464b87e24cb22b4c64b0c9a1db21e7cab3155615a44f240f78cd22c9c1e780f6938b2714285d27d0a1624f213cc09b22563fb413c4bc7870a288a5dfc29705512eee5c183c8976b123c78c402980522eea2afc1290abd2ebe70090851d2d157e913855f057d2d6605d8a1696930db41e443b7876e2d2424d8499127d0a7614e9294969324f424e8ab08783299c5378a6b14e20f045324b43930a29cc8478a648d5f1774357924c933f267c17082dd05c635aa4cfc99f05ce0ba46b44b4196820b741708e0c810309ac0404b41981a3802595ccb309a632ea3b8c7711ced254609882be8afb254417382e91ae90dde2be8376959f14ac7f949519b5a0bac707494592a2251456749739e9a1cb44b947818f023d220d5d1ed168100a60d5802895c307240de854492cf004c92e447f892a11fc24b896681ef03dc23d4951965625442508ae09657128c24f894e964f00ac07b8b2a847b44e411e49ed83fa3d524f5c8f11f45159e082925086ef2c9c2b38b42835b2cdc1bb41ab835606b4682484d909a0b941678d92924727ac49184a513d925864b08dab05b23a0a2ddc2150b752d065a08f2112b7127424c895a887b341421e8dc089d700d401f8c6a878f13ac1e34aa5839603ba4b9c47708ea03ec99c496589ea12fa4b0c2d305d2364a434c961154a21a21b7c323064a0dbc55e820c85a30b446b8486997ca2594241897281ef03dc4344b41a3da3c945814b3b8b6e410c58e4acd82621c92512c6510c9e289244ec751113a2d9429d8716928b25142528acc963b2f1c97541cb839606fc1064b0b9c2a39441348cd6960f17ec572d13904852aee1d583b11dc929fe78884e31dcd1a4670582d71d01157e34890e686df08341b78bee8783157c1e04a79975e3e8a4c4c98909c6385a26dc68d1ffd0ece26d83b2931338bc70c44db89b6138c4c443b387662aea52ecf0d09a63ba23f7c6cb0fdd04ce099915694830b4c640441f8742107a4f8c0bb020d270616092c30fdd26fe3dd838a932700ec68a420993260b4c10449939d0a0b5c7074991a1c63cc46144989899e3bb24c3c989177d16de4c385b6841727045da820b094a268a4c4cbed137d261e17382e91ae118ce3198fa091d730dc32044579fce337c22b8c5e91ab02c4475436d8c6a0db446a8724833b19f40ce497193e2290249acb0b121f13a46a2489f888e10d4760489d84062d92439ce97107f134c75647a99676006400d8c14854b42748fa82a48ee30b8c1668d8c8dcb1764375459b9ce639ba26ac0ad113d123e009922087d7123c1f58c86891f) (q (ReplayFast.packedGroup 6 0x8e0118b60810b10544f1866911da10642038977043203cc32e89e70e3a21e428f85b5102e20140c789d9067a021c04281190e290cf620a89e3080e19744f3871d12ee086428f85b5102e20140c789d901e611bc3868711185e033422d833d115e27a219ec41513c6106420388790d7e0cf429889e1095a14320a8c9db172a12840a843d193ca064c4ee83d1082a278c16789e70e3a129449082bd120225dc1de89e1043214642da84af09d90f464f2835b12420dc625289e7059f2794153892109420b3a19ec407082a278c198c6bf1f5d0b3e31189da83bf24842b8871b0326086c2dc881d107218f433a41938932126c0b2c9e702a30a9c4904147802a05940a386bb03bd04461a883a3004e1aec0ef85c5002a088c8a58151029e064c092887102210a960e983ec83bf0054589868902a1044609b833b054e04420edc1d3183106e600a82230f9d02c639c8371016218c4904411192f6044450d416586a20542088ca21143e350454b40dd83960f22061c53d08c203741e440158d76030c022804904462c54354804500920a84061872d0746013400a8013026e088c19d82a702ca0f841e583d121fa41b497c850906a20d3c31081e3029e1f440ef84b3054a155444485430221059602280490186003c1118fc5230d030e022804925f2030a088cbc70202044410482cf1532147c4c6411194e6261428f8b4281870e8c150804d054e030c35d843306a20d3c9b885c50a2e1a4405940c3808a1aec20240b3854e130a047c2a702220464059921d080212a41ea843312224e84047804501860e8c1a8834f054217c2061c0b3080212a4354923d022a059406182b3101a23dc9a683c8818706e40b280b301863cc4200921d09520f540478045054e4e8435489110866182c08c82a10d7a49043f188710e522e8c0ed884d173e0d0c19e89a8837305940598401243a12a41ea808f008a0a9c8c889110c1606e426e87210fc61cda0dccabd1d2d059605984a9112a02cc200860b24820454230934d08ca487425483d5011e0464323887113fe207a061c0b305422e42059c0c3069e030c35580b30d79030e0118331023202cc7aa80c3116a02cc44a920307ca0b2405983a303724dc40b2850521620ada0dcc0c300460cc408c80b31eaa22d2061d20307ca0b2481e8331018602cc01181190222045408081b9074615f4104840d117614144a892cb0b5d06e675d8e471d5e34c474d8ea307d217d401d83e313621f043e487cb0e7e469c8a3846703710f9620b83a300460cc408c80b31eaa030c088841d054e150c75783e5175d105e5168416883b229c23d44178662008c5354331823202cc7aa80c30046044408a9363056620341d18351069e3dcc52191e10a8a08344858417066229ca20bc6f9163a0b9c4db43318166030c08a936306a20d3c08c82a1207a1bcc7aa8bab13f60cc41e98087162635f2198ca5b0e26283a128ce5112de395a0dcc6431cd9030e01180c3016604647aa81b9116a0cec44a41b9867602cc45382bd02323d5415080c30166008c15392031536263450b8a610a862a641a18829176505364e3841681870a840614121872a0c22061c115101a0acc19d80b30046046408888a7057a109c0a690790de6480c37c833b1eaa2254090812f17d6030a0a6c111023202cc19d8023022a203415988a7057a109c2068121914e230c44a85e1134102ce1538403176e48f4011811501661074198880d08521adc15988f70792438c8e7935b037204648f085ad24061be417091fb103e10b45e3811117b21dbc3ba877b0f5a048455e891113420c2c0a64121962e2aec5f58885141a0d147878d5f1cea39846e5825102411076201881f00461aec08a9363083910b686c8bba883b0a9c219935b05422a6c4c68a8914c220a454c91011222114c0ea8b6c8663207c15384030046480c5e386b70d7610cc9ad82a120f2263450b8bc106820d0c53e8a0921ca3fe4179802d097e1eaa0a6cd8104ce22944ad8b3c81670a9c20186b70d7648f49ad8023022202cc23d92e70c9247749a09345155e155485888a90b160a9c4cd8abd24fe2e940ed8db5077229a2059c81f022a04640118403247a0a9c5db8429101a053435b80b31645076e5d28a6a829b0a9c2e18a991536263454482a11785008e01182a7080648f419881150a7a191c059c2a111fd008e08a846113de22c40ed833102321bbc01180b31eaa2f6c2cc40b3885a0cc44f780230dde22c40ed811902223d54310814d00421074059887f0d4e08344d085990e2e2c8c42f86950646229a0a6c119066227bc37780850046021c0a68111005604bc729442d93de22c40ed81191eaa2fd2011c5e7004610b25fac6a90b322c8c1d188a68ddf0a9c3774bed8c5609ea4f7c8b10b0e16040ed814d022a27bc72948b1822a1192330ce9d210a381a0edc111029a076c08c88b126e21982458c14d022a22c41d18895029a044408c81db0cc31c5c729414d8cc2011408c8111081a2fb41ca814c97db1984516c35116b5207e35d8b5a8ddf48f45db842c8cc3046408881150cc222ec0ea84648cc304640888115004e1bbc330470587c64212330c40d117616b40df84648663044423d91f90cc20cc4382840314591c160888119010a021c40f870d0e220e8c013802b025e1a5443f4331822211ec8718119054e) (ReplayFast.packedGroup 6 0x126c54f40ad815a0a740e584c688eb11d414e8476833b1adc0ce458b9de2135c6de457d852e4d522b8c20113e914d61d180168a4b0b5c65541938b62064a286c039228d14261538a2089df04fc0a089ca89db147c816802485730ae435744d5936e2dea261c5ff117912ce50384d486531c2c2648328864b0c9447a4495869e2bc2246c027172d104e0af82110ac6059409f867a81833e0c3bb873d0ede1fec01c8629013a104c83480c10a5e4662239c3010092074c97f42ed85da0912237c1a7004511b6047840126cd119e04784010121114e1f889b0884f0e8c18243ed87da2ed220ec34d0ccd00be39e802e882f17fc5194411811e3d62207c5f5088e0fc447543fb811e02421fbc0431c4a3d8408985ee870329945348a7714e624cc1c0898487e7009c5ed43e9a66228fc1348d8087ab01d449743d18bee26b21b8c07913090dbe84d87f6867b17ec17088b8862b375c16b8e38859f0e340d141df802a10420c9c36f0585046608c833c8303080410f83a30302076408a88468303016c1038201043e1c040a385aa82cb061c822410b83a62d42042c2a70121008e4bb89c90302279c04389e5021627a438d8219004602140b2892103be129403989dd0326277c07e8f491e5e101c4f190f70d7e14d40f686ac8327021c4f2810b13d21c6c28f8f3a82cb0a84042c18113ce274c32889c9010e279410c816512421294039888d0e9602120b2c18113ce042c4f4808713ca08644e986510cee27744e4816513b6008c0c98d51111a143c28c883513c21e441f4890113ae4d244ef419382ca276c0c089e70216021c4f28023091a277c1e880f31e5e43da0b2c18113ce021c4f28193105205920c9c08713ca06044f3849f07c2064c4e44181810e279408589e90e360b3c31189db0f8620743a382a7124201d410c82a30109054640e81f120b5042e4e4810b02a2248404389e50a3e008c43c80730302276c0c9831513ae05748fb83410e9e49c43d186f5063e093c15189d2862b21742f0419393b62484039808713ca147c10c89e70e3a4ddc1fc8fdd11020ef44e990e313bd06060858151124201cc04389e50a3e008c43c862313ce1c749bb881d0e8e1c9c0f890890682275c42f85e082a32484043837113c9042e08589db010e27940a88223054e279c38e851f044227244ea927f00f20d0c0c0410b810e042c4f282a713ce1c7428f8223044227244ea927f06860a844aa865702ba27844eb852907d1042e15389e713ca008c0c9848d13ba277c1e880f30aae3cbc4f140878216248404783d507e6021c1f289c9062a282425f8b2b068627547ef82f326610c564e489d313ae3fd41a0831487ab042c49092bf07aa276a1f9c10b17ae2482085c10b02020f944f08515004621e435d84c707e6188c30f86190122002448489e3158612bc67943f3810e3e22085c101010e2be404389d301ca085c08083e513c214540af802313b601d41fb89df07e6436c3aa87470216125c4ee91e313c612bc0488ac319750fce04389d307ca27844ed83f713be0404011887907f6125c25189dd13ce478c30f861913922c0c1a086470d6e275c2ec83f3044e2b043d489c708e90fee04389d307ca27844ed807501ca085c28a815f02161d143a987d902f613a41fd40878546279c11383e513c2057c01189c9010e277c07e82a11242085c03984b71fbe1714287852b13b6128c20789dd21c63cbc85486130f520d9c56c440f87720fec3ed87d90eae20dc0bd867524fe18f41cb89e8810f272415189e7010e0a84490408787ca278410b807301ce124408587410fd2415404343e9869e1ac21f2c5270b890cf629283cb13da11ea140c4e918ed059615089d2810b3ccc4e940238502276c042815113ca25dc0b289df0cba19944f384a3092a24844ee822521fa244482980f3210e1d84011850f13c215544f489e308ee057c25783bd165213bc0c18801100e40da0b2c48b09120592042c08513ca25dc1f285270d760fa4047833d13be4d2c7c68c19174a2ccc4ea8305097e103c998433d92ee02144f283e50a4e2784287833d13ce0a044ed864907aa057c5f387d70fb21bd441b867887d325dc04289e507ca149c4f0815f0a1e0a044ed892100ea085c1f489df04b3039c7ba82590e810fa619e866905510f9604285c513c90f5603c89c8867b02144f2828113b61924153865d0cbe24844ef89d301ce25dc03a82171eea1d043f4886d08da27841de852726e207ec7aa40858b6602144bb428192ee1fd4042c08513c904661e58118810b0cf428f82190b6605440c989dd0502279c1f2848d1242277c07983d5268227a45e29277010a206c973905f10060ef44f086a113ae0d341fe88a687ab147c2d9828113ce0f94490848d13be1c740c989dd02a21c344ea83d5180227241a180f30a3e08642da80851036417c3a989e102be08da1eac9c913aa0d0c93f80f30b6627a45e291a3010a417c4f04281854e1974140433d8a3e16cc1f489e7054e19741ea892113be27a438d833c87d3192438e82190a3e41621f2c71d0c921d9a1eac9e50a3e0864153865d12420a044ef80e7139201cc0858747103a137c2aa91dc867b3cec03989c882331c4429292588047008c043c7f513b5008e880897708de11cc33489d30cba279c22d858d13d21c6401189210946039410b807511e5))) (q (q (ReplayFast.packedGroup 6 0x17aa13ac08f002d06be13a81ae883f09d420f45a784ea209a2d1c2751e8d07de13a81f68aff09d4397457384ea1d922a7c2750e1114e63f68be50942128c55844f78d964a5a221ce0705ae39fa1b9c57313722b242718dd0855b25ec50f928914210a361b982a71bc1064e0c982b684eb09d437b828d0a72194c3cf84e9055909d613a828d8efa138c3cf42758d6a14e4329854f0b460a34399879f08aa13a43d3812b09ee196c48284bd04ea13d416b85a7210a0f8422144f78b5213da146c28d09d21e7a146c6b50a72194c2a785a30be616a43d3812b02a61ffc3708f450cb6241425e879f04ea13d422a82d30b1e1d5c146454f89ba1e7a0a9c12b02a514e6269879e89ef45c43f287790be615fa26dc68d09b6403427b85390791110e1f383fb0efd0c962938894855b458c3d34189861a0b2c0c44251882217120ecc32504a1037e047821d01be4be4150833b002e153c83681490d6e046c07682a71f8a3fd40ec80c30bb60ab20ecc33b02aa32844d98443178105261ca814903b1153e06f821d06760a8497c906d180a1d8a221cd1104da110a06fc4370a9e0cec06280cb019e043c06f82a717a2173c3ce839515e632845fd8829a45e29d22a7c0c50196033c08780df043a10dc91a8bd10b9e0a842a7443786762d6a0f9ccb32602320a04ec09d086e07ca40fc70d11ee3d223a4c8db0bcd05fe03a8217103620743a9874702fe07c411a457193e21d242b8410d821a461a409c79d0611013e047804e89a31c6483d437f86fe2e62262c5f720ca08fa19cc33909a21312266cb1f05ae226219cc4d1099906be0b78171035d0c96192844908aa3982192cd23088e3482191cffd06334b0c3464235842e42320dcc2111be502b609482ef064a02b406e8b49098e10940dc8323067102b614b80ac83730bbc26384250d960bbc094832513f21094505831882d319f40b440ad85de08d4056834f074e06e44a88b6305511fde1d180c88f03128c244895e8e27069409f89791339192e539856f0aae008c79a8a7088fb105423e43cd879a1e0221cc7131e0a10e478a430386a20c0a23ad0e311da11d2064cda9137603242088c7089ff0f841fd40c9902603246b58daf0bea207c67f845510861f2439f8dab020a13fc7e880071b0e192c57d87f71af5207e0648f8d1ad5032606489ba865301b400b40dda2fa0a4c00c832901b903260648dab07e24c0413686bb1b2d204e1f88daa900f0f9c9724801952201e603c8a208fef09ac46c8d968fdb2f94930893e8ae320f433a436985260da41d285710d3d132e88c84cb109604dc3d78b9306091fa604792f88e8b1d1499347e386a209123edc975028625f21b7c5f506de3dda2d0c5fd007608fc3bb88d308aa1dcc7b7873d0ede1f3492885a10fed1f6615380010c4602422d0c21308aa3ddc8ff91270fee16842bd871910ea43e488a47d78c561aba3e8c05d011e406a3e7c3a710b11eae4d5807700f2246a32fc4f50cbd1ea62238cc889f307ec27c465f897a008440941d9843e0762268c65f09c213423c9cd43034e3b0a3b6c1150a01022604780888ecf0e9c7e280868147028c1f88a408147028c63b47579fe223b40388b008cb345fc0388ff08b1f1b842f9862b0b4220ac0f4c7cd0f361a1449340f991fa36d2075c9910551021e04382a70d76236487e84870cb1021e07c802906760a84153898b15222a2c52f80eb010e2a3c1a8834f14d229ec7cb815d0f261d4c11b40878542297c1d0898b0676171488090870ec2163c043850f15262a340f4869b02ba4a3a07cc02905420a9c4c58757047203e41a581548eaf2a2c1538a911512120c32cc2a10d760d4487e86590165058602580da805305847c680288e8b2934573416194321d140b0897b143e08641538a210c9e147c6a8402982220e8c19d82a1054e283450c8a2112f603ac3278745096e287c38e82190eae023c00f80230052155443e87ed102e1e4481f886324a51d5e4bd82190c9e1d2e2918d5082c30d440b04745854e288450c8d4109121fd450a4659874619620b0c34f07460a843fa891102c2196658e85b70746009c09480150cb206e207cca8b1522297c53d834101d6093c07c8f968e730b0c15b47298ca208546a84715818a06ec15fc5cf0a6504b615382bf25ae270409688708a871944148434d869a1d8a0e5c543054e072a174c30b04c90ad6174811f0d0a0ad22ecc2a721d90ec61d885d88ae3080c2b8457d8c6215f22b1c5f5117d05962b181648e27111c57546778ada19da192c71106490186030883a8e03085448f46ef811e219212dc23304b51b96119876c8d630b2459d46af8bea23aa069c45501a5056e10e815a835b009c0d6436d8e1a0db234ac0270dc90dd601383748d23080c5e9455b8d7e156c2984485893a1214584467b9a1a4c0469546778432147c361467380462d644944445888e11142188f088ccb28fc0858988890f499c24342cf872a0b3a32fc4e114a9197632384c7002d195e08a80908c872c3c32145f1808619ca2f7c10524890f16014802283e71fec3e5805508d207cc1e243d9a0de30a41ec8ad88bcf0a8c53c45d9845e454a2dccf8f002d16ce00082a88b5f16bc75b84d31d3916be27184cf1d3116b6095912489030fbc7eb44718e320e1a14ec52f25d9072e23881cb127a120449d41cb890a) (ReplayFast.packedGroup 6 0x258a089c019001e044c08a8e250a8913d6297913a86e314e49bc89c483bf2364043412d825a03c44a8414b86e229a2043c08701e60a841d18223054e0d3c1a884b70166052c219873882971aec25b808701e60a841a7847b06a213d432b8223054e10340ef814b0222051c55e8517264113d61fd876688f71cb4308847a8953267c1848944887f0174044405980b2022221dd1210bba181c88f806315490f5e30584f507fa447c1eb801b1ffa175434784fb0c8d0dbe30586068653023c807401d801e007400d92cf10ed0306136823916fa0cec1708cd1018219b46618cc9088e010411c8b7f01ae25b44088ca4818333445ab8cc3047203041f087a916fd03065db843319a208e419483010252134c66580c1065f138c66740c1a2da1dbc3fd91671ffe130466383250a5e10ec060913b18ba1efc652432999a2138c2698ccf1996459c2d68fff198e4cec62e832501810a3605d8022845b4a8c0f7c14f0139072619d82e1110505ae74d8329197a023c757872102d6464415490e30b8a27120b5c329197a140c7028041120e3aec0478eaf0cda0724698816b1cda18ac1b780d70d5e050c0d282c907c202744b388c082d719b4702804102d61abc61c86291d523fc431283611165072633e866d065232f42818e0500823aec2fa8907011e3abc021846d1d460f8c7eb87c51ede3ddc7369213099211d487f8fd70f8a3dbc33685890e421abc2b1828d0c4e3aa430d91df202207bc345843e82d70ca465e83e31d46225425441258da21b3443f406580ca30b409280650c1a12541314125882201940e485ff0f4a05ac197907505360c9c092809d040e07ec3068233045a4cd20e4c60d0c0e04940e48065064e08cc32290e30536098c32e832b060a261453a8a0f14da1c24499879725f218cc4d38a6a8e1301cc2488cb88c8b019483a412580ca41d4306826302d61f441938017225a1c245e3860706560c2c144917d024a07240fd823321c61c5438786450e463ffa38ac04903b600ac22585c30156117439988690e2a3062399d255175d1c26032907505361834131816b065e1f4419380170c0e44b4195830b051245f40e4820703f608cc30f8623045a19140ed87088c8b2f1c38793630c8a37fc4d78b351f9a399c2698e6a8e471834032826306560cbc0b5830b20ea0a6c0e48327040e07ec11985d508660f8411693630c891c3e39991031bf919163228dfd1c0637b439183ba8c8b090c842876f1cf2232474c460787fa4902292c52519050726306806504c60cac16483270392055426641c985920194306826306560c9c7e3814f1a4e075451b84e3088506f60de81c9041913ae02084ea8be300fc01e923087ab26ac3d583d5130115ae940814f0191153630387568a0f296c53989330f1e29d227fd38d271d0d961e483650e1d064e1648193133d0ad67698e8d1cea372c15a8f04895725c4234c56b0aee296221ac2f3244d0ce61818339026a4bb434984bf20c2434c16343f587ea099c70a840f89d235c21face5109d235fa14ecd051b6a11546e5427f8a9a3dda0d4c7990a9d058e7bb83f523fd02766cf8d991b4e111c0d48c6f07e217d442187c90e7e1f040b1866d04fe35a43ce8f8d0bfe140c0088cfd0eca3f446cd8d85013a11d42be8d9d164a14f432e427f8a0e31ba0d4c163088e19b404784ff24060aa46b4916b0f821f2c3fd81a919fa010c2368d9b21c609fc6ce91b508d235e421a82931b0909fe2f8845b2202142a0d4c4ff088e480c6b4916b0f921de413f8f8282c7369c14e8d85035233f42238f8d1ad201040b18c6f07e2103c980862704d21efc6bc4163835233f414e8d851f1a35a4223804308da366c1f1816321090a762558d690082369c223829d01ad12ae0d48f8d19f906a60d48c6f07e212ac6c288d71b4d12ae0d48c6f07e211242558d690a0f141c5d48d96895706a4637810507e211242ff8afb002e1e746bc800100221d945c18d9b08ea12ac6ce8ff123361b5432341a9a406369c2248d6904fe42141f183ef0e6e366c0d48da28a0f1e7c3bf8d850472366401a8da70c8a1f243bc916d0a0e0a723bfcd99006a0da46bc82690f3e1dfc6d3479f9b320fc46cf477f8472366432287c90ef235a43e98d988c8b17d41dd8d990a0f111c6cf429d9ad217ec266873715ea0a744828d9c853b1a6c39b829d110d058e4cf84cd0592058a13fc99f099a0b2413f8d8511c21cda13fcd9908aa35a42fd84cd059218ac04d869b0c8a20ac3e68bed06a63d4c39b416386c2477c0548b390bc609fc162923f17de004c0b185330a0d1df624f926e863f093c4228703063d1d9630587b28eaf182c2e4847d1fc91cce01d803500823162397c72f05c22fc2397cc8305c631aa243c487051901a6024840d00d100be08285f724021f743bb8007005d1c2e72f82671c511c262e1852c8def0a9c31180910cfa1c2c32e46b582be49d215fc1c30196031415f4697854623b212cc15f042e01d424582588a07480c00b43d9897e43940f143679e9a0f6405a842d1fe20d9c28144c58c520ebc11f84c50d2e1dba02cc05900b62a92346c817103a1ebc3a3911106bd196e5868e5289df13bc3ed465387920024557461580664c4a2f9c6df19e1154e2a9918e899302a486e429589923e8a13fc29504fd17ae196861504c6006c39245a98b12)) (q (ReplayFast.packedGroup 6 0xe0c211421f803e2aa44cb8519174e206c3a9815f150e087c53a8351071a0ac45ad8a81127e28841a0807321e1087e00f8aa9132e1464156835683cf4dfc53a899700f22ac410f8ab5055a079a10fc21f26fe29d400f8aa90b4a164c579886b07260d3c5568a870f062a0210fd37f14ea0df48ec821f240e2ad210fc33b00f22ac40f3c01f1552265c0af87ea80f301e40dcc7f5152101e68519285156a008c0dc8079155906e64cb801f15521d848f1893f04b22a8203cc997003e2aa435f80790825060624b8a90828f0f345d8401f932e06e400f814726fe077c53a8af30d362ad20a3c3e51562007c5488523043206e449f853914424dfc53a869b048e2ad40bf886b09be155c556401f87ca06e42c485291442140c9bf8a75048e007c0a384010a022f845ef83d30a0a0aa402d818103ce0dc44454147803e06e41f2852926fe29d4281801707460aa41b8937f163a146c2db401f837214a49bf8a75043e140c0478017069e051c1d182a1056e007c087846283730f945588023051e2ad42ba82110cee147c09f881b10321d4c7d38875150e06e415dc69b14e906e6011813f05622a040dc834114410a3e0118211051e29d435483510d1e228435e8ab1127e143c2948539121215bc235815109bd0a3e14782ad86862882147c023051e2ac428f82c9027a08b41a78a8102ba06e41d190310e9e15ac37a87a305a60c72147c2c9055a2a0419f822d029e008c09e9285051e077c548893f01b2024403a823518ad0ab6156837d069e3f7a156c2c9029e008c09e87f706490a561c7819a848f0d0c4cb4235851a2a6a118c6550a5e48ea0e2c4cd05c20b32010c0210022088c047887681ff03fc3b841a186ce438a0cec19d24060a8c0ce8001168e1e720cec2511fbe089c0ce8591096a44042c281c50e9200020cec2270b86089c7ef82a3033a4e5c1c886e7000223c414a419d9fbe089c151819d03420e6c00082310cfa30142a083050bd61702118c00103db03bc83a41a1844e0a8c36a81a10d3e00020cec59d2202160400082271fbe4a140f685350b1206720f6c8f10bcd06de7b98247000102ee10980bb09a1067e0cf889f1d9a10c476341b18aaa06c40f6839915e606dc2c88a1d0ab2287a0f6c7f308d106de10f81970d460ecc0ee41b18af206c43f989d0836310bc4e641838aaa287c11a818303d6285c2c381b1016e06dc49482a71442350424f841525ce08c40798a1520be023c3078223165d06de0d880b7143e07ac50b8fbb184506c65118a1f03d6285c0118215036224a425084a518462854510841514a20ef41e58a1b0a221b0c40d881910063e9c35081b51422284c15882ac8363288c50f8023042a25ec09f851f0cee06c440c833b1f4e2fa40db41eb893612642848928830708d40118a1f042a15540c1892903d6161c50b8673090a0aec08481ed01ca214c506871d0546288215dc2150e8e20742af41eb944607ac156c69b141d07ae50f8183046a167c4bd80231446424c40c8fa7042a22442aa813f10ea284c1c682b10daa0684857807114220aec1a8815d08d601b448480170a524a4c20d887e830708d40118a1f042a1554153822312f6288443e88191f4e07ac5118183141e04fc43a8a13071a28b20c1ca1f054e288438e897b004615541c2831b027a12e405b81830fd221c427941eb943e15541538a2110fa20647d3871d12f6161c50b82ad141e0dfc2c78a1303d60e4421b9252855b4cfc1a5833b055908d60118555143a08d449486b512f5163e86b813d06fa214c05b858e8d6b287c1538a210e3a061c09f851f203e20647d390a7260602dc1be858f96b6088c2218028846b155450f8023143a061c2cc858f144212947ec86b506fa20743a382348d5b129423581f10d5908d6080897b0e1e2854484823503e211aa387c89117b51bf60b286fd08891ad638e84850971163e50f858f0942188c50a458f804616642428a1d030e287c10a855512f6147c26f88191f4e475c1be848c8abf2e0426f4485827e25ea176c96105da16da0b0c0ab02c1115e22b84848a37066c056855e876701249bf8b130d76074c1d9448598ce310467d436585a6163a0e6c1cd06ca005a222c5150d69096628d82588873111421c42dd892e121207fc2dd01fd1b9608a8f8e8c2b188c1fd457d80821852281c8d90a0513e633e857c84b7081c27c40b183f202c2033c06704b5172e06286e4882714542094377885e0dda1b2c115166103de2e580f6865b23d41968364859b0b341718d668e132b840774617982e0c0a142c297050a1b1c1e441b1903620643a98fa702fa07ac0d844ff89fe185c51446d19f9a09c2366c0c11909189e011814f0c4d1a3e1cb8ae88d171fc485586ea8c8b01548854633984221a2313c71301390f162db8a6a83c307841e244d18c7a1342312c11501b1186e26e816a8c2339444528ed48c0f148488745ad8c6218d42634563844e40cc2e14545986a05aa297c2e10ca9145e28b80410072350a28bc9931c29110e0478fc48393072422143e3800232cc153866d002e330465c84470a5e151462d851707c20f8c65a85131655151666082a71966000465c852f1946111c336848f1f1a320c02080d705923c64397452f91ba20448be8cb7196a465c4178c5a8a2f328c01d87d7198113ee35588508917255c3c08b190916) (ReplayFast.packedGroup 6 0x2a7454c80470aea080c4748ee900e601d498040d5802a0d445ad937f15d2009c07580d50b3d03ae164887f010e060c0488c13263d035600a835106024dfc57480270baa16c45de84111f764b0c14d8b8a810f21fc154890901220a248f5401597fe035410486bb0b8a0d3c19d8015026e0e9c15c814f010e24cc5078a65130a29cc10b815d00e605e43a787550ea61e443d187470f0e206c18f8f7504e6296c536824d054630a47a68a750b5a02d432c84151ef6479c4558fd8810f1aec15c814f0676021c0758380802b00545ad40d581aa2ffc104c51b029d035669388a3002a2c742b286bb04120fbc2e283a70572021c1fd837105523fd4246828f1212297c53d824f01a90dc61518538810f188c1548371010e10140238b2708c9021e31182a90c4218748c88f311f721034500820d010e30a44e24087852e088432e40158d76009c04780870446005430e8405057221dc5978b130d110846108801e878325145e483fd21c50efe4d380ab26c50e4e1fd8016870b17dc5b5437f8be235b21b3cf2b19e10d5e5888cf08687335c0b88db485973bac94e8cd71c2a39447448033061a0b2c44d8610867f33044168e4a83030604643433799ca4cec4fb431d8696185a18dcf8704850b762ee85e30baa25aa0eec4e901450646328938082a3405c35e40f7843612843e181510c99034606880fd0cd203dc7a4819108b60772169c2190e950b468cb88f8859b13744f942c185ba122a15cc3b3029d0a764a083411231091e4d18341158906fe4d28341158d052e19d872f05c20b8c6b783e71ad9043608688d915e5043627b81ab01d616440a582a915e61aec1cc84331f3a493c3789207201a4dfc1d3834f037e10944c88b1d021a14741e983c082970e640d5829d055213dc07585910dd61b1446186b126fe0d3c3f78991048e007c0a58a6d14e617b4499429d8d762bca0d5c5890dee0efa075caf307320d3c246859112ba06ac2c9839301d5080e2f98cee83b328e44968491147905ce7fa82b90b52178202dc1150991011e12881ff08ce011c047880d00b62edc7b0817280b7011c406808f00b6178c2808173984210a202dc2d300b6011c37c84030de62034047858902e640f40ec887f14864d8c13382b30406138414e420397c6060a0b9c047101a023c2c486210c3a21fc35585010c5e194a02dc4030a05011e04782d10406011c0448709008e022402d808f0122080c3e88173082211b49b883f3116a05ac7898ecf059a1b84522417386a205ca101c17306a2023c023841103c205cc236920306120c141d281310406434c5af420386120e3418288a70e49078610181fd10b105ce023846d011e01b47b9817305820c6c87183a3074e0c742db8ad515ae251c55b865103c10c7680d8f510b562334492431b811e46cc5688f73082211b418d42c19ee6011c208846d011e01b48d982c1063745d42828b5e85832b5456b85ed128d078607285e882e73dcc208808f131a46cc5d28ad50a3e27ca023c1e1011e02441f08411131a011c021804506360b0447381731b9634146b888d306864212160c08f01220f84208804700863b9c6ad8e291e260b0446941e1808a010c1d181e1008e219c1d1937f07890c6e30d8e9685a7023c168c1ab080218ca160c2c107c20224023898d06862eca166ce5f04ce140c71442c180ba480c38542bba1ca1aac19b852d03f6170a156caab141d0a3e50782598d36288a123c2d1141d08de92b801e846b11242f742218c6a235210fc5810b7d08464998a730f6229b20f3c04501122b847a841b9830a1b042d34187808a022427e8656830313a4635417d917a4c7a09ec84d26961d12073c9c3058101e60de8f50804b317c5028f92803f02340128a9b00f215e44cb813f003e2aa428a821102be039c574868f071a2ad454388750eba1d4c0bd813d127e4afc400413d803e2aa44cb815f00f204fc1088515011a039c3478ab5004a2a6c2bc8ae9071a2a1c43a875d0ea605ec03a81b881cf023403c8997027e007c5548515034a009454d814f01ce24fc06c82351a1214ac0c08d0481cf29d40468079034a265c95f8a2103be0d0c116408d80f2069400f8aa9132e057c558808d1442039c53a8343046e08b43a7834f0f460a8454084d914c5039e0468025153601e42bc8ab1132e04fc00f8aa90a2a08441a88b5b267e0e3455a8a870d863ea443a408d9562009454d80790af2265c09f801f1552145410881a5127e0edc11a84df103220747d387471f3e2f5203cc997003e2aa4011937f14ea01e455a85910b4a21ac5798ab1155a0d3c540851902be08dc7b2808a80f3008c9bf82ba804b007c554899700f22ac428c815f03ce008c10f8ab5004a2a1c1c88a4b0aaa161c55681870786407c40d88171006201437e4025843e2ad40f38023003e2aa44cb8079156214640af818501ce009453a8397048e0f0c5568587011900960f38023003e2aa44cb80791562146410c815f027a00943a982ad02f900960f3802300f22ac43ae802481cf079c011899700f22ac407384ed14e9039e0f38023030a0e7410f8ab5003e2aa44cb80791562146410c815f114208841cb893f03f2091c2da88571036205c0738803100a2a8483586fd1559091e2aa855d0dda1b24556421f83ce008c00f8aa9132e01e45588519174e20647d3821f030a)))) (q (q (q (ReplayFast.packedGroup 6 0x17dc02a83a31d860b9412187750f760176370838680ab00c470a8db5007a00e431585f71d2e0b7c121876f0f9a449c13d8d43012a162402180311c2a36d401e8e9705be090c3b7879b0ef6069c16c8ee51d1204d4015805f00ba394413386110616078c0898308807300c470a83530072350c02a811f1d2e05740d38ee51ea644dc04d826d035b099c66b91bf1ca1026e1858031061238546da88210eea1eb43b7877b1d2e0b841a388e70686026c773811507ee0ffc30841a789ae36d20aec0391a86012408f8e97006238540ae826d04ce335c21f8e50832b0124018847322c23ba42678ee482bb00c470a811f1d2e0b8442d87731ede015401c8d430c5605741798ec31f9e06c42398ee882bb00c470a811f1d2e0b84507411f80aa00e46a191c51b6a01541a984d71dca3d4c1a59136813746fc1a1405580623854744809b1b6a00f416a80391a860d5476183530d0a139c77481d700aa0e8c74b405586760c1402a839a813700e46a18355168a3b0a02ac6d9160d00e61a980311c2a01546da809b1d1204a401c82ef058a17742ea811f02470e8c761411f86fa0b9c370869514ed00e604d8e8900aa36d40188e15007202dc2fb8e9705c2090c3b787750ee61fec4198f6f109e3ba42538ec30dc24c540ae8ee4813701546da809b0062385401c862b0bee08a416b871f0d0a090c7e68ec30ede1dcc3bc82890f363dbc4278ee923623a5c08f8abb1dca1dac1d888c50246180402882e91ca1047e0188e1505ae1c7c76180551b6a00e42fb82430ee63dbc4278ee903aa008c09587770e7a3f341448359055602dc1a98e97023e06cc10782130a1a10bc40685370266222425e85970bba3d9c7aa860903ea197c165411f807217dc16b82430ee63dbc7e68685016e18ac3af8839023e1b640ca8641085e44bc40641958ca23d0208fc5f715c901560188e150bee18ac01c809b05d63f34838828900aa3b0c41087731ede213c774876f0ff602dc08f8e8902bb24149768edd101a13d208fc0311c2a20843bc87770ede0bac09b82ab023e109c45b411f80623854175879b023e4754185868504521cac3b5825500a218041328e5080ab20843ba87bb05d61b840d3838a8063013c0ae81951d12015408088d91d2e06b4728830d118e1e8439a80312406335a0d6c1951f1a015419492f902aa107481441958496013a02ac04f00aa05768d78db480ab3e346a18037009e057415482890a061e7490185ff04961d940088cd71d123bac76a822f023e0eb402a817f1cde0a5c86c865c82ff026c3c691fe82f34764372415d91b23a5c7c6866d1dd63efc0bc8edd101a0a8c7c081b71056413c3cd802302fe1e4c0ae417985463efc7758e971f1a19b447681b71cde0674827862b004605e4320882b0f3605fc761879306ca36d417a8e8882ff46bc1788db51d12231c185830d04ba39420bccf8d085e0acc0bc8c111d8505e67c68d4308de05768968db4828f2414159412f82ea06ba07fc5d9131903ee1848305071a44da075c6bd0d4a225404781e1074a196a044c04501de0222073c9f3059a13846da404f802a013c1d481fb03fa01c407382a301d6055426191d3268a0c0c3b1829f06da1722075c04f01ce01c45ad8b030a1e0a8c1fd83a9041e47647ef80150612267c25484ff14d2007c011893314e6283c4c2877d02fe1c7407b86cd034e0bfa073c04f075207ec00a80e70ec6199c355860d1f46003c00d80eb102605a2075c04f1839039e027807107f62d6c7fa85b280e3013c5ad8623055201c445186210c46013c1d481fd23b22d6c01380e7002e2ef42dc804711ca102a073c01500e20c0c02788a301fe188c5ad8fdf07822fdc59940718c421874013807101ce03ac95591370cc612543238529024a280a075c04f07e647647ef8015004e394c208873709e216640928647053610240c140e7809e188c60e40b1a6aa191a038c04f0c46188430e83a903f22d6c00a8027166e0de4038827d255501c63118e53177e191a027c0150d760d3c1a880eb00e2088c15080e70d760d441a780150162394c35d808f080a188c35c8027009e271c52b8bdc809f236435d808f080a4afc1f9861d0c461ae401380fb063221fc2d68147009e294c377845d184a00ac061810f025d051e15b882914760ad207dc26f088603cc07d812f171a2804299869d034614ec1b940b181ce1ae40138375035a2cdc10080b1052e131a038c0150d760d3c1a880e711b2051c1f98e5306e6078c2e2815d00e206b40ca887a82bb1aec1b985550c460aa44c8821081cf0d441a786bb002a23640738147856e03ae0f18e5281cf077c1fd83510d76005427f8a69126626143038521187d01ce0398a1681ab2da45074015a25a0052043c59f0b3211847dd841b0d4e030a00ac01506a24dfc60c80870fb20a8c0f64087802a0d445ad937f15d20b2401380d507e61bac92782dd0fe245bc36382a923760a1429c808681ab00541a8830102520ea40fe81fb03f22d6c574802701aa178c07580e7008e051c16386d3212e18c432e41478bc6174c2ed937f092a0d34355859f117a271c2a885290aa6081452e40e78bc6118447289c7212e1aac07340eb8bc6174c01389c50a72051c1db40d5802a0d445ad937f15d203544e28fbb076d035600a835116b64dfc574802301aa0acc232898d1272) (ReplayFast.packedGroup 6 0x3ac2091c003225a0622088c0031d662ebc274844b26ca076c04e40a1970e4b3201fc5a100b100a6047860d00c230ba013c027011e00a465c800317f62d6c0918bf68053000c50a8fbf004e023c67881d104460a841d181110052332463b80f308f63f1401f87e3191625ec050823f05ca18f43ba813f137d009e04780270592000c0f08123828210bc153812319e10786013834b16b505061648d7319160bf41404027811e009c50a8a0f0746005c28781d112f64afc2948a1f14360864937814102be40ba013c08f004e33240aa8c8b00060b9c6b980031f260d9c4c282bf054a49fc63b41d58d6e0a9c230853d02990746153801e837f040436741bd811e4c7a08ac11505a106de21782a7077e48449b141b189d237220d7c00309d24b720d3c1a71bd106b61d98c18835313a46e541a791da38820c0ca091fe905de0ee800280b3060402c83d715ed01666a680591a2a05dc6a186bb1a5e06542088c62832b0f9c32241819a8613746ad40599a8644b40ca4045808a01620bbc18102ee10446ad418182ee318c0c081a71a5e05c46828d151a5e350c6ad81a91a52138c6ae84a7002906a61368d43006a2dcc342833d09c62bdc6ae843b09b635340408d210352075469d86e11abd06a60779336834f05dc35d8d5a832b13a4682418191b2318c6978171225a34120bbc4dd1a8504169988105126903ee27484d31b8902463bc8f2280e32f2c0758071012203ec1fd818104ce32642748c6c81f709b41358dd881232f2c0758071013a05dc048815c80e301c404e84e9032903ae87284bf066501c65e580fb17960c140e2807101d614ac12381bf07ea129414e80df028903ae4538017112a2cb400980ea81f703ec1ec41958a8a100c5b7418989d202720bbc09d011e05762748b6e828b2fdc116413590523282097cf8d002e11e497389730e22183c1fe924110a210cc2998ba30f7a07141f48a0e824722141cb8a0e823f2d84076934b0b02118429e91f30cb9044e1508908821301b45b892548153000c2fe84b114fe03dc05483d714b903de271800281d3134c2748ceb22c231da06eca4323f502a60808e2b100e3bea050c08f07c204049808c8b248a376a04fc03b2371026e0808e011a5e1cec7534095867e3822044c98d027e008a03dd12d0605018e259842c80bb01ec02e806301e63fda03dc6bb23e201ec607800080f7017403182a901fa3fda03ac3b323b1017601e91d906de06f202ac07501ed00e604791b280170e8c2db4007969a3aca001ceeb007a000c7378031000e002c34286831d123b944658361009d00c61b4804e801700c470a803d1d2e0b840058b07047a00cc0d6400b800639bc0548c09007a3a5c0188e150bf61b8436f8ec31dd20da43da81d71ca2191c9028ee719ae05dc99480e702024742003c007003e3bac0188e15007a3a5c17080031cde300c6a185171f061dbc3cd800b0dc21b7436d863d1d860da472882670072015476e8ff106a60d84744830d04ad01562fd8229075e13142b486030b4500e60188e15007a3a5c1708f830ede1fec0018e6f18061a143408e890b460d843278ff122e23b72005ceeb0062385401e8e9705c2350c7c187751066145c2fd8b07262a173433f86851dca41a4744813500721302003c67d007a18540008007001500f61d1804e8073203429b82b2801719f40018e6f22fa0da460980dd00323b0c8ec868b0559001e66b80031cde00c470a826d1616037474b40039dd600c470a8039007a001c66b800b1d86015408a805d1d2e0b6c31585f70dc201ec3e6827b0006025412187750ee61eec7b783891f9e0694217907e80f71b843dc882b07123f3c0d2842f0c4901760038cd700aa00f41d9808880ab002c7618039006238546a18517224e1f343b78f228017001c66b803d007200c470a800b1a86449c3e6876f1f060b240f3400b968a00f2003c03d007218ac0188e150bee300c019805d1a86026c74b826d047e1dbc3bb87cd0e6a09ec0038095013e02840058ec303a2472c0118101025e01ea005c0311c2a00e401985f701363a5c136823f0ede1f3402a862b04ee19443ba87bb0f361dec01e805d1a86300c16d847100163a240948e970062385416d80330bee09b411f87750f7603a43708389034a3c62005c2db04f6027c005800704ee249c157818906221a1c0d4829081d33a5c0188e1505b60df401985f704da08fc3ba87bb0dc20e240d28194813701746a180311c2a00cc01e862b0bee026c76180e905920bbc1218e8903d21dba074c03d00ba350c04d8ec3076601240188e15006618ac40a82e70ede07a479f8e8881370be415c405d8062385401980390bee449c3e6876f047e09b404d8e9680ab00c470a8033007a00e4315805504da3a5c02e8d43224e1f343b7809b902a048a02ec0311c2a01741c282c905710176370812280ab00c470a8033007a00e431585f7047e0f44576876f085e1f34893827b1a8602542848c31187a3b0c3718ee8807b00e431580311c2a17dc6da803d00aa335c02e8e9705be0d0c13682430ede1ddc3ba87730f9a1d3439a87ad1ede449c13d82771fd6001c00580e9014201ec0a28213083e04243a087430f221f9c04d86410c7e15dc22c409b8a860c4c1a3405d9b6a00e40188e1505d620843ba87bb074601747614055806238546da803d0072)) (q (ReplayFast.packedGroup 6 0x13a40648041195a0b5c84284dd09a625b40348ccc8083330c6648cd1088e01e465884e9019231742fe80410f821f243e287cd0e7e3dbc0568ca50a1a04040b1407d8d26459a020ccc31992334462e85fd008226c4240896d199a134c4b28cca8093330c27480c90092074c2699161199501e60608cc305c235cc26e84e309a613a44b68ccd199e332c21d80c880d310ec665406797f60512032c6e5002d01761cb804e80a70a9c002808f18763502028c08f187500fe002813f131d00d604782a7269602c487e4033800a023c153813c8053375411a8dfc804f3e3404782a104464be48368535235e05541ca8027005200cc3ce8013011e4404153811f04463f14150800512224afc19184090e8900ce1d1809d26c600ca00ac0151d3d00ce880808f023e0222014c25d171e1acc17b4027811e088c08d80ed1f8a0a840ea808f04463f140e58004802b023c0808cc1248a392a002c00511b2000c00a8005011e322c7168035004e1be415081df074600a41f088551c19009e00a8003004e103a014c6290c56069a013c1ad00090056002808f0006009c2178029022e00cc228858900a2007400a8439036202ac05082b8802b001400a8027006600140478029022e17ec080803f0d3a02ac1938337105a18b201fc051000a009c0018029085e036c024803e80a30014013803300061144014842f076603140d8803f835e037407d4033804e00a4001800500660ecc0d44033800a023c0138029022e10bc2fd8239003a0a840ef83a320ea0f8476982e7037d00a62178005011e20345218969185d009e0018027005200cc00285fb00820eec3e4873f02020164286808f047202fc9809085034a0b242db8b1d1ea202b4190828a805300142fd80030082009c1dd87c90ef200a49d682b88053000c01385fb00820eec3e487790052090a019c3a3000900a600283a305d9009e002801587c2077a002c00300f20054013802903b600cc00283e701ee3bea014c0290029001600a860d00c2009c00180050bfa026c03c8083020201943c480510b963062019c72d01e2098408b804900d2019c34e4027813600540028079026e023c00180f7006233bc6548cf103b600fa00ac09b00f2023c01982a700a6326c01383e101ee33bc0ed92f908661d8c03e8caf086a0052029c00300a60f9c04d80790066017403f81db022e30641418efb0b861694255407f8066023c02e8053054e0f84219807f00060f9c04d807925f21d8c03e8e8b086a2d6a03ec30d14210176029807d006605bc0ba8003000a010404d8079011e005c0e8810100ba03bc60c814f23760164164878b0eee1cf41dc823b017a026404b8081011e005c03c805d00460f8403e803302ea04dc04182a701ee06cc1be830112ca166c5db8ff717f2044c85b40818eb21d7c2bf88390df61c1c33c407f8006014c1f3808f002e39641eb84d31cb9014e00180050bfa026c04780170066040402982e10f12134c02880a92619014e00180050bfa040441640058106023c03c82a10446014c83a8c05001e41b40dd800522c22622029c083011e005c0018c8b006a2ee404d80330202376c02980df07ae0fac70e807f0c0a02043988df50f960f1c25f40df810627f4001409b8106023c98f809b0066037c0778079800601e427480830066023c6b8826d18ed01e603c808f002e000c07483d701f503a604781dc80f32854074842f0542020c03e8003006604041f08027178e01e40b892db248a014483a8d7e81d3020c03e8033054e03a403c8885267e18dc50740e9811e0a8411180830066037c98f801d20e9020e3ce800f0106026e15090748107023c00b82a70bfe1d947c6912d000600cc08080e918ee2e746df8d7f01464c342fc826b010248646c9843d01f6241407c407d8136020c03e808f054e005c08480ff24b617fc3b2410980fa023c08480cf25f241b40a481548213023c00b850f00fa07441508109132a008c39489828213023c8808f8d023d020e7df809b011e020c00b803301be01f43ce8f8d0022004c4c5808f04463f14150906d054e075429487f5131a167c1918440813701f499f8154810701f4001808302122fa408881230006016422a809b0565048e7c6807c822300cc2d2842f00fa067c0b084d48213000c041807d0bb203a48968dca81d313a4001409b952a06a2041c1010106009a03ec0030066023c08080170bca0444087806500fa037c04d8cf11c5a2f1c0ca8b551dfa014430583fd02b60f7203ec111022e000c04782a112f64c7c5e3872d20ea003c028801d085e03a40018101021201f2088c08f20da088c1508c05263e25ea054d11f1cb9026e2d280cf01fd01e6047835680cb0b245d291c9168100ce091808f002e0a9c219806500f2000c92a80330a2620fa019c08f002e49541b7800307563acc70085f7197200cc11481d1037a1d8c4bd823f0ede026c08781170a6602a432482d3143e170c0ed8b3281532844721864704422d7414f8e691cf62834315868504a5026e7598e010bee023c65c936301362ccc054916710e501e604782a7082e4952032c08f002e0a9c0328f8d0f3a17fc8e9934526c600443b285c9057a14f45444065942a000c04782a702fa06f427485d102220194030809d05922d04118807902524cdc196412387c2000c091811105922e945a0903309c6) (ReplayFast.packedGroup 6 0x47e1ff90e2823703ec00140e78822039a08bc3a101ca15ca086c80d229e0aca012c10d004a113c66f4073931a01cc010410d804a11247c9404989d615f41bf4029821a03b42418028800b001402440d5800a0352089c58917790446002847e821f00145cd410d800a0b02085c00503b10426002810c8203001461840ff800a08da07cc0050a0d03de002816281e7001433940f1800a14e2076c005091503ae00287ce81d316240cc40df800a1c0206ec005076d036e002850a81b3001449140cf800a2512066c005024d032e0028986818f001410540c5800a23ea061c005091d030600283d4817f00148cb40bd800a26f205dc005129102ce0028bac816300143fe40ad800a4682053c005014d02ae00289148153001490940a1800a271204fc005121100262c480088137162442f4099800a4e1204bc0051c49024e0028092812b001406c408f800a0aa2046c005128502260028952810f00144a04083800a252a03dc005129d01e60028918805716240154069800a24a2033c0051265014e002893c80a3001448b403f800a24c2019c005126d00a60028958804f00144a34021800a24e200ec94d000b00f40024015863622b2007c4070ab500160138029000a033c0104005805208740078033011e005c00e83fd00d2005400282a703960af4973847521c6152c38688cd08be032c062858924e61a7c115886b009e4dfc2e7813503ae04b40e44029803a023c00b800f07fa0f840348015000a08b4164802903960af49a0859f08961982014c01d011e005c007822d0592008c30e86210d6e0ff41f08069002a10bc3308589123a1664092865d00a200fc27c809d01de0a0c99b802880a303cc97e4033811e005c00e8529054e005404680051a82287c4bd8a1b01e61c7424c815f142e40c45c280228033287c0f58a16801f2d6c04782a104460a9c00a801d002e0014019860d20ea3fd46028061001e006400d906d038248d403d8d410a5206044678323050d00ce01980510592088c0478017003a2f1c1fe85290042043c0444051854e0054046808f002e001435b85890042043c028849917822e1403c806680a301c450f40218b12007430e808f002e1adc1508223002a00141538fc50042030c0e5403380d2023c0199033183e47240284033872a4cfc04782a1003a01a400a82a70c4218745a991bb1832014c0438c1e803b01a40478017002a001415385df08661adc0198027011a2af424380f304460a84027801d1f8a01e45fd80b3071a305c18281db183e287c24f8a14804f009c027401d811e476c4b980f304460a847e2845b003901fe03f826b04da359203fcc0718d500ce04782a1054e00cc47f82231f8a2d6c0138015000a2af48ed807f08b6076c0c1897302ba027203fc2a7000a005455e842f0446023c150803311fe3f140798b5b004e10cc2ef8069010601fc3304033811e088c5ad80170cba02541ad82bd1f8a0dbc5b3887106d604cc0194095854e00542438004810700140478cbf07e23a72040d1df0c622d3a034c555002a001403481cb08ca117406380cf11de2f12034c08f002e01a41fe80f3057a15548ee8015011e2f141bb8b85154d01a62aa808f002e005400282a70bbe10cc2438abd01e601a45c285ff08ca11740638415079e477437486cb057a0dbc08b807f0a66068c0998131081a0c14325407f811e005c35b80cf022e3e3416483ed038a0a841618079003b023c00b86b7054e060460290750e5a013c1b1801d11e2117497e8549029901ee047801707fa4bf487182bd13d61c445ad83630669014600a8005054e119402881e480d30a9c2198765179900a6014808f0202316c69a8d0d260e346a01ac2eb1bf900a60478101178e4d8c034802907be027c5b74015802a009c7ef403380f616ba00ac2250b860054119808f006601845b082a104be3e8c5c786ab057e493434c8019003a3f7c3b0890c8067183400ad2bf002a00cc8728225011e1d8c100820725f2184c5e385c5057603ac0ed866505c2020a00ac033002a023c3b192f9040e01fc15d80eb00f5005601a8033044a0054040810f179e439450b89a70896076c25e87368103005401990e5044a033c8298581021e020200ac3e1006a4d8c5e380150053001404781f30cf600bc0144089860a12fc041408196a21c5c39b407f844a071c085854480f7076c39b403392224afc01a8005011e0a9c510807b269619ac0198a2521461d84843807f0912285203fca35148e273c527839f149101ee01a807b0ec208942e180cf12224afc0ed810f178e1c5c03f8aa301020b24041c005011e04043328b3f14dd020604784ef141e02740a5897e80ff2444112807b0ec2043c38b85c303b6116c06380cd054e023c0978fde80f708942e18911257e0014153874501e6209440f807b0b0a070c5b2845e80f7023c00e916902da1fe4348853280f3023c5ba4069811e04044da8094802b023c4da8014806b0a9c11292bf08660c9401a810f161a170c0858bca806b0a9c0478275044a170c19292bf176e19ac01a875125f21d8c034808f16c203b495f934b054e19ac5db81d512d2203403c406996de134c0344079931a0d0453e406987b62caa024ca21145628c449589cb0176289a020c0490082321403d81548093010464282f516ad0106661832f1986332466884470092))) (q (q (ReplayFast.packedGroup 6 0xd4011803f90d629c201aca73005a15b453b402d80ce007c539871d001a3f747ec4029809e0e64011402780ce29cc00f856f01aa1ab44c2400f8d8206141ce800f062e0c440fb835c801f1b041ce854f001e1edc187904c803b00d4015401b805600d41fd400f842606e2006c00501ae016c00280d70196003c25284910946106420a801d1012202c40788030f2a003400d800f0946124425280050196035c20c8415003a203c404880310161e5400680cf26f24d4c55c80bd03222b1200dc0c7092a0502006cadf11be238c06b80cf0a1e14a40a08add13460d3c0af8445042e12bc381801b077a438c55c8845022e09348d38057031a062c27d87d5005a003200ec005001e129406b80cb082a2b7c20380cf003a03e42948ae315ba22ac198401d801e129400280d70196105456f8407019e009c4558005001e129406b80cb082a2b7c20380cf004e2b8c35f801d0a61009e027809b10c215540c7401d895a12bc08e8adc80372b744d180c72685003e00d800f0112026407c809b0196035c03d88970b261c7400e80d9004e020c037889502ae023c19d9030804f026403d8511203e206c40b8803100a1bf403c400f8036003c00e81110a562b3c03c80ab029e087c01380bb0c7a04646e985150105003e002807b01ae158435f801b011e19dc28f881b102e200c402800f01060594045884901b2021c14a808c801f14a4037811d0796081c256800f08ed006e00280ce80230e6490340058b8a1adc00285c50a56004405a83c8802312dc7ef8227000a44042e28a950a560c94901875126623e343ce808501a600440d0853d018100163fa85c5220212dc11383251fbe0fec07086b7000a158c5a28c1b010a0b2421682890342175c2148029101a052a002c6b701ca440425b8227064a3f7c04c803f0ea212fc7fe84bb161a1724097830502ce004c00d85810b0a018403180e900e2001201fc3fb0092089c25b8bc7064a3f7c39b8a3f26620a1c170834902e204b40d0803f145d026694285c50d1e16440a793970a4e026404a82b3101a16f4069810d0e2e178c05740d3926a034c001844f0b150266113852b0d1e16440a780230132170c09e8583008e149c02786bb0dce189c2e480ed15962bfc57e84210fe22bba076c11f01da2b4c6e2889d024903b6095812307e21cba019c01f01c612740194045808a011a01ac06d080600d2074c0e906f501160228464807303b401c413f88b64402085c13f1b91002e0058ba4807f048408584a3091200fa09ec58d0279023e4d18079094a023a097c6bb0389016e7a680848003000402d404d80020132095c00102910446000811081c70004071400580020012038c00100e1011e00080468217000408541218002288200fc001003d03c600080f080530004014411f8002474a081c00109e5037600080dc81b3000406c40cf8002033a065c001019503fe00088bc818f000406340e5800210ca070c001176d035e0008b4a817b000405e40bb800202ea050c001014102d6000934481530004249408f80022692042c001011d01f608192b88013039407091fc8003188c01e80850002021415180170d6e060483a801b02d20a8c83a804f1fea187c30c937f056205cc00483a511e1010629f8040806b186c01a406b860e0c7201dc1cd02f100d601d802b000600d4128805a806b3a7c01a8e670c5637f42fd866d036e19f4320882b10621f343bc8821013a061c6958fef1f060d4c1648425146d016e04780f11226028201ac00300d6061c02180a900b602742368615006a11d48518121169501ae001928d1c7e3a7c695806b00fa0f842008e9308ea0bec05086971d2901f6035861501e101ae0ce808f008e0fec2e2811f1205013600f80ff15161244019403ba40600aa018c2eb013900ae6598cc10056138c65f402b9656035c65c84dd02d600ec62d802b196e20bc21d8cb4805700c401d8cb900d62bec0268031165604ac015406b885600ec64184dd165605ac21d807d196a04bc382402b816a00ac25e806b0c85035e6598b2b09d2138c04e9163197d00ee0c48cb28063316c6518cb30856138c65f814d013a00ec64180310122000406b414d89d232ca01dcb2b05ea054c6558365008100c62158c5b007619b40188ca30122035e144808e812347fc7e687cd10561a6c456403b8856316c659814d1906035c651803b06d201042e380911061035e01d85f504fe035c0d282c9028607ba0a6ccb3007617d457d8ca30c5609fc35781a507c20f8c261405988aa01620a5c0c123d5052601384a315ad038e00f8a890946008205cc5751fb220644208fa7102e1ebc41184a50e360e7455f904d030a06d46aa80b90d0a056408b857f01c605fa0a2c09500b1042604a828d00b103e602e81450212143c027837d14d229cc033802317e6283c0a4821503560e4400f8a6724de1c741fc85ed030a206c40b881d26de03e43b483bd14da1e143d7874710721bfc1da835f020e19d412686d0829306ac0674145809e0e5c0a2411194e6044403341458356013c1cc809b0aaa0354539898500ce008c356801e8137026c3744141958a2b7c0458adc827b1c4c01141358e2217aa099c383099504be5418524825b06740474111894a007a076c0b326fe43aa014c0ed022200a400f412785360cb2092c0e702ed048e17082e31ad9) (ReplayFast.packedGroup 6 0x72007c001001608e401e800900c601ac0809103178e090c3b98f6f0ede1f34842800e8017002411c800b00d6002c0048239002a016c03140158002002c00b842f001208e4881801100260b241ca8063178e090c3b787730f9a3dbc007908507c20014078852d01de3d9c3d280148027003403c802a801700241d1801300b6002c02b401386a2000400883a3010a0a2421780090472003417380411a1e09a418a829305ae002474380911cc5002e17382eb01910026004804e800f001c0724009874600241798079005100261d180290746002400d800b0026021411c8025174a00348428005072a019a012c033009a03c409f8f4c80170024008803f074a0214015800b001a0da414c829b026a0e540988acd0792025419585950d3a025c4ff82cf0a92117200dc3e10012000411c801101ca021435b8005074a00fc04080f1002a03fc306829b0532197403281310b2a21bc04f801b1fc6151c1434015800208e498f400b800208e45b78fc309c900261d1801500120f84013802b000208e4842800b09c609b401a8025120a1cda013c5fd07c208e40008049047e4c043bb87c7004a051c013402589d22c1200ac239005600445e3800117b21dbc3b987cd1ede005200ec01d00490026004802b85c200c2004c009072500a60008016804b00947c940098012003411c8bc717b21dbc3bb87730f9a1f1c7b7802d005209b40c44029805208e45e380010056002e005845680570004015823900920eec03884e326621a4c25f860d04b60c94030898d00ba02a40e78b768053119411c8bc7000200a2016c001002b003c00a801d84da4d8a00acc5f19be113c02c400f8472003c1368fc31a563a7c1b480f71ccd003e000802b18be337c13380f719320da46534009803a00246b9800b05650026000801d001231cc6808dbd005e000a004c01d001200cc0014009803a007c2178239000201245e382410eee1cd41be800308c24614004800f005e34ac8a48d3f12ca243a007cd4b0ace39c2004c239178e09043ba87ad0eee1cf43b787cd000200ac62f8cdf194e19c433780150476449c89580090426003c1a2401d803a08e40008049178e09043bb87c709d2028c4b28026803b00b400e80030566038a016c01d0016038c001401d88ca08e40008049178e09043bb87c7003a00a62308905004f03ec998845312690076217823900020124155800308c24614087858125da162c00e8c731a0201f46c4401d8002007401381712665009e0828050803b0004997400b901a241406940018002002c022400181ce0944000400b804e01b41fd801d07461db42018043047202140c386e503fe0e9c02580d1016646f407580f500be065c0e1800b006e47cc19c400b804e01b41fd801d0dca100c0c381ff074e0e8c04280d10b8a003405081870472002a013c33b0033001c1fd40118022006401140118022288c034802712f6048450f888f112600b450980290d360032014c38d009d009e3fa800500320fec008897b0242285450f8023030601a444788931446027c5bc828f0d361c7417f8055016e04dc09c901d004e4a7a00cc01126fe0a3a008c0990022006401480f30289004602e801100e6003402783a3013605440aa83fb013e01e439740738132060a016c3830059011e1a8800c807700f40034039a6fe0032003c013000e00e400b904f00f1001e009804f235e00e401d83fd00f214ac5a286b7059246ec077842d010a0a2487180a1020647ac003931f00b20a6c58d853d00e500d622686608027013c0098047007614ac02e803501ba0e540118bc50b3e042a009c039002e004c03183fd0a5614a425f8085003e046c87180da802700e43108f8d0492005c042801307fa14ac29490e308ca118425e80a10235011e006803b07fa14ac0aa807b174900ee00b80398806229c46180470c4200e4230803b0086024c31c8112807300e4201920300c60dcc4828e5280f701ec042407d8bf6090c3b98f6f0eee1cf43b787cd002a08ec893912b109e01f203dd0e3014101e600286bb009e40cc02d841108ca0acc06e8bc100e632e203ac49d00e9016602c800280eb18f42b8402d830a1c6425285750eb600b2037c38d001901ae1808d270019019e00f842f019a03140a2406596422b32031c305038a003201bc037074e064c035800c806b00d44c6405b80b60ae40068f8d2392018c0948d2680c7470c02dcc190766413a025c03f18320e3c03a403f807e3e2c02582450ba20e34158805b017e02b405880a704c60de4052870d053e021202dc03f26fe091201fc03f00b61aec01b405b807e0e3c02d84030229016e1c78023071a00341d180850722030c0e281270286027403f825880af0c0c006403f807a12d40324037933e0c240064035803e00d40028994806b0144217803513322e2431e87de806b00d4014c1a5005100d6028849d085e0422006c005001900b601381390971009e7ec88191f4e086c05c813b10e900360168027004629cc00f871d001a47640cd898501aa0cec56d8a64805b29cc01a801f00ce3f6440c8841004e008c38e837d07320e3c53b8a670d821f8488c863b141e29cc01a801f00ce3f6440e874710361d4c10d802d004e00344c280d50a3e1c9c083868d03e209e401b817a806b29cc2ab856d004e008c01f8a76805b009c539802d0aae)) (q (ReplayFast.packedGroup 3 0x620880110a1e001c00f803b009e00e407c80e1013e03c4037802300121c742dd881b0f0a0004126931f000644b4140400981be013c1d2803b003e014c5598a8f00ea1c644408a99153e002c006854d0c8e047c36b800f08fa00241b785410419004e164807880030004138400f80023242006c0fd0109002e33480848013000436f8c8e80030024164803d0002004c00b4009802200040058239007a0024031806b0202440c5e3800d072e090c3b98f6f0ede1f3400f839500460e3409b837d002a008454e8a85001e128c03b82130e3215ec0998185174203dc81c4015801608e401e800900c601ac080803d0002) (ReplayFast.packedGroup 0 0x1d803d00020e4c04f83fb002623443974001808e00140008019002d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26645 : (runProg 6 (evenMask 217) (s26645,get4 s26645 0) p26645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  intro h22 h42 h58 h76 h84 h86 h88 h96 h98 h104 h106 h116 h118 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u96 Z3297 96) 124) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26645 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z5179,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u116 Z1854 116),(R Z6540 u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2594,(R Z7231 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z165,Z4140,Z165,Z165⟩,⟨(R Z1071 u86 86),(R (R Z5349 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2032,Z6751,Z2032,Z2032⟩,⟨(R u58 (R u49 Z2914 49) 58),(R Z7578 u98 98),(R u58 (R u49 Z2914 49) 58),(R u58 (R u49 Z2914 49) 58)⟩⟩,⟨⟨Z353,Z4610,Z353,Z353⟩,⟨(R Z1336 u122 122),Z5757,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2230,(R Z6891 u98 98),Z2230,Z2230⟩,⟨(R u63 Z3239 63),(R Z7798 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z591,(R (R Z4928 u76 76) u84 84),Z591,Z591⟩,⟨Z1507,Z6103,Z1507,Z1507⟩,⟨Z2376,Z7062,Z2376,Z2376⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1912,Z6584,Z1912,Z1912⟩,⟨(R u124 (R u116 Z2687 116) 124),(R Z7265 u104 104),(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4224 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5394 u22 22) u86 86),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2048,(R Z6777 u118 118),Z2048,Z2048⟩,⟨(R u63 Z3036 63),(R Z7653 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4752 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z5807,Z1369,Z1369⟩,⟨(R u42 Z2257 42),(R Z6925 u104 104),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3318⟩,⟨⟨(R u79 Z660 79),(R Z4974 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6147,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2401,Z7112,Z2401,Z2401⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z888,(R Z5281 u84 84),Z888,Z888⟩,⟨Z1933,(R (R Z6647 u104 104) u118 118),Z1933,Z1933⟩,⟨(R Z2776 u22 22),Z7335,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4278 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1283,Z5499,Z1283,Z1283⟩,⟨(R Z2134 u106 106),(R Z6827 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3128 63),(R Z7689 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u42 Z475 42),Z4813,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1402,Z5863,Z1402,Z1402⟩,⟨Z2331,(R Z6993 u98 98),Z2331,Z2331⟩,Z3392⟩,⟨⟨Z705,(R Z5043 u76 76),Z705,Z705⟩,⟨Z1786,Z6215,Z1786,Z1786⟩,⟨(R Z2502 u104 104),(R Z7145 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3988 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z966 u84 84),(R (R Z5318 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),Z6723,(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R (R Z7381 u104 104) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4406,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u58 Z1303 58),Z5581,(R u58 Z1303 58),(R u58 Z1303 58)⟩,⟨(R u58 (R u42 Z2152 42) 58),(R Z6849 u104 104),(R u58 (R u42 Z2152 42) 58),(R u58 (R u42 Z2152 42) 58)⟩,⟨(R u58 Z3195 58),(R Z7744 u98 98),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4872,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z6015,Z1478,Z1478⟩,⟨(R u42 Z2354 42),(R Z7029 u118 118),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3456⟩,⟨⟨Z722,(R (R Z5082 u22 22) u86 86),Z722,Z722⟩,⟨Z1818,(R Z6455 u98 98),Z1818,Z1818⟩,⟨(R u113 Z2533 113),(R Z7186 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),Z5187,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1873,(R Z6547 u98 98),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7236 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4174,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5373 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2036,Z6755,Z2036,Z2036⟩,⟨(R u49 Z2932 49),(R (R Z7590 u98 98) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z377 u24 24),Z4678,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1340 u122 122),Z5765,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2238,Z6896,Z2238,Z2238⟩,⟨(R u63 Z3247 63),(R Z7813 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1525 u22 22),Z6120,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2383,(R Z7072 u98 98),Z2383,Z2383⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5225 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1920,(R Z6604 u104 104),Z1920,Z1920⟩,⟨(R u49 Z2706 49),(R Z7273 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4242 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5405 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2052,(R Z6786 u104 104),Z2052,Z2052⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7662,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,Z5823,Z1376,Z1376⟩,⟨(R u124 Z2276 124),(R Z6964 u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3324⟩,⟨⟨Z689,(R Z4982 u76 76),Z689,Z689⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6156,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7118 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5287 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1937,Z6659,Z1937,Z1937⟩,⟨Z2806,Z7339,Z2806,Z2806⟩⟩,⟨⟨Z282,(R (R Z4290 u22 22) u86 86),Z282,Z282⟩,⟨Z1288,Z5528,Z1288,Z1288⟩,⟨(R u58 (R u42 Z2139 42) 58),(R Z6832 u104 104),(R u58 (R u42 Z2139 42) 58),(R u58 (R u42 Z2139 42) 58)⟩,⟨(R u127 Z3153 127),(R Z7698 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z502,Z4818,Z502,Z502⟩,⟨(R (R Z1420 u32 32) u60 60),Z5963,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2341,(R Z6997 u98 98),Z2341,Z2341⟩,Z3397⟩,⟨⟨Z709,(R (R (R Z5057 u22 22) u84 84) u86 86),Z709,Z709⟩,⟨Z1791,(R Z6255 u98 98),Z1791,Z1791⟩,⟨(R u49 Z2514 49),(R Z7154 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4058 u22 22) u76 76) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z973,(R (R Z5330 u22 22) u86 86),Z973,Z973⟩,⟨Z1978,(R Z6729 u118 118),Z1978,Z1978⟩,⟨(R u127 Z2852 127),(R Z7427 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4460,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u58 Z1307 58),Z5628,(R u58 Z1307 58),(R u58 Z1307 58)⟩,⟨(R u58 (R u42 Z2156 42) 58),(R Z6861 u118 118),(R u58 (R u42 Z2156 42) 58),(R u58 (R u42 Z2156 42) 58)⟩,⟨(R (R (R Z3224 u118 118) u122 122) u128 128),(R (R Z7750 u98 98) u104 104),(R (R (R Z3224 u118 118) u122 122) u128 128),(R (R (R Z3224 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4889,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,Z6055,Z1482,Z1482⟩,⟨Z2358,Z7041,Z2358,Z2358⟩,Z3464⟩,⟨⟨(R u15 Z730 15),(R (R Z5087 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1823,Z6472,Z1823,Z1823⟩,⟨(R u113 Z2537 113),(R Z7195 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1894,(R Z6555 u98 98),Z1894,Z1894⟩,⟨(R u113 Z2633 113),(R Z7248 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4190 u22 22) u84 84) u86 86),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R (R Z5379 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2040,(R Z6762 u118 118),Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z7638,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4710,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1345,Z5779,Z1345,Z1345⟩,⟨(R u42 Z2243 42),(R Z6907 u98 98),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3257 127),(R Z7823 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 Z1530 96),(R Z6131 u98 98),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2390,Z7098,Z2390,Z2390⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5234 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1925,Z6615,Z1925,Z1925⟩,⟨(R u113 Z2739 113),Z7295,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4254 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1257,(R (R Z5412 u22 22) u86 86),Z1257,Z1257⟩,⟨Z2109,Z6818,Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R Z7669 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4776 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1388 u95 95),Z5831,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2316,Z6977,Z2316,Z2316⟩,Z3351⟩,⟨⟨Z693,(R Z5017 u76 76),Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6195 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7128 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3591⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z934,(R Z5298 u84 84),Z934,Z934⟩,⟨Z1941,(R Z6683 u118 118),Z1941,Z1941⟩,⟨(R u63 Z2815 63),(R (R Z7355 u98 98) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z291,(R (R Z4302 u22 22) u86 86),Z291,Z291⟩,⟨Z1294,Z5551,Z1294,Z1294⟩,⟨(R u42 Z2143 42),(R Z6837 u118 118),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3164 127),(R Z7714 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4823,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5995,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2345,(R Z7009 u104 104),Z2345,Z2345⟩,Z3433⟩,⟨⟨Z714,(R Z5069 u84 84),Z714,Z714⟩,⟨Z1799,(R Z6311 u98 98),Z1799,Z1799⟩,⟨(R u113 Z2525 113),Z7163,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3647⟩⟩,⟨⟨⟨Z156,(R Z4100 u76 76),Z156,Z156⟩,⟨(R (R Z993 u24 24) u52 52),(R (R Z5335 u22 22) u86 86),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z2016,Z6737,Z2016,Z2016⟩,⟨Z2873,(R (R Z7451 u98 98) u118 118),Z2873,Z2873⟩⟩,⟨⟨(R u79 Z334 79),Z4560,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1319,Z5668,Z1319,Z1319⟩,⟨Z2212,(R (R Z6867 u104 104) u118 118),Z2212,Z2212⟩,⟨(R (R (R Z3229 u118 118) u122 122) u128 128),(R (R Z7757 u98 98) u118 118),(R (R (R Z3229 u118 118) u122 122) u128 128),(R (R (R Z3229 u118 118) u122 122) u128 128)⟩⟩,⟨⟨Z579,Z4897,Z579,Z579⟩,⟨Z1493,Z6071,Z1493,Z1493⟩,⟨Z2362,(R Z7046 u104 104),Z2362,Z2362⟩,Z3489⟩,⟨⟨(R u15 Z735 15),Z5153,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1831,(R Z6496 u98 98),Z1831,Z1831⟩,⟨Z2541,(R Z7217 u98 98),Z2541,Z2541⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1901,Z6571,Z1901,Z1901⟩,⟨(R u124 (R u116 Z2678 116) 124),(R Z7253 u98 98),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4204 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1161 88),(R (R Z5386 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2044,(R Z6769 u98 98),Z2044,Z2044⟩,⟨(R u58 (R u42 Z2982 42) 58),(R Z7646 u98 98),(R u58 (R u42 Z2982 42) 58),(R u58 (R u42 Z2982 42) 58)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4737 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1355,Z5793,Z1355,Z1355⟩,⟨Z2249,Z6919,Z2249,Z2249⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1542 96),Z6139,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R Z2397 u106 106),(R Z7108 u98 98),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R Z5269 u84 84),Z864,Z864⟩,⟨Z1929,(R Z6632 u104 104),Z1929,Z1929⟩,⟨(R Z2750 u118 118),Z7321,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z249,(R (R Z4260 u22 22) u86 86),Z249,Z249⟩,⟨Z1265,Z5427,Z1265,Z1265⟩,⟨Z2128,(R Z6822 u104 104),Z2128,Z2128⟩,⟨(R u124 (R u116 Z3106 116) 124),Z7678,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨Z460,(R (R Z4790 u22 22) u86 86),Z460,Z460⟩,⟨(R Z1393 u95 95),Z5854,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2327,Z6984,Z2327,Z2327⟩,Z3372⟩,⟨⟨Z697,(R Z5030 u76 76),Z697,Z697⟩,⟨(R u42 Z1723 42),(R Z6205 u104 104),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2478,(R Z7132 u98 98),Z2478,Z2478⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,(R Z5309 u84 84),Z941,Z941⟩,⟨Z1946,Z6714,Z1946,Z1946⟩,⟨(R u127 Z2834 127),(R Z7363 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4372,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u58 Z1298 58),Z5562,(R u58 Z1298 58),(R u58 Z1298 58)⟩,⟨(R u42 Z2147 42),(R Z6842 u98 98),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3177,(R Z7736 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z513 15),Z4860,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1464,Z6007,Z1464,Z1464⟩,⟨Z2350,(R Z7016 u104 104),Z2350,Z2350⟩,Z3451⟩,⟨⟨Z718,(R (R Z5076 u22 22) u86 86),Z718,Z718⟩,⟨Z1813,(R Z6411 u98 98),Z1813,Z1813⟩,⟨(R u113 Z2529 113),(R Z7178 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3654⟩⟩,⟨⟨⟨Z161,(R (R Z4126 u22 22) u86 86),Z161,Z161⟩,⟨(R Z1046 u22 22),(R (R Z5340 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2027 u104 104),Z6742,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7568 u98 98),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z343 79),Z4592,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1326,Z5702,Z1326,Z1326⟩,⟨Z2219,(R Z6876 u118 118),Z2219,Z2219⟩,⟨(R u63 Z3235 63),(R Z7777 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z586,(R Z4912 u76 76),Z586,Z586⟩,⟨(R Z1497 u95 95),Z6080,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u42 Z2366 42),Z7056,(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3496⟩,⟨⟨(R u79 Z742 79),Z5164,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1843 u52 52),Z6516,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z7223,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z5180,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 Z1864 116),(R (R Z6541 u98 98) u104 104),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u49 Z2609 49),Z7232,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z167,Z4152,Z167,Z167⟩,⟨(R Z1072 u86 86),(R (R Z5351 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2033,Z6752,Z2033,Z2033⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z7581 u104 104),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z364,Z4634,Z364,Z364⟩,⟨(R Z1337 u122 122),Z5758,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2235,Z6893,Z2235,Z2235⟩,⟨(R u63 Z3241 63),(R Z7799 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z618,(R (R (R Z4937 u22 22) u76 76) u86 86),Z618,Z618⟩,⟨Z1510,Z6104,Z1510,Z1510⟩,⟨Z2377,Z7063,Z2377,Z2377⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1917,Z6587,Z1917,Z1917⟩,⟨(R u124 (R u116 Z2690 116) 124),Z7267,(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4234 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5396 u22 22) u86 86),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2049,Z6781,Z2049,Z2049⟩,⟨(R u63 Z3037 63),Z7655,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4754,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1370,Z5810,Z1370,Z1370⟩,⟨Z2260,(R Z6930 u118 118),Z2260,Z2260⟩,Z3320⟩,⟨⟨Z669,(R Z4975 u76 76),Z669,Z669⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6148,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7113,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z889 u22 22),(R Z5282 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1934,(R (R Z6648 u104 104) u118 118),Z1934,Z1934⟩,⟨(R Z2777 u22 22),(R Z7336 u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4280 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1285,Z5511,Z1285,Z1285⟩,⟨Z2135,(R Z6829 u98 98),Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R (R Z7690 u98 98) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4814,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1408,Z5865,Z1408,Z1408⟩,⟨Z2338,(R (R Z6994 u98 98) u104 104),Z2338,Z2338⟩,Z3393⟩,⟨⟨Z706,(R Z5044 u76 76),Z706,Z706⟩,⟨Z1787,Z6216,Z1787,Z1787⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7150 u118 118),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z967 u84 84),(R (R Z5324 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1975 u98 98) u118 118),(R Z6724 u104 104),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u127 Z2847 127),Z7412,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4407,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u58 Z1304 58),Z5583,(R u58 Z1304 58),(R u58 Z1304 58)⟩,⟨(R u58 (R u42 Z2153 42) 58),Z6851,(R u58 (R u42 Z2153 42) 58),(R u58 (R u42 Z2153 42) 58)⟩,⟨Z3197,(R (R Z7746 u98 98) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),Z4873,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1479,(R Z6023 u118 118),Z1479,Z1479⟩,⟨(R u42 Z2355 42),(R Z7032 u118 118),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3458⟩,⟨⟨Z723,(R (R Z5083 u22 22) u86 86),Z723,Z723⟩,⟨Z1819,(R Z6456 u98 98),Z1819,Z1819⟩,⟨(R u113 Z2534 113),Z7190,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),Z5189,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1874,(R Z6548 u98 98),Z1874,Z1874⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7238 u98 98),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z189 u76 76),Z4176,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1141,(R (R Z5374 u22 22) u86 86),Z1141,Z1141⟩,⟨Z2037,(R Z6757 u104 104),Z2037,Z2037⟩,⟨(R u113 Z2952 113),(R Z7598 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z378 u24 24),Z4680,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1341,Z5774,Z1341,Z1341⟩,⟨Z2240,(R Z6899 u118 118),Z2240,Z2240⟩,⟨(R u127 Z3253 127),(R Z7818 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1526 u22 22) u32 32),Z6123,(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2384,Z7095,Z2384,Z2384⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5226 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1922,Z6607,Z1922,Z1922⟩,⟨(R u49 Z2707 49),(R Z7274 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4244 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z5408 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2053,Z6806,Z2053,Z2053⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7665 u118 118),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4770 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z5824,Z1381,Z1381⟩,⟨(R u124 Z2285 124),(R Z6972 u98 98),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3325⟩,⟨⟨Z690,(R Z5012 u76 76),Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6163 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7121 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z915 u86 86),(R Z5288 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1938,Z6660,Z1938,Z1938⟩,⟨(R u63 Z2808 63),(R Z7341 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z284,(R (R Z4294 u22 22) u86 86),Z284,Z284⟩,⟨Z1290,Z5542,Z1290,Z1290⟩,⟨(R u42 Z2140 42),Z6833,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3154 127),(R Z7705 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4820,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u96 Z1421 96),Z5967,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2342,(R (R Z6999 u98 98) u118 118),Z2342,Z2342⟩,Z3399⟩,⟨⟨Z710,(R Z5059 u84 84),Z710,Z710⟩,⟨Z1796,(R Z6256 u98 98),Z1796,Z1796⟩,⟨(R u49 Z2515 49),(R (R Z7156 u104 104) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3642⟩⟩,⟨⟨⟨Z139,(R (R (R Z4060 u22 22) u76 76) u86 86),Z139,Z139⟩,⟨Z978,(R (R Z5331 u22 22) u86 86),Z978,Z978⟩,⟨Z2001,Z6731,Z2001,Z2001⟩,⟨Z2855,Z7428,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z320 15),Z4468,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u58 Z1308 58),Z5639,(R u58 Z1308 58),(R u58 Z1308 58)⟩,⟨Z2189,(R Z6863 u104 104),Z2189,Z2189⟩,⟨(R (R (R Z3225 u118 118) u122 122) u128 128),(R (R (R Z7752 u98 98) u104 104) u118 118),(R (R (R Z3225 u118 118) u122 122) u128 128),(R (R (R Z3225 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4890,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1483,(R Z6063 u98 98),Z1483,Z1483⟩,⟨(R u42 Z2359 42),Z7042,(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3465⟩,⟨⟨(R u15 Z731 15),Z5111,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1825,Z6476,Z1825,Z1825⟩,⟨(R u113 Z2538 113),Z7196,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1896,(R Z6556 u98 98),Z1896,Z1896⟩,⟨(R u113 Z2634 113),(R Z7249 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4191 u22 22) u84 84) u86 86),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),(R (R Z5381 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2041,Z6766,Z2041,Z2041⟩,⟨(R u113 Z2958 113),(R Z7643 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z390,Z4718,Z390,Z390⟩,⟨Z1349,Z5783,Z1349,Z1349⟩,⟨(R u42 Z2244 42),Z6909,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3258 127),(R (R Z7825 u104 104) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,(R Z6132 u98 98),Z1536,Z1536⟩,⟨Z2394,(R Z7100 u104 104),Z2394,Z2394⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5237 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1926,(R Z6623 u118 118),Z1926,Z1926⟩,⟨(R u113 Z2743 113),Z7296,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4256 u22 22) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R (R Z5414 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2121,(R Z6819 u98 98),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R (R Z7671 u104 104) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4785 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1389 u95 95),Z5832,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2318,Z6978,Z2318,Z2318⟩,Z3352⟩,⟨⟨Z694,(R Z5018 u76 76),Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6196 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2454,(R Z7129 u98 98),Z2454,Z2454⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z935,(R Z5299 u84 84),Z935,Z935⟩,⟨Z1942,(R Z6684 u118 118),Z1942,Z1942⟩,⟨(R u63 Z2820 63),(R Z7356 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4304 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u58 Z1295 58),Z5553,(R u58 Z1295 58),(R u58 Z1295 58)⟩,⟨(R u58 (R u42 Z2144 42) 58),(R Z6839 u98 98),(R u58 (R u42 Z2144 42) 58),(R u58 (R u42 Z2144 42) 58)⟩,⟨(R u127 Z3165 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4825,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1447,Z5999,Z1447,Z1447⟩,⟨Z2347,Z7011,Z2347,Z2347⟩,Z3434⟩,⟨⟨Z715,(R (R Z5073 u22 22) u86 86),Z715,Z715⟩,⟨Z1808,(R Z6312 u98 98),Z1808,Z1808⟩,⟨(R u113 Z2526 113),(R Z7165 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3649⟩⟩,⟨⟨⟨Z158,(R Z4106 u76 76),Z158,Z158⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z5336 u22 22) u86 86),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2019,(R Z6738 u98 98),Z2019,Z2019⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7468 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z335 79),Z4568,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1320,Z5674,Z1320,Z1320⟩,⟨Z2214,Z6869,Z2214,Z2214⟩,⟨(R u63 Z3232 63),(R Z7759 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z581,Z4898,Z581,Z581⟩,⟨(R Z1494 u95 95),(R Z6073 u104 104),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2363,Z7047,Z2363,Z2363⟩,Z3491⟩,⟨⟨(R u15 Z737 15),Z5159,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1833,(R Z6507 u104 104),Z1833,Z1833⟩,⟨(R u58 (R u49 Z2546 49) 58),Z7218,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1905,(R Z6575 u104 104),Z1905,Z1905⟩,⟨(R u116 Z2679 116),(R (R Z7255 u98 98) u118 118),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4208 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1162 88),(R (R Z5387 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2045,(R Z6772 u104 104),Z2045,Z2045⟩,⟨(R u58 (R u42 Z2984 42) 58),(R Z7647 u98 98),(R u58 (R u42 Z2984 42) 58),(R u58 (R u42 Z2984 42) 58)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4742 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1356,Z5802,Z1356,Z1356⟩,⟨Z2251,Z6920,Z2251,Z2251⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z657 79),(R Z4969 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1551 u86 86),Z6140,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2398,Z7109,Z2398,Z2398⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z885 u22 22),(R Z5273 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1930,(R Z6635 u104 104),Z1930,Z1930⟩,⟨Z2755,(R Z7325 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z262,(R (R Z4262 u22 22) u86 86),Z262,Z262⟩,⟨Z1267,Z5464,Z1267,Z1267⟩,⟨(R Z2130 u106 106),Z6823,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 (R u116 Z3117 116) 124),(R Z7680 u118 118),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨Z470,(R (R Z4791 u22 22) u86 86),Z470,Z470⟩,⟨Z1394,Z5857,Z1394,Z1394⟩,⟨Z2328,(R Z6985 u104 104),Z2328,Z2328⟩,Z3375⟩,⟨⟨Z702,(R Z5032 u76 76),Z702,Z702⟩,⟨Z1735,(R Z6207 u104 104),Z1735,Z1735⟩,⟨Z2479,(R Z7133 u98 98),Z2479,Z2479⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z961,(R (R Z5313 u22 22) u86 86),Z961,Z961⟩,⟨Z1959,Z6719,Z1959,Z1959⟩,⟨(R u127 Z2837 127),(R Z7370 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4400,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1299,Z5563,Z1299,Z1299⟩,⟨(R u58 (R u42 Z2148 42) 58),(R Z6843 u98 98),(R u58 (R u42 Z2148 42) 58),(R u58 (R u42 Z2148 42) 58)⟩,⟨(R u58 Z3182 58),(R (R Z7739 u98 98) u118 118),(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u15 Z517 15),Z4864,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1465,Z6008,Z1465,Z1465⟩,⟨Z2351,(R Z7017 u104 104),Z2351,Z2351⟩,Z3452⟩,⟨⟨Z719,(R (R Z5078 u22 22) u86 86),Z719,Z719⟩,⟨Z1814,(R Z6412 u98 98),Z1814,Z1814⟩,⟨(R u113 Z2530 113),(R Z7181 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3660⟩⟩,⟨⟨⟨Z162,(R (R Z4128 u22 22) u86 86),Z162,Z162⟩,⟨(R Z1048 u22 22),(R (R Z5342 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2028 u104 104),Z6743,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7571 u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z344 79),Z4598,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1328,Z5753,Z1328,Z1328⟩,⟨Z2223,(R Z6879 u118 118),Z2223,Z2223⟩,⟨(R u63 Z3236 63),(R Z7778 u104 104),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z587,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z587,Z587⟩,⟨(R Z1499 u95 95),Z6087,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u42 Z2367 42),Z7057,(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3498⟩,⟨⟨(R u79 Z743 79),Z5166,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1844 u52 52),(R Z6535 u98 98),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z7227,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),Z5183,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z6543 u98 98) u104 104),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u49 Z2610 49),Z7233,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z174,Z4168,Z174,Z174⟩,⟨(R Z1074 u86 86),(R (R Z5354 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2034,Z6753,Z2034,Z2034⟩,⟨(R u58 (R u49 Z2921 49) 58),Z7583,(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z366,Z4636,Z366,Z366⟩,⟨(R Z1338 u122 122),Z5762,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2236,(R Z6894 u104 104),Z2236,Z2236⟩,⟨(R u63 Z3244 63),(R (R Z7801 u104 104) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4938 u22 22) u76 76) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1519,Z6108,Z1519,Z1519⟩,⟨Z2378,Z7070,Z2378,Z2378⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R Z5214 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1918,(R Z6595 u118 118),Z1918,Z1918⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z7270 u118 118),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4236 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1218 88),(R (R Z5403 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2050,Z6782,Z2050,Z2050⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7658 u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4762,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5811,Z1371,Z1371⟩,⟨Z2273,(R Z6939 u104 104),Z2273,Z2273⟩,Z3322⟩,⟨⟨Z671,(R Z4976 u76 76),Z671,Z671⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6151,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7114,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5284 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1935,Z6655,Z1935,Z1935⟩,⟨(R Z2778 u22 22),Z7337,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z275,(R (R Z4282 u22 22) u86 86),Z275,Z275⟩,⟨Z1286,Z5517,Z1286,Z1286⟩,⟨(R u42 Z2137 42),Z6830,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3151 127),(R Z7692 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z480,Z4816,Z480,Z480⟩,⟨(R (R Z1416 u32 32) u60 60),Z5959,(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨Z2339,(R Z6995 u98 98),Z2339,Z2339⟩,Z3394⟩,⟨⟨Z707,(R Z5047 u76 76),Z707,Z707⟩,⟨Z1788,Z6219,Z1788,Z1788⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7152 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4034,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z969,(R (R Z5327 u22 22) u86 86),Z969,Z969⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),Z6726,(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2849 127),Z7423,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4408,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1305,Z5593,Z1305,Z1305⟩,⟨(R u42 Z2154 42),(R Z6856 u104 104),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3201,(R (R Z7748 u98 98) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),Z4879,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1480,Z6032,Z1480,Z1480⟩,⟨Z2356,Z7037,Z2356,Z2356⟩,Z3460⟩,⟨⟨(R u15 Z726 15),(R (R Z5084 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1820,Z6463,Z1820,Z1820⟩,⟨(R u113 Z2535 113),Z7191,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R (R Z5193 u22 22) u84 84) u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1892,(R Z6551 u98 98),Z1892,Z1892⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z7241 u104 104),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R Z190 u84 84),Z4188,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1142,(R (R Z5377 u22 22) u86 86),Z1142,Z1142⟩,⟨Z2038,Z6759,Z2038,Z2038⟩,⟨(R u113 Z2953 113),(R (R Z7616 u104 104) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4694,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1343,Z5775,Z1343,Z1343⟩,⟨Z2241,Z6905,Z2241,Z2241⟩,⟨(R u127 Z3254 127),(R Z7819 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u96 Z1527 96),Z6124,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2388,Z7096,Z2388,Z2388⟩,Z3524⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5231 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1923,Z6611,Z1923,Z1923⟩,⟨(R u49 Z2719 49),(R (R Z7276 u104 104) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4250 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R (R Z5409 u22 22) u86 86),Z1236,Z1236⟩,⟨Z2083,Z6807,Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R Z7667 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4774 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,Z5827,Z1382,Z1382⟩,⟨(R (R Z2290 u76 76) u106 106),Z6973,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3326⟩,⟨⟨Z691,(R Z5013 u76 76),Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6184,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7123,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,(R Z5289 u84 84),Z917,Z917⟩,⟨Z1939,(R Z6667 u118 118),Z1939,Z1939⟩,⟨(R u63 Z2811 63),Z7349,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z286,(R (R Z4298 u22 22) u86 86),Z286,Z286⟩,⟨(R u58 Z1292 58),Z5547,(R u58 Z1292 58),(R u58 Z1292 58)⟩,⟨(R u42 Z2141 42),Z6834,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3162 127),(R Z7710 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4821,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u124 Z1424 124),(R Z5991 u98 98),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2343,(R Z7002 u104 104),Z2343,Z2343⟩,Z3418⟩,⟨⟨Z711,(R Z5064 u84 84),Z711,Z711⟩,⟨Z1797,Z6275,Z1797,Z1797⟩,⟨(R u49 Z2518 49),Z7158,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3644⟩⟩,⟨⟨⟨Z141,(R Z4084 u76 76),Z141,Z141⟩,⟨Z984,(R (R Z5332 u22 22) u86 86),Z984,Z984⟩,⟨Z2002,Z6732,Z2002,Z2002⟩,⟨Z2859,Z7429,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z328 79),Z4498,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1316,Z5643,Z1316,Z1316⟩,⟨Z2210,(R Z6864 u104 104),Z2210,Z2210⟩,⟨(R (R Z3226 u122 122) u128 128),(R Z7754 u98 98),(R (R Z3226 u122 122) u128 128),(R (R Z3226 u122 122) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4893,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1491,(R Z6064 u98 98),Z1491,Z1491⟩,⟨(R u42 Z2360 42),(R Z7043 u98 98),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3467⟩,⟨⟨(R u15 Z732 15),Z5112,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1827,Z6479,Z1827,Z1827⟩,⟨(R u113 Z2539 113),Z7215,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R (R (R Z5198 u22 22) u84 84) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1899,(R (R Z6563 u98 98) u118 118),Z1899,Z1899⟩,⟨(R u113 Z2635 113),(R (R Z7250 u98 98) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,(R (R (R Z4192 u22 22) u84 84) u86 86),Z194,Z194⟩,⟨(R u88 Z1158 88),(R (R Z5382 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2042,Z6767,Z2042,Z2042⟩,⟨(R Z2961 u122 122),(R Z7644 u98 98),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4733 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1350,Z5790,Z1350,Z1350⟩,⟨(R u42 Z2246 42),(R Z6910 u104 104),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3260 127),(R (R Z7828 u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u96 Z1538 96),Z6135,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R Z2395 u106 106),Z7101,(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5239 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1927,(R Z6624 u118 118),Z1927,Z1927⟩,⟨(R u113 Z2744 113),(R Z7300 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4258 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R (R Z5416 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2122,Z6820,Z2122,Z2122⟩,⟨(R u127 Z3063 127),Z7673,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4786 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1390 u95 95),Z5834,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2319,(R Z6980 u118 118),Z2319,Z2319⟩,Z3357⟩,⟨⟨Z695,(R Z5023 u76 76),Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6199,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2476,(R (R Z7130 u98 98) u104 104),Z2476,Z2476⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z937,(R Z5303 u84 84),Z937,Z937⟩,⟨Z1943,(R Z6695 u118 118),Z1943,Z1943⟩,⟨(R u63 Z2824 63),(R Z7357 u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z295,(R (R Z4310 u22 22) u86 86),Z295,Z295⟩,⟨Z1296,Z5555,Z1296,Z1296⟩,⟨(R u42 Z2145 42),(R Z6840 u98 98),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3166 127),(R (R Z7734 u98 98) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4845,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1452,(R Z6003 u104 104),Z1452,Z1452⟩,⟨Z2348,Z7012,Z2348,Z2348⟩,Z3436⟩,⟨⟨Z716,(R (R Z5074 u22 22) u86 86),Z716,Z716⟩,⟨Z1809,(R Z6323 u104 104),Z1809,Z1809⟩,⟨(R u113 Z2527 113),Z7176,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3651⟩⟩,⟨⟨⟨Z159,(R Z4108 u76 76),Z159,Z159⟩,⟨Z1038,(R (R Z5337 u22 22) u86 86),Z1038,Z1038⟩,⟨(R Z2024 u104 104),Z6739,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z7472 u104 104) u118 118),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z340 79),Z4574,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1322,Z5683,Z1322,Z1322⟩,⟨Z2217,Z6870,Z2217,Z2217⟩,⟨(R u63 Z3233 63),(R (R Z7761 u98 98) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z582,(R (R Z4904 u76 76) u84 84),Z582,Z582⟩,⟨(R Z1495 u95 95),(R Z6075 u104 104),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2364,Z7048,Z2364,Z2364⟩,Z3493⟩,⟨⟨(R u15 Z739 15),Z5160,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1836,Z6511,Z1836,Z1836⟩,⟨(R u49 Z2547 49),(R Z7220 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1907,Z6579,Z1907,Z1907⟩,⟨(R u124 (R u116 Z2681 116) 124),(R Z7258 u104 104),(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4218 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1171,(R (R Z5389 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2046,Z6774,Z2046,Z2046⟩,⟨(R (R u58 Z2987 58) u60 60),(R Z7648 u98 98),(R (R u58 Z2987 58) u60 60),(R (R u58 Z2987 58) u60 60)⟩⟩,⟨⟨Z406,(R Z4745 u76 76),Z406,Z406⟩,⟨Z1364,Z5803,Z1364,Z1364⟩,⟨(R u42 Z2253 42),Z6921,(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z658 79),(R Z4970 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6141 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2399 u106 106),Z7110,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z886 u22 22),(R Z5274 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1931,(R Z6636 u104 104),Z1931,Z1931⟩,⟨Z2767,(R Z7330 u118 118),Z2767,Z2767⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4266 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1268,Z5484,Z1268,Z1268⟩,⟨(R Z2131 u106 106),Z6824,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u124 (R Z3120 u122 122) 124) u128 128),(R Z7683 u118 118),(R (R u124 (R Z3120 u122 122) 124) u128 128),(R (R u124 (R Z3120 u122 122) 124) u128 128)⟩⟩,⟨⟨Z471,(R (R Z4795 u22 22) u86 86),Z471,Z471⟩,⟨Z1396,Z5859,Z1396,Z1396⟩,⟨Z2329,(R Z6990 u118 118),Z2329,Z2329⟩,Z3378⟩,⟨⟨Z703,(R Z5033 u76 76),Z703,Z703⟩,⟨Z1765,Z6211,Z1765,Z1765⟩,⟨Z2493,(R (R Z7135 u98 98) u118 118),Z2493,Z2493⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z964 u84 84),(R (R Z5314 u22 22) u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z6720,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R Z7377 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4404,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u58 Z1301 58),Z5573,(R u58 Z1301 58),(R u58 Z1301 58)⟩,⟨(R u58 (R u42 Z2150 42) 58),(R Z6844 u98 98),(R u58 (R u42 Z2150 42) 58),(R u58 (R u42 Z2150 42) 58)⟩,⟨(R u58 Z3188 58),(R (R Z7741 u98 98) u104 104),(R u58 Z3188 58),(R u58 Z3188 58)⟩⟩,⟨⟨(R u15 Z518 15),Z4865,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,Z6011,Z1470,Z1470⟩,⟨Z2352,(R Z7018 u104 104),Z2352,Z2352⟩,Z3454⟩,⟨⟨Z720,(R (R Z5079 u22 22) u86 86),Z720,Z720⟩,⟨Z1815,(R Z6423 u104 104),Z1815,Z1815⟩,⟨(R u113 Z2531 113),Z7183,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3661⟩⟩,⟨⟨⟨Z163,Z4132,Z163,Z163⟩,⟨Z1064,(R (R Z5343 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2029,Z6744,Z2029,Z2029⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7573,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u79 Z346 79),Z4606,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1331,Z5755,Z1331,Z1331⟩,⟨Z2224,Z6889,Z2224,Z2224⟩,⟨(R u63 Z3237 63),(R (R Z7780 u104 104) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z588,(R (R Z4923 u76 76) u84 84),Z588,Z588⟩,⟨Z1500,(R Z6095 u118 118),Z1500,Z1500⟩,⟨Z2368,(R Z7058 u98 98),Z2368,Z2368⟩,Z3500⟩,⟨⟨(R u79 Z744 79),Z5168,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u116 Z1852 116),(R Z6536 u98 98),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2551 49),(R Z7228 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z5186,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R (R Z6544 u98 98) u104 104),Z1871,Z1871⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7234,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z180,Z4172,Z180,Z180⟩,⟨Z1075,(R (R Z5360 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2035,(R Z6754 u98 98),Z2035,Z2035⟩,⟨(R u49 Z2930 49),(R Z7586 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z376 u24 24),Z4640,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1339 u122 122),Z5764,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2237,Z6895,Z2237,Z2237⟩,⟨(R u63 Z3245 63),Z7803,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1522 u22 22) u32 32),Z6112,(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨Z2382,Z7071,Z2382,Z2382⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z5223 u84 84),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1919,(R Z6603 u104 104),Z1919,Z1919⟩,⟨Z2700,(R Z7272 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),(R Z4240 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R (R Z5404 u22 22) u86 86),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2051,(R Z6783 u98 98),Z2051,Z2051⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7660 u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4764,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,Z5813,Z1375,Z1375⟩,⟨(R u124 Z2274 124),Z6960,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3323⟩,⟨⟨Z688,(R Z4981 u76 76),Z688,Z688⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6155,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7116 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z5286 u84 84),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1936,Z6656,Z1936,Z1936⟩,⟨(R Z2779 u22 22),Z7338,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z277,(R (R Z4284 u22 22) u86 86),Z277,Z277⟩,⟨Z1287,Z5518,Z1287,Z1287⟩,⟨(R u42 Z2138 42),Z6831,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3152 127),(R (R Z7695 u98 98) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z491,Z4817,Z491,Z491⟩,⟨(R Z1418 u60 60),Z5960,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2340,(R Z6996 u98 98),Z2340,Z2340⟩,Z3395⟩,⟨⟨Z708,(R Z5051 u76 76),Z708,Z708⟩,⟨Z1789,(R Z6227 u118 118),Z1789,Z1789⟩,⟨(R u49 Z2510 49),(R Z7153 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4052 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z972,(R (R Z5328 u22 22) u86 86),Z972,Z972⟩,⟨Z1977,Z6727,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z7424 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4420,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u58 Z1306 58),Z5608,(R u58 Z1306 58),(R u58 Z1306 58)⟩,⟨(R u58 (R u42 Z2155 42) 58),Z6858,(R u58 (R u42 Z2155 42) 58),(R u58 (R u42 Z2155 42) 58)⟩,⟨Z3213,(R (R Z7749 u98 98) u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z555 79),Z4880,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,Z6035,Z1481,Z1481⟩,⟨Z2357,Z7040,Z2357,Z2357⟩,Z3462⟩,⟨⟨(R u15 Z728 15),(R (R Z5085 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1822,Z6471,Z1822,Z1822⟩,⟨(R u113 Z2536 113),(R Z7192 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z758,(R (R (R Z5194 u22 22) u84 84) u86 86),Z758,Z758⟩,⟨Z1893,(R Z6552 u98 98),Z1893,Z1893⟩,⟨(R u113 Z2632 113),Z7243,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4189 u22 22) u84 84) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),(R (R Z5378 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2039,Z6760,Z2039,Z2039⟩,⟨(R u113 Z2955 113),(R Z7636 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4696,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1344,Z5778,Z1344,Z1344⟩,⟨Z2242,Z6906,Z2242,Z2242⟩,⟨(R u127 Z3255 127),(R (R Z7821 u104 104) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1529 96),Z6127,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2389,(R Z7097 u98 98),Z2389,Z2389⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5232 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1924,Z6612,Z1924,Z1924⟩,⟨(R u113 Z2738 113),Z7279,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4252 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1256,(R (R Z5411 u22 22) u86 86),Z1256,Z1256⟩,⟨(R u42 Z2084 42),(R Z6811 u104 104),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3057 127),(R Z7668 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4775 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,Z5828,Z1387,Z1387⟩,⟨Z2295,(R Z6975 u104 104),Z2295,Z2295⟩,Z3327⟩,⟨⟨Z692,(R Z5015 u76 76),Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6188,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7126 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3589⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3875,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z922,(R Z5291 u84 84),Z922,Z922⟩,⟨Z1940,Z6675,Z1940,Z1940⟩,⟨(R u63 Z2814 63),(R Z7351 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z288,(R (R Z4300 u22 22) u86 86),Z288,Z288⟩,⟨Z1293,Z5548,Z1293,Z1293⟩,⟨(R u58 (R u42 Z2142 42) 58),Z6835,(R u58 (R u42 Z2142 42) 58),(R u58 (R u42 Z2142 42) 58)⟩,⟨(R u127 Z3163 127),(R Z7713 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4822,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u124 (R u96 Z1427 96) 124),(R Z5992 u98 98),(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2344,Z7003,Z2344,Z2344⟩,Z3432⟩,⟨⟨Z713,(R Z5065 u84 84),Z713,Z713⟩,⟨Z1798,(R Z6287 u118 118),Z1798,Z1798⟩,⟨(R u49 Z2524 49),Z7159,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3645⟩⟩,⟨⟨⟨Z147,(R Z4098 u76 76),Z147,Z147⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z5334 u22 22) u86 86),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2015,Z6736,Z2015,Z2015⟩,⟨Z2862,(R (R Z7446 u98 98) u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z331 79),Z4556,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1317,Z5663,Z1317,Z1317⟩,⟨Z2211,(R Z6865 u104 104),Z2211,Z2211⟩,⟨(R (R Z3227 u118 118) u128 128),(R Z7755 u98 98),(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩,⟨⟨Z573,Z4894,Z573,Z573⟩,⟨Z1492,Z6067,Z1492,Z1492⟩,⟨(R u42 Z2361 42),Z7044,(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3488⟩,⟨⟨(R u15 Z734 15),Z5151,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1829,(R Z6495 u98 98),Z1829,Z1829⟩,⟨(R u113 Z2540 113),Z7216,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1900,(R (R Z6564 u98 98) u118 118),Z1900,Z1900⟩,⟨(R u113 Z2636 113),(R Z7251 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4200 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1159 88),(R (R Z5385 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2043,Z6768,Z2043,Z2043⟩,⟨(R u58 (R u42 Z2971 42) 58),(R (R Z7645 u98 98) u104 104),(R u58 (R u42 Z2971 42) 58),(R u58 (R u42 Z2971 42) 58)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1351,Z5792,Z1351,Z1351⟩,⟨Z2247,(R Z6915 u118 118),Z2247,Z2247⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7833,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1539 96),Z6136,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R Z2396 u106 106),Z7107,(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5268 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1928,(R Z6631 u104 104),Z1928,Z1928⟩,⟨(R u113 Z2745 113),Z7320,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,(R (R Z4259 u22 22) u86 86),Z247,Z247⟩,⟨Z1262,Z5422,Z1262,Z1262⟩,⟨Z2125,Z6821,Z2125,Z2125⟩,⟨(R u124 (R u116 Z3105 116) 124),Z7674,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z459,(R (R Z4789 u22 22) u86 86),Z459,Z459⟩,⟨(R Z1392 u95 95),Z5853,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2326,(R Z6982 u98 98),Z2326,Z2326⟩,Z3359⟩,⟨⟨Z696,(R Z5025 u76 76),Z696,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6203,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2477,(R Z7131 u98 98),Z2477,Z2477⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z940,(R Z5307 u84 84),Z940,Z940⟩,⟨Z1944,Z6713,Z1944,Z1944⟩,⟨(R u63 Z2826 63),(R (R Z7360 u98 98) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4312 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u58 Z1297 58),Z5556,(R u58 Z1297 58),(R u58 Z1297 58)⟩,⟨(R u58 (R u42 Z2146 42) 58),(R (R Z6841 u98 98) u104 104),(R u58 (R u42 Z2146 42) 58),(R u58 (R u42 Z2146 42) 58)⟩,⟨Z3175,(R Z7735 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z512,Z4859,Z512,Z512⟩,⟨Z1455,(R Z6004 u104 104),Z1455,Z1455⟩,⟨(R u42 Z2349 42),(R Z7014 u118 118),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3439⟩,⟨⟨Z717,(R (R Z5075 u22 22) u86 86),Z717,Z717⟩,⟨Z1812,(R Z6343 u118 118),Z1812,Z1812⟩,⟨(R u113 Z2528 113),Z7177,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3652⟩⟩,⟨⟨⟨Z160,(R Z4124 u84 84),Z160,Z160⟩,⟨(R Z1045 u22 22),(R (R Z5339 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2025 u104 104),(R Z6741 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2883 u24 24),Z7567,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z4576,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1325,Z5694,Z1325,Z1325⟩,⟨Z2218,Z6874,Z2218,Z2218⟩,⟨(R u63 Z3234 63),(R (R Z7764 u98 98) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z585,(R (R (R Z4905 u22 22) u76 76) u86 86),Z585,Z585⟩,⟨(R Z1496 u95 95),Z6079,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u42 Z2365 42),Z7049,(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3495⟩,⟨⟨(R u15 Z741 15),Z5161,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1840,Z6512,Z1840,Z1840⟩,⟨(R u49 Z2548 49),Z7222,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1911,Z6583,Z1911,Z1911⟩,⟨(R u124 (R u116 Z2684 116) 124),Z7260,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4222 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1181 u95 95),(R (R Z5393 u22 22) u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2047,Z6775,Z2047,Z2047⟩,⟨Z3018,(R (R Z7650 u98 98) u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R Z4747 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,Z5806,Z1366,Z1366⟩,⟨(R u42 Z2255 42),(R Z6922 u98 98),(R u42 Z2255 42),(R u42 Z2255 42)⟩,Z3317⟩,⟨⟨(R u79 Z659 79),(R Z4973 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6143 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2400 u106 106),(R Z7111 u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z887 u22 22),(R Z5277 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1932,(R Z6639 u104 104),Z1932,Z1932⟩,⟨(R Z2775 u22 22),(R Z7333 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4276 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1282,Z5495,Z1282,Z1282⟩,⟨(R Z2133 u106 106),Z6825,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3127 63),(R Z7688 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4796 u22 22) u86 86),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1397,Z5861,Z1397,Z1397⟩,⟨Z2330,(R Z6992 u98 98),Z2330,Z2330⟩,Z3380⟩,⟨⟨Z704,(R Z5042 u76 76),Z704,Z704⟩,⟨Z1770,Z6212,Z1770,Z1770⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7138 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3986 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z965 u84 84),(R (R Z5317 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z6721 u98 98),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u127 Z2841 127),(R Z7378 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z300,Z4405,Z300,Z300⟩,⟨Z1302,Z5577,Z1302,Z1302⟩,⟨(R u42 Z2151 42),(R (R Z6846 u98 98) u118 118),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u58 Z3194 58),(R Z7743 u98 98),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u15 Z519 15),Z4868,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,Z6012,Z1471,Z1471⟩,⟨(R u42 Z2353 42),(R (R Z7020 u104 104) u118 118),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3455⟩,⟨⟨Z721,(R (R Z5080 u22 22) u86 86),Z721,Z721⟩,⟨Z1817,Z6452,Z1817,Z1817⟩,⟨(R u113 Z2532 113),Z7184,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3663⟩⟩,⟨⟨⟨Z164,Z4136,Z164,Z164⟩,⟨(R Z1070 u86 86),(R (R Z5346 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2031,Z6748,Z2031,Z2031⟩,⟨Z2912,Z7574,Z2912,Z2912⟩⟩,⟨⟨Z349,Z4608,Z349,Z349⟩,⟨Z1335,Z5756,Z1335,Z1335⟩,⟨Z2229,Z6890,Z2229,Z2229⟩,⟨(R u63 Z3238 63),(R Z7785 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z590,(R (R Z4927 u76 76) u84 84),Z590,Z590⟩,⟨Z1506,(R Z6096 u118 118),Z1506,Z1506⟩,⟨Z2372,(R Z7061 u104 104),Z2372,Z2372⟩,Z3503⟩,⟨⟨(R u79 Z746 79),Z5178,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1853,(R Z6539 u98 98),Z1853,Z1853⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7229,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26645 ok26645)
