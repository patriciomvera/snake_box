import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36780 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277107) (lf 13959422012) (lf 90117)) (node (lf 10805813393) (lf 1080971125033140276) (lf 9003056020057410568204) (lf 10805813393)) (node (lf 99739700883462732043010058) (lf 1117005965339246616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 8855401037858544992332) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033385995) (lf 3473755) (lf 122609640112210) (lf 5033385995)) (node (lf 96218744414351) (lf 138546787123235) (lf 114361557778468) (lf 96218744414351)) (node (lf 50033618214931) (lf 9150566931048665137180) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549813) (lf 111063493312586) (lf 16980549813) (lf 16980549813))) (node (node (lf 14026940553) (lf 13086515224) (lf 882796795557085222) (lf 14026940553)) (node (lf 101717107859607) (lf 963849490866044944) (lf 91266713616422) (lf 101717107859607)) (node (lf 12839492374438441861148) (lf 8043699249423435006004) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68727732084845) (lf 81368088805396) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127515) (lf 783715955829489692) (lf 945866981549686858) (lf 14698127515)) (node (lf 11658900734477227950108) (lf 810733698323546136) (lf 127550597431356) (lf 11658900734477227950108)) (node (lf 7986815079) (lf 113254932742208) (lf 7986815079) (lf 7986815079)) (node (lf 3162371) (lf 1004400584578973734) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3408193) (lf 114362363404356) (lf 1597575)) (node (lf 30239724199943) (lf 981891933365026870) (lf 936846588960456724) (lf 30239724199943)) (node (lf 59929625469003) (lf 7527082315773431414812) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200706664) (lf 8855446074954330406990) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887797105876965343236) (lf 3162467) (lf 1099005867393450088) (lf 9887797105876965343236)) (node (lf 102816619602099) (lf 1008918477656555596) (lf 945866977925742628) (lf 102816619602099)) (node (lf 1613973) (lf 837765192497971246) (lf 1613973) (lf 1613973)) (node (lf 16577880247) (lf 14966390892) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161240211) (lf 878300893047848976) (lf 945849389363642410) (lf 14161240211)) (node (lf 66524816023607) (lf 6862999522521609830416) (lf 1098976173398392882) (lf 66524816023607)) (node (lf 1585320401457348640) (lf 9298239976024551850036) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 140754468946164) (lf 81370236551188) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 51131384569877) (lf 963859940924637212) (lf 134149546344540) (lf 51131384569877)) (node (lf 581699) (lf 837768490630152216) (lf 9003056050843736145988) (lf 581699)) (node (lf 66528037642343) (lf 1117005965339246656) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 1044926379995160614) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 114362497622086) (lf 13221568645)) (node (lf 7046897701) (lf 981891933633462330) (lf 7453367392674450538516) (lf 7046897701)) (node (lf 114362968211596) (lf 85766739329052) (lf 114362968211596) (lf 114362968211596)) (node (lf 8255332403) (lf 9298276029010826690656) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 3482023) (lf 81372987555860) (lf 1171471)) (node (lf 64325524299827) (lf 981902379597906006) (lf 127550597431332) (lf 64325524299827)) (node (lf 2040023) (lf 8265069182209072152622) (lf 2040023) (lf 2040023)) (node (lf 16712130793) (lf 122604942229516) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537312389) (lf 1008895936393117712) (lf 891813890416492600) (lf 10537312389)) (node (lf 136351858475188) (lf 927820693310537744) (lf 882806689282687032) (lf 136351858475188)) (node (lf 1892581) (lf 7896125297933001785398) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 122607492284452) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 837765199141748782) (lf 7231952416195958210572) (lf 270351)) (node (lf 15369543813) (lf 1116992771199516696) (lf 9003056054142271029322) (lf 15369543813)) (node (lf 131957033582820) (lf 927853678659469384) (lf 131957033582820) (lf 131957033582820)) (node (lf 3522841) (lf 860288695843356722) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 111057922941002) (lf 13355835527)) (node (lf 15772115115) (lf 117658683621440) (lf 1044916484390486036) (lf 15772115115)) (node (lf 114912858316945) (lf 7600977378459460927516) (lf 114912858316945) (lf 114912858316945)) (node (lf 13724918087124272316468) (lf 14966390820) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222791) (lf 3219847) (lf 93467615510564) (lf 11745222791)) (node (lf 134702322573461) (lf 1135030264486920288) (lf 828753594928267302) (lf 134702322573461)) (node (lf 999919527894007962) (lf 98960878862388) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8389615707) (lf 76973062479884) (lf 8389615707) (lf 8389615707))) (node (node (lf 963870385950048390) (lf 13086752792) (lf 134149546344508) (lf 963870385950048390)) (node (lf 138001260044443) (lf 7896125277042280857616) (lf 107758314094652) (lf 138001260044443)) (node (lf 7315726437) (lf 1135009369000771642) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 14966980644) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826971) (lf 1116999921649516590) (lf 7453376395475658784780) (lf 1826971)) (node (lf 1035945575865442498) (lf 113254932742168) (lf 1099005860212703324) (lf 1035945575865442498)) (node (lf 1126030764498567338) (lf 1008926169741606984) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3326245) (lf 1004410481391730744) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 90119) (lf 3473719) (lf 12818546748) (lf 90119)) (node (lf 1335331) (lf 1116999922052169780) (lf 81367887282196) (lf 1335331)) (node (lf 120410416455883) (lf 1117015860944044056) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 9298140910026889052236) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3244381) (lf 115455969452114) (lf 11476770955)) (node (lf 16174669969) (lf 113260637044808) (lf 13959135268) (lf 16174669969)) (node (lf 12470512451469747699730) (lf 9298167905236374257692) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147495) (lf 115461539823698) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 13086818339) (lf 945847190340386854) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 1116971880478343184) (lf 936849888971784234) (lf 7010591510958326464662)) (node (lf 1826911) (lf 9298077846437966217268) (lf 1826911) (lf 1826911)) (node (lf 70926889558077) (lf 882786897200971796) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698111115) (lf 819744752848519196) (lf 1098989368880562250) (lf 14698111115)) (node (lf 516151) (lf 85766739034136) (lf 8560199085085080240196) (lf 516151)) (node (lf 6912794663) (lf 131948912115776) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 882810541465698342) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3522881) (lf 107764958068804) (lf 1335443)) (node (lf 100617059360903) (lf 1080971125167358006) (lf 9002812830075578630164) (lf 100617059360903)) (node (lf 51132458639373) (lf 8855247889082935050268) (lf 51132458639373) (lf 51132458639373)) (node (lf 141303419314385) (lf 8855419057754612645974) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 86321394720907) (lf 3342691) (lf 747674513084563468) (lf 86321394720907)) (node (lf 6863008549520194945170) (lf 1135019267223158860) (lf 1098989367538040868) (lf 6863008549520194945170)) (node (lf 1761367) (lf 963865983540789294) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 860268902083624972) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496403) (lf 89619861864464) (lf 1098971776694517802) (lf 15944596496403)) (node (lf 4362543157) (lf 8043591143241168617488) (lf 9002893911361545863218) (lf 4362543157)) (node (lf 17248821457) (lf 9297996782744185028662) (lf 17248821457) (lf 17248821457)) (node (lf 1056891) (lf 1044957719029415956) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280084) (lf 1008895937198424092) (lf 936830095748923404) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 927840484519739416) (lf 1098992671576195142) (lf 1630403)) (node (lf 66528037642341) (lf 1117010363385823296) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 122606687453222) (lf 3490065) (lf 3490065)))) (node (node (node (lf 882786900221427845) (lf 3424585) (lf 122608834805830) (lf 882786900221427845)) (node (lf 162734700691492) (lf 1080971125435793466) (lf 882786898073387028) (lf 162734700691492)) (node (lf 12322920488879339945998) (lf 1008892084880932892) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 122608700391487) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 3228021) (lf 828743704423890964) (lf 5301739535)) (node (lf 33538930286629) (lf 1135024764781297750) (lf 7231889380094826070054) (lf 33538930286629)) (node (lf 1794139) (lf 6863008549512073887796) (lf 1794139) (lf 1794139)) (node (lf 17249018101) (lf 1004411577950584844) (lf 17249018101) (lf 17249018101))) (node (node (lf 1677910035) (lf 1116999919636250640) (lf 101164197314616) (lf 1677910035)) (node (lf 16644513972) (lf 1080943082922835984) (lf 909828287046959160) (lf 16644513972)) (node (lf 1876131) (lf 8043708257722201391158) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 14965768228) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 918829992434565166) (lf 828739304498331660) (lf 188431)) (node (lf 56630151028807) (lf 1116994970222805016) (lf 1098993771758911570) (lf 56630151028807)) (node (lf 1925227) (lf 1080976068271767624) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 882810542271004722) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7305658333200028598407) (lf 3227987) (lf 115462680338514) (lf 7305658333200028598407)) (node (lf 1433647) (lf 119852807774272) (lf 114360349671460) (lf 1433647)) (node (lf 132506252353741) (lf 8855355975473992138780) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712114419) (lf 105015306944562) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187857) (lf 3441021) (lf 107761266884644) (lf 1187857)) (node (lf 1098979476296319124) (lf 1135039060579942512) (lf 882796790993616934) (lf 1098979476296319124)) (node (lf 53332555817037) (lf 981883680853590068) (lf 53332555817037) (lf 53332555817037)) (node (lf 8255135803) (lf 105013292859412) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345598996) (lf 113262784528408) (lf 107761267081284) (lf 10330428900450345598996)) (node (lf 1126004372998013082) (lf 9298077826646756917264) (lf 114362497417276) (lf 1126004372998013082)) (node (lf 7852630117) (lf 8265060181606887161914) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 12818546724) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 837768497676632116) (lf 8560199054298754662412) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 136347495497752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630630988) (lf 1117015860944044104) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457321) (lf 945857083193573432) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 14966161468) (lf 1106053)) (node (lf 417827) (lf 837769597188259894) (lf 945837291111481364) (lf 417827)) (node (lf 8043708269824413548682) (lf 1135043453861691416) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 9150666036628746534988) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 3318163) (lf 127550328922204) (lf 13624369291)) (node (lf 32439284441139) (lf 123158389325896) (lf 909834881834975268) (lf 32439284441139)) (node (lf 14698569875) (lf 6715425586424339398702) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 12818907228) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570256915) (lf 79167186206736) (lf 1098969577671262246) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 702640711002193936) (lf 9002893906963499352106) (lf 9076653868811560468630)) (node (lf 778319) (lf 9150548929844295155764) (lf 778319) (lf 778319)) (node (lf 68727329235005) (lf 909832138022010900) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 15944730714125) (lf 89620667170844) (lf 13959757932) (lf 15944730714125)) (node (lf 1564847) (lf 1080949679992307736) (lf 1044949475913433156) (lf 1564847)) (node (lf 15638257831) (lf 963882476215304256) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 1004413778718703654) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1044942872669577284) (lf 1409392645)) (node (lf 819750800901554310) (lf 1135014320695902262) (lf 9002839851673342902292) (lf 819750800901554310)) (node (lf 114912724082829) (lf 7527091322972686172188) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153054011731804368) (lf 9298239994716249522262) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10537279629) (lf 3260781) (lf 891789701160681484) (lf 10537279629)) (node (lf 8929061901273685835922) (lf 1008919577168183374) (lf 13959528484) (lf 8929061901273685835922)) (node (lf 12617996332616565440534) (lf 1135002771931004974) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259515496) (lf 76972189581324) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182836931263069331474) (lf 107212047974416) (lf 891810591881609266) (lf 10182836931263069331474)) (node (lf 8120639541) (lf 9297969740255699828752) (lf 114361557811256) (lf 8120639541)) (node (lf 876645) (lf 981884780365217846) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 1098983322371915796) (lf 1007735) (lf 1007735))) (node (node (lf 720662262378037388) (lf 1116982328255512604) (lf 114358604824588) (lf 720662262378037388)) (node (lf 55530505183301) (lf 1116991671687872536) (lf 1044949476316086346) (lf 55530505183301)) (node (lf 8121098345) (lf 1117012562409111616) (lf 8121098345) (lf 8121098345)) (node (lf 3277077) (lf 882798991828877354) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 1099000917913403462) (lf 4764917767)) (node (lf 10994520702000933650442) (lf 4832362531) (lf 909808495837659156) (lf 10994520702000933650442)) (node (lf 114912858267791) (lf 918820090991411228) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 122604942852108) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 3252619) (lf 909808497716707348) (lf 5301723143)) (node (lf 64325255864357) (lf 1080983770423492698) (lf 765703203366191142) (lf 64325255864357)) (node (lf 50033349713947) (lf 9150404814656219037748) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712114361) (lf 945860934504169484) (lf 16712114361) (lf 16712114361))) (node (node (lf 5838659603) (lf 95668450738200) (lf 107761266884668) (lf 5838659603)) (node (lf 33539064422427) (lf 927820693310603280) (lf 1098992670636671032) (lf 33539064422427)) (node (lf 1892515) (lf 9298239977124063477814) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 108864469516324) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 963865988708352046) (lf 1044912086343712780) (lf 1319067)) (node (lf 56630687883271) (lf 113254932676632) (lf 127557308350568) (lf 56630687883271)) (node (lf 7449960523) (lf 981897974504865864) (lf 7449960523) (lf 7449960523)) (node (lf 3473695) (lf 105015306584114) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9195012228) (lf 3359063) (lf 127557309030504) (lf 9195012228)) (node (lf 11142328850567594852390) (lf 123151745310784) (lf 945849385739436068) (lf 11142328850567594852390)) (node (lf 1080987069898670284) (lf 8043708243428550230044) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 139104933028069) (lf 9127321660) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 149535729000462) (lf 3359103) (lf 115457848393764) (lf 149535729000462)) (node (lf 1499191) (lf 783705503086870544) (lf 1044926379994873894) (lf 1499191)) (node (lf 51133398229021) (lf 1135006070465888308) (lf 51133398229021) (lf 51133398229021)) (node (lf 16980598971) (lf 747678908379611156) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 123156241842200) (lf 909835985507401798) (lf 1269787)) (node (lf 68723839311931) (lf 9298122862643030704144) (lf 115462680231996) (lf 68723839311931)) (node (lf 7852564517) (lf 8265069188806141919290) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 127558314950692) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 107214463828020) (lf 1044949472155336716) (lf 4362346525)) (node (lf 180326886875206) (lf 981896874993221656) (lf 180326886875206) (lf 180326886875206)) (node (lf 13429788191944845590604) (lf 1135043453861691464) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3309867) (lf 1044957721445335096) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1004411581708681284) (lf 1597573)) (node (lf 10773348927598900822020) (lf 918834390481076278) (lf 936839991890591764) (lf 10773348927598900822020)) (node (lf 1679437) (lf 6715425576528734748700) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242088) (lf 8855401038958056620110) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559941) (lf 3473761) (lf 127556167499880) (lf 15944059559941)) (node (lf 92484965266054652776169490) (lf 138551552344136) (lf 107759387836452) (lf 92484965266054652776169490)) (node (lf 1728661) (lf 8264952088618760306734) (lf 1728661) (lf 1728661)) (node (lf 16712130791) (lf 127552476479583) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 734172510832263184) (lf 882798994580340778) (lf 12013707411)) (node (lf 31339772813337) (lf 8264843985735028801552) (lf 936849889508655154) (lf 31339772813337)) (node (lf 1827023) (lf 8855446060660679245876) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 122609506353172) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537319477261) (lf 918823944650850332) (lf 115457848606802) (lf 33537319477261)) (node (lf 11806492703664705601568) (lf 918829986595848216) (lf 9002956971651933814852) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 1117004865827602496) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 1004418176765280294) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 122608700719172) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 918836589504331834) (lf 945837291111677972) (lf 8486322024707295297670)) (node (lf 936861435992506508) (lf 8264979100320919928860) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7852679219) (lf 9298239996915272777818) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479093893) (lf 3375473) (lf 76974941503500) (lf 112710479093893)) (node (lf 31339638579221) (lf 1117005970372755534) (lf 1098993765584617508) (lf 31339638579221)) (node (lf 16577650887) (lf 7600977388355065577518) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710125199416) (lf 860285394758287372) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 99516339626131) (lf 927848735286345744) (lf 97865662562354) (lf 99516339626131)) (node (lf 66524816023577) (lf 837748700360425488) (lf 1098979471933276216) (lf 66524816023577)) (node (lf 942187) (lf 1135007169977516086) (lf 942187) (lf 942187)) (node (lf 974943) (lf 122606686879780) (lf 974943) (lf 974943))) (node (node (lf 86321998758028) (lf 810743601377476654) (lf 7231871351402665394188) (lf 86321998758028)) (node (lf 11953940559313576148996) (lf 918834384642424856) (lf 9002956974950468698186) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 1135030259721961536) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408153) (lf 1044940128319766570) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 111057050501194) (lf 10134560903)) (node (lf 12550791339) (lf 112161125400640) (lf 1044949472692207636) (lf 12550791339)) (node (lf 8781650092566125265038) (lf 1008892084880998428) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867061) (lf 122605479723028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745239183) (lf 3473785) (lf 1044916486538067988) (lf 11745239183)) (node (lf 64325524299797) (lf 1080987066810892384) (lf 7453286337776762372134) (lf 64325524299797)) (node (lf 138003407855819) (lf 7527109350565335220276) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712016057) (lf 122604942491660) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429642899) (lf 107214597963800) (lf 115457848393788) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 1080943082922901520) (lf 9003056044246666379320) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 981886979388473402) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 111057050353700) (lf 1958079) (lf 1958079))) (node (node (lf 1826977) (lf 1008913530592428078) (lf 882782498953134092) (lf 1826977)) (node (lf 127008023109831) (lf 131948912050200) (lf 115455969427538) (lf 127008023109831)) (node (lf 16040943787) (lf 981902372551442504) (lf 16040943787) (lf 16040943787)) (node (lf 3195173) (lf 1099000916571226162) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1812045835) (lf 3539287) (lf 14966980716) (lf 1812045835)) (node (lf 11745452175) (lf 131948912074816) (lf 114361155076132) (lf 11745452175)) (node (lf 1080987069898670224) (lf 8855401011470265925660) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 136905641205941) (lf 107761267105860) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731940489) (lf 3473791) (lf 134149546344484) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 79169132363792) (lf 909818391442309158) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 1116991671688036404) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 860285395295158292) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 136350381572120) (lf 1044943974328762438) (lf 6107389979)) (node (lf 35738221977629) (lf 9298167898639304491024) (lf 134154378182716) (lf 35738221977629)) (node (lf 16443547845) (lf 9150666026733141884986) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 134153237332004) (lf 17249018097) (lf 17249018097))) (node (node (lf 6509830169) (lf 963877534721294388) (lf 8560235083095773691916) (lf 6509830169)) (node (lf 58829979623499) (lf 1135019264605519896) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211047) (lf 8855365009061525962828) (lf 7584211047) (lf 7584211047)) (node (lf 3457327) (lf 107764957872188) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 115461539381308) (lf 155653)) (node (lf 15100813469) (lf 1116991671687872547) (lf 1098955282677858316) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 1008926169741606936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 9150548943038434689100) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3490139) (lf 1044950575089516626) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 138549404860480) (lf 1044936275599491108) (lf 8781505959233624260750)) (node (lf 63228026183699) (lf 9298140883638609985564) (lf 63228026183699) (lf 63228026183699)) (node (lf 16443547829) (lf 122609103601738) (lf 16443547829) (lf 16443547829))) (node (node (lf 14027071633) (lf 89620667195420) (lf 891803994811842598) (lf 14027071633)) (node (lf 135802102669479) (lf 981863889643962384) (lf 1098969576328888358) (lf 135802102669479)) (node (lf 105181121531399715726917660) (lf 8265060178308352278580) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68727732084829) (lf 105013293056020) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550627475) (lf 878297595318222876) (lf 111059801964618) (lf 12550627475)) (node (lf 11658900736126696718364) (lf 819740897712504856) (lf 7453376426261984362564) (lf 11658900736126696718364)) (node (lf 7047274567) (lf 117653516124224) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 860288695038050342) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3440961) (lf 945863686705791044) (lf 1204363)) (node (lf 56628540203047) (lf 1008906383028650038) (lf 801722103706828820) (lf 56628540203047)) (node (lf 51132458688525) (lf 7600869292068403839004) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507192074449) (lf 9150593980134220103758) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9887797112474236461066) (lf 3228003) (lf 134155384815724) (lf 9887797112474236461066)) (node (lf 100617462112403) (lf 1008918479804039244) (lf 111056849027108) (lf 100617462112403)) (node (lf 2007189) (lf 7600896323561772761134) (lf 2007189) (lf 2007189)) (node (lf 16577781975) (lf 134153237495924) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 878301992559493136) (lf 93467615920170) (lf 14161436819)) (node (lf 3825655833) (lf 810727102059282448) (lf 7453367409167124955186) (lf 3825655833)) (node (lf 12987084341976450695200) (lf 9298276004821570879540) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17181942010) (lf 122605479362580) (lf 17181942010) (lf 17181942010))) (node (node (lf 51131384569869) (lf 963877533110681628) (lf 127552476512360) (lf 51131384569869)) (node (lf 614467) (lf 98960341893144) (lf 1098986069003436100) (lf 614467)) (node (lf 7584161895) (lf 1135020364117164096) (lf 7584161895) (lf 7584161895)) (node (lf 3408145) (lf 1044957720237375526) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 122609506762822) (lf 10000375941)) (node (lf 162731479318564) (lf 1008908582051905594) (lf 936856484565254164) (lf 162731479318564)) (node (lf 1695823) (lf 918820090991345692) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 9298276037806919712880) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 3506545) (lf 747678911131074580) (lf 1140973579)) (node (lf 29140480991253) (lf 1008923977362178134) (lf 134148204101668) (lf 29140480991253)) (node (lf 16711950551) (lf 9298086850338686091310) (lf 16711950551) (lf 16711950551)) (node (lf 136905775456441) (lf 882810539720867852) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12147990677) (lf 1008913528579162128) (lf 909828288926007352) (lf 12147990677)) (node (lf 136351858475188) (lf 963849490866372624) (lf 936857586492817464) (lf 136351858475188)) (node (lf 1925349) (lf 8265060179407863906358) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 105015708942372) (lf 2105583) (lf 2105583))) (node (node (lf 778273) (lf 95668450885678) (lf 7453313345080875483148) (lf 778273)) (node (lf 1026932878448541828) (lf 1135007169977434136) (lf 1098989367538319434) (lf 1026932878448541828)) (node (lf 136355080093924) (lf 963882476215304264) (lf 136355080093924) (lf 136355080093924)) (node (lf 3375389) (lf 1004403883919212594) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 122609103372362) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 117660831105088) (lf 81371108966420) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 7896125283639350624284) (lf 132506252353743) (lf 132506252353743)) (node (lf 13724936101522781798452) (lf 91268592689190) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892706439) (lf 3375485) (lf 97865662087204) (lf 13892706439)) (node (lf 134702591025301) (lf 1117024659922944112) (lf 936849888703348774) (lf 134702591025301)) (node (lf 1126021967331868826) (lf 918833285130879028) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8389615675) (lf 122604942622732) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759301653) (lf 13086818328) (lf 891820487486259268) (lf 31337759301653)) (node (lf 855786745484361882) (lf 8265060158517142978576) (lf 1044942872669356092) (lf 855786745484361882)) (node (lf 7852597349) (lf 1080966172667084858) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 115461539381284) (lf 8658067553) (lf 8658067553))) (node (node (lf 1237135) (lf 1135002774548742190) (lf 936857583540027404) (lf 1237135)) (node (lf 963883583311200390) (lf 119852807815192) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930667) (lf 1080983764853276744) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162407) (lf 1004411580903374904) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 6376095804) (lf 155659)) (node (lf 303139) (lf 1135006073083625524) (lf 882786895388770324) (lf 303139)) (node (lf 120410282221707) (lf 1135030259721961496) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943823) (lf 8855446073854818779212) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3277149) (lf 122609640243282) (lf 13624254603)) (node (lf 1974417) (lf 113262784528456) (lf 6174507044) (lf 1974417)) (node (lf 12470512453668770955282) (lf 9150666010240467468316) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 115457848500306) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 112161125400643) (lf 91268592664614) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 1134986279256260624) (lf 1044928579018129450) (lf 9076653869361651925158)) (node (lf 794719) (lf 8043708256622689763380) (lf 794719) (lf 794719)) (node (lf 70926889492573) (lf 1004410478975811604) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698373275) (lf 878301993364799516) (lf 115462680674386) (lf 14698373275)) (node (lf 516143) (lf 918820090991050776) (lf 909834884116725828) (lf 516143)) (node (lf 16040927463) (lf 136347495497792) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 882796792805621798) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3547567) (lf 107758515617860) (lf 1597587)) (node (lf 127005875364007) (lf 1116992774085738550) (lf 828743699323617300) (lf 127005875364007)) (node (lf 59928551661581) (lf 9150395794262824747036) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952553) (lf 9298140915524447191126) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537246859) (lf 3211625) (lf 828739306377379852) (lf 10537246859)) (node (lf 8929061901273753084066) (lf 1135019269370642508) (lf 115462680231972) (lf 8929061901273753084066)) (node (lf 65426781003847) (lf 1008901980485582894) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 666609717040283660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15944596496389) (lf 79169334018064) (lf 828760197098307634) (lf 15944596496389)) (node (lf 35737953542169) (lf 8264952072126085890064) (lf 8560199075189475590194) (lf 35737953542169)) (node (lf 15101206689) (lf 100060390490166) (lf 15101206689) (lf 15101206689)) (node (lf 1056887) (lf 105013293449236) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 1008913529384468508) (lf 8559955859918876213260) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 981883680853491736) (lf 1044943972181180486) (lf 1663171)) (node (lf 7584161893) (lf 1135024762163740736) (lf 7584161893) (lf 7584161893)) (node (lf 3522833) (lf 1098983323579875366) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1105927) (lf 3457353) (lf 1044957722384859206) (lf 1105927)) (node (lf 1400875) (lf 1116994973108994106) (lf 936857584076898324) (lf 1400875)) (node (lf 12322920488879339913230) (lf 1080949679992602652) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 127558314950719) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239499) (lf 3277173) (lf 81372987752468) (lf 3154239499)) (node (lf 33538930286613) (lf 1135024766928781398) (lf 7453250308979743342630) (lf 33538930286613)) (node (lf 51133398278219) (lf 819754092523339828) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 909832137485139980) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1677910023) (lf 1134996725959720976) (lf 1044936277747367992) (lf 1677910023)) (node (lf 1531963) (lf 1116971880478670864) (lf 114361558073400) (lf 1531963)) (node (lf 1925351) (lf 9150512902146787754038) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 107764957872164) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 918841538044854318) (lf 882782497342455820) (lf 778263)) (node (lf 56630687899719) (lf 1135009369000722456) (lf 127557308317788) (lf 56630687899719)) (node (lf 7449976939) (lf 1117004865827602504) (lf 7449976939) (lf 7449976939)) (node (lf 3522845) (lf 1004410480989077554) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79174032212100) (lf 3277139) (lf 122609641062482) (lf 79174032212100)) (node (lf 61026049810471) (lf 119859854393408) (lf 91265639432228) (lf 61026049810471)) (node (lf 123709085556881) (lf 9150503880653881835548) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905641320629) (lf 122607492988978) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224996691971784716) (lf 3473789) (lf 108860778528804) (lf 1224996691971784716)) (node (lf 1098979476296319124) (lf 1135043456478969976) (lf 909818389160493094) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 1008905279020466228) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 81370236092436) (lf 16980599027) (lf 16980599027))) (node (node (lf 1261038683667218452) (lf 117658683621400) (lf 1044942874817134660) (lf 1261038683667218452)) (node (lf 9224227823600260169882) (lf 7896134284241535614992) (lf 111056849027132) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 8855355991966666555450) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 6376095780) (lf 8658034753) (lf 8658034753))) (node (node (lf 1318945) (lf 98960341893155) (lf 909804097791148044) (lf 1318945)) (node (lf 57729259987013) (lf 138546787188760) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314408036) (lf 1135030259721961544) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 1004418177973239864) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 134153237332028) (lf 1138821)) (node (lf 1368227) (lf 100066497396790) (lf 81370034765844) (lf 1368227)) (node (lf 8634004080183119200394) (lf 6641611578635998052380) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 9298239989218691383372) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 3375457) (lf 127558314950748) (lf 13624500363)) (node (lf 63225610018867) (lf 131952334995528) (lf 114362363183140) (lf 63225610018867)) (node (lf 8929206034056095482002) (lf 6862999539014284247086) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 9127583836) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570453523) (lf 89619861536784) (lf 801734201287524394) (lf 5570453523)) (node (lf 1515577) (lf 702640711539064848) (lf 936859784576581674) (lf 1515577)) (node (lf 1843423) (lf 8265123228703135580212) (lf 1843423) (lf 1843423)) (node (lf 68726792364093) (lf 909808494965243924) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237069845) (lf 107212853215260) (lf 134154378346612) (lf 51129237069845)) (node (lf 11806208975238779568160) (lf 1116978477548142616) (lf 114362363510852) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 981896874993221696) (lf 16040911047) (lf 16040911047)) (node (lf 3408135) (lf 122609506500646) (lf 3408135) (lf 3408135)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 1044957722250641476) (lf 2483134469)) (node (lf 1035927981531652258) (lf 102265520652346) (lf 891794094777925652) (lf 1035927981531652258)) (node (lf 112713566560397) (lf 837755296893321244) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 8855446081551400173658) (lf 1990771) (lf 1990771))) (node (node (lf 112710479126669) (lf 3309933) (lf 909804099670196236) (lf 112710479126669)) (node (lf 1482805) (lf 1008919579315667022) (lf 134154378182692) (lf 1482805)) (node (lf 12618104422856248672278) (lf 918829986596061230) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 122604942032908) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182836929063844724740) (lf 918823943845543952) (lf 114361155780658) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 819734301314039824) (lf 101161244262456) (lf 66524279119897)) (node (lf 942181) (lf 1008906378532094006) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 1099000914557960212) (lf 1007727) (lf 1007727))) (node (node (lf 720662262378037388) (lf 1116999920441557020) (lf 1044912086343516172) (lf 720662262378037388)) (node (lf 11953940561512800755778) (lf 1135006070465789976) (lf 114362766164042) (lf 11953940561512800755778)) (node (lf 7584161865) (lf 1135026961187029056) (lf 7584161865) (lf 7584161865)) (node (lf 3293461) (lf 1004410480452206634) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 122609506795594) (lf 4765048839)) (node (lf 10994736881380318601250) (lf 10939334720) (lf 9002920916466635718676) (lf 10994736881380318601250)) (node (lf 8781650092566125297862) (lf 927827290380369948) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16309182643) (lf 81372987777044) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 3375481) (lf 114359142514708) (lf 5301985295)) (node (lf 64325255864341) (lf 1117012567442522202) (lf 6789203551122010554406) (lf 64325255864341)) (node (lf 104576584825608357357961290) (lf 9297978767246163886132) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018089) (lf 945832893937762316) (lf 17249018089) (lf 17249018089))) (node (node (lf 5838659591) (lf 107214061027352) (lf 108860778528828) (lf 5838659591)) (node (lf 32439015923739) (lf 963849490866438160) (lf 101162318266424) (lf 32439015923739)) (node (lf 1990891) (lf 102259413745722) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 108858027065380) (lf 2023647) (lf 2023647))) (node (node (lf 1319063) (lf 963877534318641198) (lf 76973062193164) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 117653516058648) (lf 1099005866386817128) (lf 98531217821735768226848834)) (node (lf 8255266891) (lf 1008919572671742024) (lf 8255266891) (lf 8255266891)) (node (lf 3490079) (lf 122607492628530) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9664798854) (lf 3424599) (lf 127557308317791) (lf 9664798854)) (node (lf 11142328850567594852366) (lf 123158389325888) (lf 828760191729549348) (lf 11142328850567594852366)) (node (lf 1008921229322190992) (lf 8265069172313467502620) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980582645) (lf 12818907196) (lf 16980582645) (lf 16980582645))) (node (node (lf 149535729000460) (lf 3383707) (lf 9127559204) (lf 149535729000460)) (node (lf 31339772796967) (lf 810727101253746704) (lf 91266713354278) (lf 31339772796967)) (node (lf 68725718605853) (lf 918833285130944564) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 1004393986301149204) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378251) (lf 123158389325848) (lf 114362497957958) (lf 1946378251)) (node (lf 33539064504349) (lf 8265123208911926280208) (lf 13959397436) (lf 33539064504349)) (node (lf 6778560549) (lf 8855446063959214129210) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 12818677796) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830173) (lf 107214463893556) (lf 114358605414412) (lf 6509830173)) (node (lf 180326886875204) (lf 1008918473160097816) (lf 180326886875204) (lf 180326886875204)) (node (lf 13429788193594314358860) (lf 7896134317226884448332) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3326251) (lf 122607895412792) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3326269) (lf 909834889686761540) (lf 1138823)) (node (lf 1368103) (lf 918841538581725238) (lf 747678908178284564) (lf 1368103)) (node (lf 51132458688581) (lf 6862999529118679597084) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657386792662171752) (lf 9298122896727891165262) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42333143965709) (lf 3490145) (lf 127550597431391) (lf 42333143965709)) (node (lf 92487031319406406334308386) (lf 927853686511222860) (lf 1098986069003108388) (lf 92487031319406406334308386)) (node (lf 16443400389) (lf 9150395804158429397038) (lf 16443400389) (lf 16443400389)) (node (lf 16712130775) (lf 127558315212904) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 878287698908119056) (lf 891806193835098154) (lf 14161191059)) (node (lf 66524279136309) (lf 9297861653864642740240) (lf 8560118010396182773810) (lf 66524279136309)) (node (lf 1843297) (lf 9150593965840568942644) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 945837291984273428) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129505521677) (lf 918841536836894748) (lf 1098993766927073362) (lf 51129505521677)) (node (lf 11806492703664705568800) (lf 1116988373152940056) (lf 1044942872669552708) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 1135019264605519936) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 105014501277734) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 1098986074036666436) (lf 4630814725)) (node (lf 3825524773) (lf 927843788759089210) (lf 81370034962452) (lf 3825524773)) (node (lf 936861435992506508) (lf 8855274910680699322396) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986896979) (lf 9298276025712291807322) (lf 7986896979) (lf 7986896979))) (node (node (lf 13758472325) (lf 3408241) (lf 1044912088491556876) (lf 13758472325)) (node (lf 64325255864371) (lf 1135020366734786638) (lf 127550328897572) (lf 64325255864371)) (node (lf 14430036119) (lf 8265060175009817395246) (lf 14430036119) (lf 14430036119)) (node (lf 136905775554793) (lf 860288693293219852) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312403) (lf 963877532305375248) (lf 1098976174741028914) (lf 10537312403)) (node (lf 8120639513) (lf 9297996761853464100880) (lf 7453367412465659838520) (lf 8120639513)) (node (lf 876579) (lf 918834384642572342) (lf 876579) (lf 876579)) (node (lf 909407) (lf 105014769303588) (lf 909407) (lf 909407))) (node (node (lf 87971467526284) (lf 878300895061114926) (lf 765688906493804556) (lf 87971467526284)) (node (lf 11953940561512599404548) (lf 927841584031383576) (lf 1044946171204436042) (lf 11953940561512599404548)) (node (lf 136905372803301) (lf 1117024657037197376) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424537) (lf 1044957720505810986) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 122609103241290) (lf 11208302727)) (node (lf 11745452171) (lf 112163272884288) (lf 1098992668220751892) (lf 11745452171)) (node (lf 8781650092016033906830) (lf 1080949679992668188) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 9127321636) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892722831) (lf 3506553) (lf 81372988145684) (lf 13892722831)) (node (lf 64324987297813) (lf 1080987068958376032) (lf 936846590168416294) (lf 64324987297813)) (node (lf 120410684874907) (lf 8264979113515059462196) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360888) (lf 1044940126306500620) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159239) (lf 102265520603160) (lf 9127559228) (lf 12282159239)) (node (lf 102816351084699) (lf 1116971880478736400) (lf 1098979471933669432) (lf 102816351084699)) (node (lf 1990819) (lf 1008908577555349562) (lf 1990819) (lf 1990819)) (node (lf 1827007) (lf 122609103093796) (lf 1827007) (lf 1827007))) (node (node (lf 1269911) (lf 1080959579020197934) (lf 8560172032700990390284) (lf 1269911)) (node (lf 118211393151111) (lf 136347495432216) (lf 1098993765584699474) (lf 118211393151111)) (node (lf 16846250187) (lf 1008923970718318664) (lf 16846250187) (lf 16846250187)) (node (lf 3227941) (lf 105015708975160) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2885787659) (lf 3359067) (lf 134154378182751) (lf 2885787659)) (node (lf 16040452267) (lf 131954482479168) (lf 97863783039012) (lf 16040452267)) (node (lf 1080987069898653840) (lf 9298122869240100470812) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16712114357) (lf 122608700948548) (lf 16712114357) (lf 16712114357))) (node (node (lf 114908697043081) (lf 3506559) (lf 765703205245239334) (lf 114908697043081)) (node (lf 101717107957927) (lf 79169669234704) (lf 1044949473900167206) (lf 101717107957927)) (node (lf 68725718491165) (lf 1135006070465953844) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 1004400583371014164) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 136352529055768) (lf 108860778840134) (lf 10537361555)) (node (lf 68723839311925) (lf 9298239956233342550032) (lf 1098993765584617532) (lf 68723839311925)) (node (lf 134155989721284) (lf 9298239979323086733370) (lf 134155989721284) (lf 134155989721284)) (node (lf 17249018081) (lf 134155384815652) (lf 17249018081) (lf 17249018081))) (node (node (lf 4362346513) (lf 981883685752750132) (lf 1044912086343974924) (lf 4362346513)) (node (lf 50032947060747) (lf 963883575726948376) (lf 50032947060747) (lf 50032947060747)) (node (lf 7584211023) (lf 9150512914241415659596) (lf 7584211023) (lf 7584211023)) (node (lf 3506479) (lf 107758515421244) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 115455096930364) (lf 286725)) (node (lf 15100813457) (lf 1116991674574110772) (lf 801722100888141844) (lf 15100813457)) (node (lf 99740291233316286277107722) (lf 1135026961187029016) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 9298122895628379537484) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3539291) (lf 1044950569250971730) (lf 9597722763)) (node (lf 1433745) (lf 138551552344128) (lf 1098979471933243428) (lf 1433745)) (node (lf 12470512453668972421186) (lf 8855446047466539712540) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9298276040563618513076) (lf 13960208520) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7674566190327676371080) (lf 13086752803) (lf 909818393321357350) (lf 7674566190327676371080)) (node (lf 100617327796375) (lf 1008885487810838544) (lf 801734196187250730) (lf 100617327796375)) (node (lf 12839492372788972978204) (lf 8855355988668131672116) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 70926889558125) (lf 122605479100436) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111123) (lf 810737553593761820) (lf 1044946173352017994) (lf 14698111123)) (node (lf 532543) (lf 837755296490422296) (lf 936859786321412164) (lf 532543)) (node (lf 7047274535) (lf 119852807815232) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 1004403883113906214) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3473729) (lf 945863680263340100) (lf 1335435)) (node (lf 56628003266567) (lf 1008913531129298998) (lf 8560090972305744085012) (lf 56628003266567)) (node (lf 59928551710733) (lf 8043591149838238384156) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194345) (lf 9298167932724164952142) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797112474035109892) (lf 3260771) (lf 666609719791747084) (lf 9887797112474035109892)) (node (lf 133603213615283) (lf 1080976073842098252) (lf 1044946171204288548) (lf 133603213615283)) (node (lf 16443285653) (lf 95662343979054) (lf 16443285653) (lf 16443285653)) (node (lf 16577781943) (lf 134149546344543) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 837759150552727568) (lf 1044928581165973546) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 810727102596153360) (lf 8560172053591711318066) (lf 8120639543)) (node (lf 12987084341976450695200) (lf 837769590544482358) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16980590836) (lf 1044940126843371540) (lf 16980590836) (lf 16980590836))) (node (node (lf 85835946946058649289785356) (lf 981874339434151964) (lf 1099005861554978920) (lf 85835946946058649289785356)) (node (lf 680003) (lf 98960878764056) (lf 909835982554611782) (lf 680003)) (node (lf 8121032807) (lf 1008923970718318656) (lf 8121032807) (lf 8121032807)) (node (lf 3440913) (lf 105014501408806) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3375433) (lf 945864779774967878) (lf 13221601413)) (node (lf 162734700544036) (lf 1008913531397734458) (lf 882786896999645204) (lf 162734700544036)) (node (lf 61028197556295) (lf 927827290380304412) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 122605479125012) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 3539313) (lf 765693309640589332) (lf 1140973575)) (node (lf 64324987412517) (lf 1080981571400237142) (lf 6789167522324991524902) (lf 64324987412517)) (node (lf 2040033) (lf 9150593962542034059310) (lf 2040033) (lf 2040033)) (node (lf 16712130745) (lf 882782499154460684) (lf 16712130745) (lf 16712130745))) (node (node (lf 810733704834072708) (lf 1080953530431176720) (lf 114361558433848) (lf 810733704834072708)) (node (lf 136351858475188) (lf 981863889644290064) (lf 936859785516105784) (lf 136351858475188)) (node (lf 1990885) (lf 8855355989767643299894) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 122607894986788) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 107214061174830) (lf 936849886958518284) (lf 221207)) (node (lf 1630279) (lf 102258876825624) (lf 115462680313938) (lf 1630279)) (node (lf 136355549880550) (lf 981896874993221704) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391773) (lf 105015306321970) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 1099000918181838922) (lf 13355901063)) (node (lf 1400973) (lf 119852807749667) (lf 1098959680724369428) (lf 1400973)) (node (lf 123709085573265) (lf 8043699236229295472668) (lf 123709085573265) (lf 123709085573265)) (node (lf 13724936103172250566708) (lf 122606687682598) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 13892968591) (lf 3391869) (lf 101164197019684) (lf 13892968591)) (node (lf 101167217918100) (lf 1117024662070427760) (lf 828753597075750950) (lf 101167217918100)) (node (lf 1126021967331803290) (lf 927840484519837748) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8255332443) (lf 1098983321835044876) (lf 8255332443) (lf 8255332443))) (node (node (lf 10330428900450345598996) (lf 112161125400600) (lf 909834885995774020) (lf 10330428900450345598996)) (node (lf 1126004372998078634) (lf 8855355968876922372112) (lf 107759387836476) (lf 1126004372998078634)) (node (lf 7047258181) (lf 1116994970222919738) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 115455096930340) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826967) (lf 1135014320159031342) (lf 936859782563315724) (lf 1826967)) (node (lf 1035941177349128326) (lf 123151745351704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930661) (lf 1135026961187029064) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211559) (lf 114362028589112) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3522871) (lf 127556167467068) (lf 286739)) (node (lf 319523) (lf 1135006070465912884) (lf 909808493555646484) (lf 319523)) (node (lf 129207314800843) (lf 1117024657037197336) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 9150593979034708475980) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 3293533) (lf 1098993770618060882) (lf 11476787339)) (node (lf 16107552912) (lf 117660831105096) (lf 127550328635428) (lf 16107552912)) (node (lf 14698602707) (lf 9298239962830412316700) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 122609640472658) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 113262784528419) (lf 1044926382142717990) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 6641530507245635469328) (lf 1098971775351881770) (lf 9076653869361651925142)) (node (lf 778331) (lf 8265069185507607035956) (lf 778331) (lf 778331)) (node (lf 68727329366109) (lf 891794096455729172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 837759151358033948) (lf 13959757916) (lf 8043618171440365453450)) (node (lf 1564859) (lf 981870486713761816) (lf 9002920942854914785348) (lf 1564859)) (node (lf 16577798375) (lf 138546787188800) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 1004410480183771174) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 122608700588100) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 1116999922186387510) (lf 936849887495389204) (lf 127005338427527)) (node (lf 59929625468941) (lf 9297969746852769595420) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175145169) (lf 8855446079352376918102) (lf 16175145169) (lf 16175145169))) (node (node (lf 13758472331) (lf 3178861) (lf 76974941241356) (lf 13758472331)) (node (lf 8929043885775664726162) (lf 963883583041880142) (lf 13959397412) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 1080959575597252654) (lf 47834326425623) (lf 47834326425623)) (node (lf 70926621122665) (lf 1004384090159480844) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 29139004497941) (lf 107212047908880) (lf 97865662169138) (lf 29139004497941)) (node (lf 66524816023605) (lf 8855247882485865283600) (lf 1098992670234017842) (lf 66524816023605)) (node (lf 1153045214564843680) (lf 918834384642506806) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1056879) (lf 81371108990996) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 1080953531236483100) (lf 882782497342259212) (lf 86322065875085)) (node (lf 1728707) (lf 1008905279020367896) (lf 108858899660870) (lf 1728707)) (node (lf 7047258185) (lf 1008926169741606976) (lf 7047258185) (lf 7047258185)) (node (lf 3178773) (lf 1099000915765919782) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3539273) (lf 108858899685446) (lf 2617368583)) (node (lf 32438747488267) (lf 1116999922454822970) (lf 909808494763917332) (lf 32438747488267)) (node (lf 114912858300615) (lf 1116978477548437532) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 105012756807692) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 3309941) (lf 882786899952435220) (lf 5301723147)) (node (lf 64325524332597) (lf 1008926174237950042) (lf 936842192121839654) (lf 64325524332597)) (node (lf 67626206978123) (lf 7527091336166825705524) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712114409) (lf 1004413776973873164) (lf 16712114409) (lf 16712114409))) (node (node (lf 3691192343) (lf 1135014318145765392) (lf 101164197445688) (lf 3691192343)) (node (lf 33539064487979) (lf 1134986279256588304) (lf 1044949475108126776) (lf 33539064487979)) (node (lf 1990887) (lf 8855446061760190873654) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 107758515421220) (lf 2056415) (lf 2056415))) (node (node (lf 778255) (lf 927837191689322542) (lf 909804095509331980) (lf 778255)) (node (lf 47833655336967) (lf 4832362520) (lf 13959528540) (lf 47833655336967)) (node (lf 7315742795) (lf 1135019264605519944) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 1004411580500721714) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79174032212100) (lf 3293523) (lf 13959422044) (lf 79174032212100)) (node (lf 61026049810447) (lf 123151745286179) (lf 93462515236900) (lf 61026049810447)) (node (lf 132505178579089) (lf 9298077833243826683932) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980549875) (lf 105015709597752) (lf 16980549875) (lf 16980549875))) (node (node (lf 149534722342924) (lf 3506557) (lf 111059801817124) (lf 149534722342924)) (node (lf 134152566751380) (lf 1135043458626453624) (lf 114360349851686) (lf 134152566751380)) (node (lf 53332555816989) (lf 1080962874132135988) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 122605478903828) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261038684137005078) (lf 117660831105048) (lf 107761267212356) (lf 1261038684137005078)) (node (lf 35738222026805) (lf 8855401004873196158992) (lf 1044946171204288572) (lf 35738222026805)) (node (lf 7315693605) (lf 9150503897146556252218) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 14966030372) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830105) (lf 98966985769012) (lf 9002920912068589207564) (lf 2214830105)) (node (lf 180324806475844) (lf 927853678659469336) (lf 180324806475844) (lf 180324806475844)) (node (lf 13429734148749317144652) (lf 1117024657037197384) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3244331) (lf 105015709237304) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 134155384815676) (lf 1204357)) (node (lf 1400995) (lf 107214598045750) (lf 81371108507668) (lf 1400995)) (node (lf 8634058123378647646346) (lf 783712101364776988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856946281) (lf 8043744299713359953998) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1155085) (lf 3408225) (lf 7248535644) (lf 1155085)) (node (lf 63225878454323) (lf 131954482479176) (lf 107758314094628) (lf 63225878454323)) (node (lf 1728709) (lf 810743594733699118) (lf 1728709) (lf 1728709)) (node (lf 7986667575) (lf 14966390876) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 79169333690384) (lf 828755799051796522) (lf 10134659219)) (node (lf 35737953558581) (lf 7526974222785304559632) (lf 1044949474168602666) (lf 35737953558581)) (node (lf 1827035) (lf 9150566944242804670516) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 1004413777510744084) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 18143888187405) (lf 89620667236380) (lf 115457848475730) (lf 18143888187405)) (node (lf 11806492703664705601592) (lf 1134992876326060056) (lf 1098992671441977412) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 1008918473160097856) (lf 16040911015) (lf 16040911015)) (node (lf 3457287) (lf 945860936248999974) (lf 3457287) (lf 3457287)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 107764958199876) (lf 4630618117)) (node (lf 1035923583015338118) (lf 107214866481210) (lf 909808493555843092) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 837755297430192156) (lf 114912724033677) (lf 114912724033677)) (node (lf 8255348851) (lf 9150593986731289870426) (lf 8255348851) (lf 8255348851))) (node (node (lf 13758505101) (lf 3342701) (lf 114358605643788) (lf 13758505101)) (node (lf 33538930286643) (lf 1080977171206242382) (lf 115454895603748) (lf 33538930286643)) (node (lf 12618104422856248573974) (lf 1008901980485648430) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872496543863466164280) (lf 1004393985764278284) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182836931262867980292) (lf 918841536031588368) (lf 97865662431282) (lf 10182836931262867980292)) (node (lf 4362543129) (lf 9150404794865009737744) (lf 1044936275599523896) (lf 4362543129)) (node (lf 876647) (lf 1080963973643763766) (lf 876647) (lf 876647)) (node (lf 1007711) (lf 105014500835364) (lf 1007711) (lf 1007711))) (node (node (lf 87971467575444) (lf 1134996726765027356) (lf 76973061996556) (lf 87971467575444)) (node (lf 11953832472922519257092) (lf 100059853537304) (lf 945866978596896842) (lf 11953832472922519257092)) (node (lf 8121032777) (lf 1080987063388209216) (lf 8121032777) (lf 8121032777)) (node (lf 3326229) (lf 1004411579963850794) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9666409167489918418951) (lf 3293515) (lf 945866978798223434) (lf 9666409167489918418951)) (node (lf 10994736874783047434250) (lf 4832387136) (lf 945870280889876500) (lf 10994736874783047434250)) (node (lf 8191291231262545068174) (lf 963856087936204828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007157) (lf 105013293678612) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 3424633) (lf 945837294735736852) (lf 9731956875)) (node (lf 33538661720085) (lf 1135026963804553306) (lf 801731997163995174) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 837768491032854580) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 1004418175020449804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838921751) (lf 107214463729688) (lf 111059801817148) (lf 5838921751)) (node (lf 67623924949035) (lf 981863889644355600) (lf 1098979471933538360) (lf 67623924949035)) (node (lf 1925315) (lf 918836583665762362) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 122608834625572) (lf 2023615) (lf 2023615))) (node (node (lf 1319055) (lf 981880387217866798) (lf 7453367388276404027404) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 119852807749656) (lf 134154378182764) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 1080977167783411784) (lf 7181262891) (lf 7181262891)) (node (lf 3522847) (lf 1044957721042681906) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9664798852) (lf 3473751) (lf 127558315802728) (lf 9664798852)) (node (lf 11142328850567594819598) (lf 131948912050211) (lf 97860561813540) (lf 11142328850567594819598)) (node (lf 1080978823360118928) (lf 9298086840443081441308) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 139104933028021) (lf 14966390844) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956873) (lf 3408255) (lf 127552476479524) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 819734300642705424) (lf 1098969576328626214) (lf 93694038668630720082395158)) (node (lf 68725987057741) (lf 1008905279020531764) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315707) (lf 860280997248581652) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 131952334995480) (lf 945864782526431302) (lf 3959660571)) (node (lf 68723570860085) (lf 9298140877041540218896) (lf 127557308317756) (lf 68723570860085)) (node (lf 16443580645) (lf 9150593969139103825978) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 7248535588) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214797329) (lf 918841538447507508) (lf 1098992667683880972) (lf 2214797329)) (node (lf 1663051) (lf 1080976068271767576) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8043708269816829296716) (lf 1957999) (lf 1957999)) (node (lf 3359023) (lf 1098983324787834936) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 909834883244310596) (lf 1204359)) (node (lf 3691372583) (lf 927848737836482614) (lf 6789203541226405904404) (lf 3691372583)) (node (lf 59928551710789) (lf 810733699129049116) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657395039200723052) (lf 8265123242996786741326) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887580933094851559428) (lf 3514795) (lf 127558314983528) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 963882483530252364) (lf 114362497417252) (lf 92487031301390908245950482)) (node (lf 14161584277) (lf 9297969756748374245422) (lf 14161584277) (lf 14161584277)) (node (lf 16712130743) (lf 12818907244) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 783715955024183312) (lf 909820592344612906) (lf 12013723795)) (node (lf 4362543159) (lf 783705504295010320) (lf 9002839868166017318962) (lf 4362543159)) (node (lf 70925010313249) (lf 9298167918430513791028) (lf 70925010313249) (lf 70925010313249)) (node (lf 140754468946164) (lf 1004418175557320724) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 33537050976269) (lf 927831143905607708) (lf 127552476479580) (lf 33537050976269)) (node (lf 1597507) (lf 1135002771930857496) (lf 107759388033092) (lf 1597507)) (node (lf 9076870068535266164902) (lf 1008919572671742016) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 91265841201190) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 1099000917779185732) (lf 9463472261)) (node (lf 7046750245) (lf 963872585778118714) (lf 1044916484390223892) (lf 7046750245)) (node (lf 114362968260748) (lf 9150422815860589019164) (lf 114362968260748) (lf 114362968260748)) (node (lf 7986896947) (lf 9150666047623862812768) (lf 7986896947) (lf 7986896947))) (node (node (lf 13758603405) (lf 3441009) (lf 76974941634572) (lf 13758603405)) (node (lf 33538661834789) (lf 1135020368882270286) (lf 7248511012) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 8855355985369596788782) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130805) (lf 1004403881369075724) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147925139) (lf 981874338628845584) (lf 101164197052472) (lf 12147925139)) (node (lf 136901614297269) (lf 79169669562384) (lf 936856486981173304) (lf 136901614297269)) (node (lf 942115) (lf 1008906378532159542) (lf 942115) (lf 942115)) (node (lf 115457138689183988937637950) (lf 122606955348004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 819750800632234030) (lf 801717703512834060) (lf 270363)) (node (lf 15369609413) (lf 1008906378532012056) (lf 111057922916426) (lf 15369609413)) (node (lf 1117024664621465828) (lf 1135039055815114816) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473689) (lf 1098983323848310826) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 1044946177043005514) (lf 13355786375)) (node (lf 15772016811) (lf 113260637044800) (lf 945837291782946836) (lf 15772016811)) (node (lf 123709085573325) (lf 1116978477548503068) (lf 123709085573325) (lf 123709085573325)) (node (lf 112434676557187077582389300) (lf 12818907172) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222795) (lf 3539321) (lf 1098959682066612244) (lf 11745222795)) (node (lf 101716973740181) (lf 1117015865977405536) (lf 801731999311478822) (lf 101716973740181)) (node (lf 138003407790235) (lf 9150422829054728552500) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 1044957718492545036) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 107214866432024) (lf 127552476479548) (lf 14429642887)) (node (lf 138001260109995) (lf 1134986279256653840) (lf 909834881834975292) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 1080966172667019322) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445859000902036996286) (lf 13960208420) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 1080971124630487086) (lf 882782500026875916) (lf 1269903)) (node (lf 127007486173319) (lf 138546787123224) (lf 9003056058540317540434) (lf 127007486173319)) (node (lf 16846250155) (lf 1080981565829988424) (lf 16846250155) (lf 16846250155)) (node (lf 3260709) (lf 122607895019576) (lf 3260709) (lf 3260709)))) (node (node (node (lf 5033271307) (lf 3391835) (lf 115461539463250) (lf 5033271307)) (node (lf 11745419407) (lf 136350381572160) (lf 1098976173398310948) (lf 11745419407)) (node (lf 1728595) (lf 8265123215508996046876) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 108864470057030) (lf 16980549861) (lf 16980549861))) (node (node (lf 14026940557) (lf 3539327) (lf 828753600028540966) (lf 14026940557)) (node (lf 101717107957911) (lf 918813493921251344) (lf 114360350244902) (lf 101717107957911)) (node (lf 12839492374438441861196) (lf 7600977391653600460852) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9298289549712696230074) (lf 860288693830090772) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 138549404860440) (lf 1098987169857306694) (lf 10537361547)) (node (lf 68723839311901) (lf 9298275985030361579536) (lf 127550328897596) (lf 68723839311901)) (node (lf 1892455) (lf 9298276008120105762874) (lf 1892455) (lf 1892455)) (node (lf 17248952545) (lf 1004396186532397094) (lf 17248952545) (lf 17248952545))) (node (node (lf 6509830161) (lf 981891933230809140) (lf 76973062455308) (lf 6509830161)) (node (lf 58829979639883) (lf 981897974504865816) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 8043744298613848326220) (lf 7584210991) (lf 7584210991)) (node (lf 3162419) (lf 122608700391484) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 122609640030268) (lf 548869)) (node (lf 123156108116112) (lf 1116991671687995444) (lf 828743699055018004) (lf 123156108116112)) (node (lf 99740291233317385788735498) (lf 1080987063388209176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 8265123241897275113548) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3178845) (lf 1044957723190165586) (lf 10403029131)) (node (lf 1974447) (lf 112163272884296) (lf 111055640952868) (lf 1974447)) (node (lf 12470404365078690807826) (lf 9150593952646429409308) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2023543) (lf 14966980744) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 10939293760) (lf 114360350474278) (lf 1204243)) (node (lf 135801968418983) (lf 1080943082922508304) (lf 828755793951522858) (lf 135801968418983)) (node (lf 12839492374438441746460) (lf 9150503893848021368884) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 70926889558109) (lf 882810540257738772) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550627467) (lf 878300893853155356) (lf 111059802095690) (lf 12550627467)) (node (lf 516155) (lf 85766202163224) (lf 909834883042984004) (lf 516155)) (node (lf 7449927719) (lf 123151745351744) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 105014501015590) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3506497) (lf 1004418178778546244) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1080963977066709046) (lf 801722104780570644) (lf 88859811120685952352403462)) (node (lf 59929625468997) (lf 8264952078723155656732) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194321) (lf 8265123247394833252438) (lf 16175194321) (lf 16175194321))) (node (node (lf 9887797112474236461060) (lf 3309923) (lf 76974941044748) (lf 9887797112474236461060)) (node (lf 102816619585683) (lf 1117004870861127756) (lf 111057922768932) (lf 102816619585683)) (node (lf 134154513055892) (lf 918829986595995694) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577650871) (lf 134155384979572) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 79169132453904) (lf 93467616051242) (lf 1220629)) (node (lf 66524279136281) (lf 7527082309176361648144) (lf 882803390747803698) (lf 66524279136281)) (node (lf 1585337444088922144) (lf 7527109351664846848054) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17181942004) (lf 1044916484390510612) (lf 17181942004) (lf 17181942004))) (node (node (lf 85837127537679366701088780) (lf 981891931620196380) (lf 134149546344556) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 918833285130780696) (lf 909835983628353606) (lf 1614019)) (node (lf 7047274569) (lf 1080981565829988416) (lf 7047274569) (lf 7047274569)) (node (lf 3457297) (lf 91266713640998) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 108858027245638) (lf 13221666949)) (node (lf 162734700691494) (lf 1080966176089964602) (lf 8560172037099036901396) (lf 162734700691494)) (node (lf 43435743043599) (lf 981870486714056732) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 122606687084582) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 3178869) (lf 801722106659618836) (lf 3154255887)) (node (lf 64324987412501) (lf 1117010368419266646) (lf 765703200144965670) (lf 64324987412501)) (node (lf 16644833494) (lf 9298167915131978907694) (lf 16644833494) (lf 16644833494)) (node (lf 141303956283625) (lf 1004410478438940684) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1237015) (lf 1080971122617221136) (lf 945857085945036856) (lf 1237015)) (node (lf 16644513974) (lf 1008885487811166224) (lf 909828285973217336) (lf 16644513974)) (node (lf 1876163) (lf 9150503894947532996662) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 12818284580) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 107214061240366) (lf 828739303424589836) (lf 221199)) (node (lf 47834058006599) (lf 918836583665713176) (lf 115462680445010) (lf 47834058006599)) (node (lf 136355549880548) (lf 1008918473160097864) (lf 136355549880548) (lf 136355549880548)) (node (lf 3440925) (lf 122607492366386) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3195219) (lf 115462681124946) (lf 13356032135)) (node (lf 1392780) (lf 119857706909760) (lf 91263491948580) (lf 1392780)) (node (lf 132505178595473) (lf 8265060165114212745244) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104933028083) (lf 122606956118058) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 9127297060) (lf 7600842263877932630150)) (node (lf 134152768102578) (lf 1135039058432458864) (lf 9002839861568947552294) (lf 134152768102578)) (node (lf 9224371956382669815962) (lf 963869282075672628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266907) (lf 1099000914021089292) (lf 8255266907) (lf 8255266907))) (node (node (lf 1261025489527685140) (lf 112163272884248) (lf 114362363740228) (lf 1261025489527685140)) (node (lf 1126004372998078618) (lf 9150503874056812068880) (lf 1098986069003108412) (lf 1126004372998078618)) (node (lf 7047258149) (lf 1135009369000837178) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 122609640030244) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 819754099167117364) (lf 909804096717406220) (lf 1564815)) (node (lf 1035945575395639430) (lf 131948912115736) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 1080987063388209224) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424553) (lf 945860937456959544) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 127558314950716) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1135014320561684532) (lf 114359141695508) (lf 352291)) (node (lf 8634058124478226456770) (lf 1135039055815114776) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040714415) (lf 9298167931624653324364) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3342685) (lf 1099000918718709842) (lf 11476885643)) (node (lf 1466419) (lf 119859854393416) (lf 134148203708452) (lf 1466419)) (node (lf 16309248211) (lf 9298275991627431346204) (lf 16309248211) (lf 16309248211)) (node (lf 7986896983) (lf 9127559231) (lf 7986896983) (lf 7986896983))) (node (node (lf 3422773267) (lf 123158389325859) (lf 91268592795686) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 6862891436130552741904) (lf 8560172049193664806954) (lf 9076653869361651826838)) (node (lf 778327) (lf 9150512901047276126260) (lf 778327) (lf 778327)) (node (lf 68727329366077) (lf 1004411578487455764) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1286173) (lf 878304192388087836) (lf 127557308579944) (lf 1286173)) (node (lf 1564855) (lf 1008892084880637976) (lf 114362363379780) (lf 1564855)) (node (lf 15638257863) (lf 927853678659469376) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 1004411579695415334) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3195205) (lf 1044942878508122180) (lf 1089541)) (node (lf 127005875298439) (lf 1135007172595253302) (lf 8560117993903508357140) (lf 127005875298439)) (node (lf 114912724082885) (lf 6863008536317934354460) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248952529) (lf 9150666042126304673878) (lf 17248952529) (lf 17248952529))) (node (node (lf 86321394720901) (lf 3244397) (lf 882782501905924108) (lf 86321394720901)) (node (lf 8929061900174174208146) (lf 981897981551394894) (lf 127557308317732) (lf 8929061900174174208146)) (node (lf 12618104422856248672326) (lf 1116988373153087534) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306077753) (lf 105012755988492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182728842672787832836) (lf 89619861930000) (lf 882803392626851890) (lf 10182728842672787832836)) (node (lf 3825639449) (lf 9150395787665754980368) (lf 1098976173398786098) (lf 3825639449)) (node (lf 843877) (lf 927841584031465526) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 122605479493652) (lf 1056863) (lf 1056863))) (node (node (lf 88521223348365) (lf 1080971123422527516) (lf 909804095509135372) (lf 88521223348365)) (node (lf 1613893) (lf 1080962874132037656) (lf 114362766032970) (lf 1613893)) (node (lf 66528037642313) (lf 1080983764853276736) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227925) (lf 882810541734133802) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 122608834936902) (lf 4764852231)) (node (lf 58827831894059) (lf 1135009371618508858) (lf 8560199058696801173524) (lf 58827831894059)) (node (lf 131405666967755) (lf 1134992876326354972) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 76974941528076) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239495) (lf 3342709) (lf 891794099207192596) (lf 3154239495)) (node (lf 31339638464533) (lf 1008926176385433690) (lf 765703202292449318) (lf 31339638464533)) (node (lf 67626072694859) (lf 8855256909476329340980) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238713) (lf 114358605307916) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838675991) (lf 107212852920344) (lf 1098979473275912248) (lf 5838675991)) (node (lf 33539064487963) (lf 918813493921644560) (lf 114361558204472) (lf 33539064487963)) (node (lf 1892547) (lf 9150593966940080570422) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 122608700391460) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 927848737299611694) (lf 114358605021196) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 112155286831128) (lf 134154378182748) (lf 47834057990151)) (node (lf 7315742763) (lf 963883575726948424) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 945860937054306354) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79174032212100) (lf 3342675) (lf 14966980700) (lf 79174032212100)) (node (lf 11142112669538808283150) (lf 123156241842240) (lf 114360618139684) (lf 11142112669538808283150)) (node (lf 132506252353681) (lf 7896134290838605381660) (lf 132506252353681) (lf 132506252353681)) (node (lf 16443662517) (lf 122607895642168) (lf 16443662517) (lf 16443662517))) (node (node (lf 1224996691971784716) (lf 3539325) (lf 13959757860) (lf 1224996691971784716)) (node (lf 134152768102548) (lf 702640708586242064) (lf 91265639612454) (lf 134152768102548)) (node (lf 68725718605901) (lf 1116991671687970868) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599003) (lf 860278798225293332) (lf 16980599003) (lf 16980599003))) (node (node (lf 1261038684137005076) (lf 119859854393368) (lf 1098986070345678916) (lf 1261038684137005076)) (node (lf 35738222026781) (lf 9150548910053085855760) (lf 111057922768956) (lf 35738222026781)) (node (lf 7852564549) (lf 9298077849736501100602) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 127556167467044) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 98960543318068) (lf 114358605283340) (lf 2214830097)) (node (lf 1477237857281687620) (lf 963882476215304216) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 13429788193594314408012) (lf 1135039055815114824) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3260715) (lf 1044940129259290680) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 891820484734795844) (lf 1335429)) (node (lf 1466531) (lf 107214598111286) (lf 1098959680723779604) (lf 1466531)) (node (lf 8634058124478159274122) (lf 7600842270470639566876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 8265105228598277226574) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 15944059559947) (lf 3440993) (lf 134155384815708) (lf 15944059559947)) (node (lf 63225878470707) (lf 136352529055816) (lf 1044942872669356068) (lf 63225878470707)) (node (lf 2007251) (lf 7527082325669036064814) (lf 2007251) (lf 2007251)) (node (lf 16712130803) (lf 127556167729256) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 107212047581200) (lf 93467615658026) (lf 10403094675)) (node (lf 3825655861) (lf 8043483056850111528976) (lf 828760191998033970) (lf 3825655861)) (node (lf 1827031) (lf 9298140896832749518900) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419772) (lf 114359142178836) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129505521685) (lf 107212853280796) (lf 1044950571398529106) (lf 51129505521685)) (node (lf 96718788228421268288241696) (lf 95661806960664) (lf 8560235113882099269700) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 1080976068271767616) (lf 16577781959) (lf 16577781959)) (node (lf 3178765) (lf 945847187588923430) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 107759388057668) (lf 2483200005)) (node (lf 1035927981061849222) (lf 107214866546746) (lf 114359141892116) (lf 1035927981061849222)) (node (lf 114362968260804) (lf 7527109337371195686940) (lf 114362968260804) (lf 114362968260804)) (node (lf 7852679251) (lf 9298167939321234718810) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246853) (lf 3285391) (lf 945832896689225740) (lf 10537246853)) (node (lf 31339638579237) (lf 1080977173353726030) (lf 1044950569250865188) (lf 31339638579237)) (node (lf 14430134471) (lf 1080959575597318190) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259417144) (lf 860280996711710732) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182836931263069331460) (lf 927831143100301328) (lf 1044932979212484658) (lf 10182836931263069331460)) (node (lf 8120705081) (lf 837748699823554576) (lf 101162318004280) (lf 8120705081)) (node (lf 942183) (lf 1116992771199598646) (lf 942183) (lf 942183)) (node (lf 974959) (lf 91265840758820) (lf 974959) (lf 974959))) (node (node (lf 87971467575436) (lf 1135014318951071772) (lf 747674507984289804) (lf 87971467575436)) (node (lf 97926681079912863791333380) (lf 100060390408216) (lf 8560235117180634153034) (lf 97926681079912863791333380)) (node (lf 108807751488355205487820872) (lf 1117015860944044096) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375385) (lf 105014769713194) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 1004418179181199434) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 13086818368) (lf 114359142154260) (lf 10994736881380117200906)) (node (lf 8781650092566125297806) (lf 981870486714122268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727597867123) (lf 81372988039188) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 3449251) (lf 81372988014612) (lf 9731956871)) (node (lf 64325524299813) (lf 1135026965952036954) (lf 7231925408891845099558) (lf 64325524299813)) (node (lf 104576584825608357357895706) (lf 837768491569725492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018041) (lf 76972190040076) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159251) (lf 100066497314840) (lf 13959757884) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 1008885487811231760) (lf 1044936275868319800) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 927843783054721082) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 111063492804644) (lf 1958111) (lf 1958111))) (node (node (lf 1564833) (lf 1008901984982138926) (lf 936856484028383244) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 123151745286168) (lf 1044950569250947154) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 1117005965339246664) (lf 16040943819) (lf 16040943819)) (node (lf 3178789) (lf 1098983324385181746) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1138699) (lf 3490135) (lf 13959528543) (lf 1138699)) (node (lf 11745452199) (lf 131952334995520) (lf 909824986230177828) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 8043744272225569259548) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712114405) (lf 107764958429252) (lf 16712114405) (lf 16712114405))) (node (node (lf 14026940559) (lf 3441023) (lf 9127690276) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 837748699420622864) (lf 909818390368567334) (lf 93696104730989123407855638)) (node (lf 53332555702301) (lf 1080962874132201524) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846250203) (lf 1004396185324437524) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 131954482479128) (lf 108860778709062) (lf 6107144219)) (node (lf 68723570860061) (lf 9150593946049359642640) (lf 13959528508) (lf 68723570860061)) (node (lf 15638241477) (lf 9298167921729048674362) (lf 15638241477) (lf 15638241477)) (node (lf 17249050849) (lf 14966161444) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346521) (lf 927848737702264884) (lf 945832893736435724) (lf 4362346521)) (node (lf 50033081294923) (lf 1117004865827602456) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211051) (lf 8265069198701746569292) (lf 7584211051) (lf 7584211051)) (node (lf 3440943) (lf 1099000916973879352) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 1004413780731969604) (lf 1335431)) (node (lf 6912663591) (lf 981884785264377910) (lf 801722101559345172) (lf 6912663591)) (node (lf 42336231399437) (lf 810733699665920028) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723048) (lf 9298140911126400680014) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 1099005865245966440) (lf 81000833945388945089052676)) (node (lf 92487031319405306755432466) (lf 981896882039767116) (lf 114362765885476) (lf 92487031319405306755432466)) (node (lf 2007237) (lf 819750793988456494) (lf 2007237) (lf 2007237)) (node (lf 16577880279) (lf 9127690335) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013756563) (lf 878297594512916496) (lf 114360618909738) (lf 12013756563)) (node (lf 35737953558553) (lf 783705504831881232) (lf 114361155158066) (lf 35737953558553)) (node (lf 1585337444088922204) (lf 9150666023434607001652) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 140754468946164) (lf 105013293318164) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 51129237020685) (lf 927848736091652124) (lf 9127690332) (lf 51129237020685)) (node (lf 565315) (lf 819754091852234776) (lf 1044942872938086468) (lf 565315)) (node (lf 1908841) (lf 1080977167783411776) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 122606687322150) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 1004413780866187334) (lf 10000343173)) (node (lf 7046897703) (lf 981886984287633466) (lf 1098959680723976212) (lf 7046897703)) (node (lf 112713499443340) (lf 9297996768450533867548) (lf 112713499443340) (lf 112713499443340)) (node (lf 8255332435) (lf 9298240000213807661152) (lf 8255332435) (lf 8255332435))) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 1098955284020101132) (lf 7526974222789667537028)) (node (lf 33538661834773) (lf 981902377450422358) (lf 134148203970596) (lf 33538661834773)) (node (lf 1843415) (lf 9150503890549486485550) (lf 1843415) (lf 1843415)) (node (lf 136905775554745) (lf 105012756185100) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516339626117) (lf 981891930814890000) (lf 882806691161735224) (lf 99516339626117)) (node (lf 12416630964) (lf 918813493921579024) (lf 882806688208945208) (lf 12416630964)) (node (lf 106994141370981130044981282) (lf 1080963973643829302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 105015306240036) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 878301994572759086) (lf 7231925394598193938444) (lf 270359)) (node (lf 13758931077) (lf 1080963973643681816) (lf 1044946171472969802) (lf 13758931077)) (node (lf 1117024664621465828) (lf 1135043453861691456) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490073) (lf 1099000916034355242) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 1044957722653294666) (lf 11208351879)) (node (lf 12550758539) (lf 113262784528448) (lf 8560235087493820203028) (lf 12550758539)) (node (lf 132505178595533) (lf 1134992876326420508) (lf 132505178595533) (lf 132505178595533)) (node (lf 13724936103172250681396) (lf 9127583780) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13892706443) (lf 3187075) (lf 91268592222244) (lf 13892706443)) (node (lf 134702591025331) (lf 1135030262339436640) (lf 801732000385220646) (lf 134702591025331)) (node (lf 1126021967331868874) (lf 9297996781644673400884) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8389615731) (lf 105012756578316) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429905047) (lf 10939269144) (lf 9127690300) (lf 14429905047)) (node (lf 138001260109979) (lf 7600977371862391160848) (lf 114362363183164) (lf 138001260109979)) (node (lf 1876069) (lf 1116994970222854202) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 13959421988) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564827) (lf 1116988376039227438) (lf 9002893890470824935436) (lf 1564827)) (node (lf 127008023044231) (lf 112155286896664) (lf 127550597431388) (lf 127008023044231)) (node (lf 15772246187) (lf 1135024762163740744) (lf 15772246187) (lf 15772246187)) (node (lf 3309861) (lf 882810542673657912) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2885804043) (lf 3440987) (lf 115455097012306) (lf 2885804043)) (node (lf 16040452263) (lf 136352529055808) (lf 101159096746020) (lf 16040452263)) (node (lf 63228026216531) (lf 8855419025868775440412) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104664461493) (lf 122608835166278) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805715081) (lf 89619861889040) (lf 91268592402470) (lf 10805715081)) (node (lf 135802102669491) (lf 927820693310210064) (lf 945847188461338662) (lf 135802102669491)) (node (lf 12839366271999406604316) (lf 7896125296833490157620) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2072701) (lf 1004403881905946644) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 138551552344088) (lf 114362766393418) (lf 12550643867)) (node (lf 68723570810909) (lf 783712100156669976) (lf 7248511036) (lf 68723570810909)) (node (lf 7449944167) (lf 112155286896704) (lf 7449944167) (lf 7449944167)) (node (lf 1157563659344281824) (lf 860285396503117862) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 6510092321) (lf 1008913530995081268) (lf 1044912086612508684) (lf 6510092321)) (node (lf 99740291233317385855918146) (lf 1008919572671741976) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449927727) (lf 8265105227498765598796) (lf 7449927727) (lf 7449927727)) (node (lf 3227955) (lf 13960208444) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p36780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c82695cbcd064634aaa87c1f106de54360ba81a88f9720ac3e5550b83fe53c2a84c6f106c9149e2858526aa0f16442e155058c0a180c2ae5503912e235646b88d4aa030cec1928337176953fe19d833712c153ee05881b8a14b53eca7f81a103464292a7fd0d7033a42e2a7ec5910b7d53ee86590ad033e456aa7cc05b29ef00fc03551ed883a10ac8f64d378e821d2438e4bc19a6e2f02a77d4ef136553d60be80ab036153ce53f833512f553c628587710a4651fc1cc54ef94fe0dbc5264367871a0d9a3f9c81d0fe534de19a83231a6d2f065e0831d17b553b600c802100d553ae00e806aa9d3016c11b54e78b3216543ae429d84220a72a72c6f106cd35b66cc8c6b06de35b2a71c5cf041e516aa3ac77528e92ede5db831d1799538601f8070a9bf0c3c0ad8070a833084c2c882328feb50643fa54dd818e09d21b4c38d06d1536e1c686f106d147f60bf81b6a3d71d7c32c8718a3b3083c03d82569177347c68a88bb1a4547568ea91eb23b210748fe51eba3aa47ac20d91dca3d710848ea51e7882a105c2278440a3ab47ac8f3842723a90c6e18d94db29ba332c19c8cd0a9bb0c7c1938ceea9b70c6c5d88b9f06422e8aa6cc7610e3150461d185d528225342a6bc423083e4e72a6ac0350775534e1c686470c920d92a68c20f0106095a1ddc56b077520d64488834a99f042c01b82db286e50bc09947b391221ecaa66c33b0cc1532e1cf8429033e50f4a3794c9906e1ed640e87b4a98f152c2a686fca98b150c2a286fca3e7166c8f944578a26119406d8456a98717f41c580c704e522ee3b086e10bce13bc38d861d11ca239c45d54c18eca0e5aa5fc50b0eda1492393c0bd016202ac393805f005951762b4945ca97b15b42e7820f00f6515c12a94bba82e1f5aa5cd49b0ee61d7236ac3a90a32145c1f446c38d861b543ae54b7810609523fec8df0ff952d606d8104a5374a6c2b8856d27454a6e94c8569253552cea5993930ade4f52a59c5690ad64e52a58c12309250bde1c482f6a8f70e14a3d42358426019c13f8234a95f0bec8f954ad81161042a55c18102fa1042a54c3850eda51f4a4594a7903e529647987f4a947075c0f38104a9432254a4fc8e70f89527630f941910b1526e37686eb0ab952662eb8610a91f084c11a54018116104a8f9c213280147968f29393291e4e128f2d1e5083e10748f951e5a76610ac8f2517fa2ce464420e917ea92f15d436785bea92b071c07754938dde1c8aa48c17709ad523e212841d23ad52362fe861ea91717f410e8274a8371464072941aa913022c20a448f8de6123c2715487a2ce464421590b4a90b52149c9842923e55216213842d23ad520e8f793cd08564e3aa40c50b03fe51ec292947f904e226e44e889aa8fb0e2418e947b83fe0e6aa3cc6e902f20d5aa3bc38d0df251d6301875ca8e714541c686fb0eb951c602383c2837719cc39041b9837207440dd545b8a7e516c2f8546f858e042409a546d866a0c8c696546b905a0ee2a34c6f10eb9519e3ba871ca8cb22bc3ed546390e223cc3db54618e1a10b42f8545f8f0620b21d9c39f0765517638785f0a8b722b446f88a0a8b31c343315457841600cc10c54558b9a17b2a29c20b28a30b5c10c544f873e0eeaa26c5cf0bd9512e1db85f1289320c4457c8d1115d511e16b94458e1e198a3c5c78b1196198aa21c6a702be0c32a20c5b30bd9213e42788df105950fe0cf80a4a87b15bc01c83baa877194437d82aea873042c09a54378ae20b6c10c543583e6073c29187cd11e6224aa19c3a50c6e042c2455431826a50be3ee87b1916e1ec2363c84f11be1e5a35dc6bb0d8e1d72a16c045078550ae0cf842d014d50a60a7868b284f05b4a12c6b700eb1efc44e88da80e701d40088072a84716f4a0ec6c10da61d722f9c3ab283917be2f985310bdd508608a8144a83f173421085f0a83b177c0498412822f1be41b24115822e04540f4541b8c1e115a9f3c5190c1e116a393c1ad035e02ac0f4811527cd1c96392873f0e4d4f9e10980bf005a06b40d793e6a7eb085c17093f4a81f146422b4841912221023f5d40f0fd5506647988b89073237c42747838f0620e2a0bc8df0fd5504e2e79412800b001400085cf04a921ae3c5886a9157160c1ea47858f0a22aaa0ac577281920063c5880090771e1441d5413915a17c2a08c4030f1e1fc2a07c8df115923863b0861e8fcb23843f2540d874e10d41e148558c5a17023c7c78f10a91f8e46f87e28fff1ffc3f6c8d10fd9502e079940991321e9e46087a682b305640ae802ca80f056c0ab802ca80b1bbc0c084e2a807031c078540180ce08da9ffc51508be102422b53fd901e23cc4714399870a0e629fdc08d04f2098a18dd3fb27fa0ccc18d8bb4a7fb4fec69b831917b54fee196831506562f029fcd19122ce4fde213918ca7eb046432482aca7e7074c0ed81b6a7e305f40c08414a7df1d143a183a90756116a9f6c42b26b94fae0ea81dd036d4c7698e93ed27d54c6698c93ef056a0b2493c53efa63e0adc94453eda7da4a3c15b9320a63b4c7416682b5059249f29f6c2bb05a249d29f5d3eb263b4c7416082d724e54c7694282bd26394fae93f9317058a4ce29f4c32b065a25ea98cd31925020af499853e780c607a21dac39f07694f969f290c1006642929f2c031006e429a9f1c1ff072d) (ReplayFast.packedGroup 6 0x5676a9394650be1566e102846b0a5956661cc9597904e226c2935585ab0a1122acacd0f2b271024a0d559188d62cbcaaec1ef2ab9563e204862183161bec272461b8c421cb430d558d83e2562e3b78398aab31184aac8cf8ab131ea441355878ee20e62ac2c3f5087d560e0648448ab030324ab3d56701e155fe3d380f0aafb127c220557b8aea170aabcc8bf0c3d55de05a8440aaeb528429155738dde1392ab8c45d08d2343c68f80c92adf17ec1e3844aaadb20a446247b9a93e1ee2ab5c335072555a607995678f4e22642935565aaa2149aab1c7bf104d55861e383f0aabf086c188555d81e203cc064809b1a1e1174683555b88de119468f95599a1e555e2d995558bf6187aaa9c5232aa3226c461554f820201caaa6c28b050a347c64d954b8b665232aa4c2871935551e3008274aa8b1644a74554381e253cc30f55418dc21352a9fc41f252554f609a800b014954ee291871b2a73232c44a553791961c6aa3ec14f28f954d605981b2aa6720d43e755318fe61f42a97c1811a2954b63c98892aa57015c02c81e8aa3b1e343e7540ba81654a2a80c1cf114953fe077861d29e71eac46254df8c0e1162a6ec01b00d5535e3038630a9ab1b8446f54cf9a1e532e06480f0a9831d8c27c8522a96f053ca1a5491917e1872a42c815113d520e1258358a903048c32982aea8fb1eec0b654758e3215a438d472780861c9aa35c56f28d5479e1d591e6a86b142ca1a544b873e512aa37c38f29bd50ae018942aa8b315a4a2c54478ae2511aa30c56928c1514e1c29480a86f5214a415411871a54729f1c42529ad2f0621594d491fb1bb4a3a48fb8106504247cd4ff29e523de1c594dc91eb54045e048f3870a5302478c20b299d0eee1cf83ba91cf00e4a6548e58baa52da46fc50d292122ae1d088aa91af00dca1b48d18ae2514a460c77128f9227601c946e91231dcc0dd429984220a621cdc385073509ce1c5827284a7083c1294257841e095a12ac20f04a9101e1d18406910707eca0143d387420f4a17cc38905f1089e106822684eb0e2c13a426f871609ba201c3a308050bd61c482f484e30e2c1384251841e094210cc20b04310a7e108829e8537084414d482b870a4f8a1cbc385072d0e561c2839487270e141c943b7873e0eda244c3a509110f561d083d487af0e841eb4485874a1212243c3a5090d135e28684d68893144422444d38a1a134a3e2c82b0f8920a64158828902b20ac40a480d905620323e0c82b0f811eae41587aa839f22740e747c9913a1f22430c89d10c1207644e88828f5322743d447bf913a1efa007c81d001d206e40e881a8fc320743f0479f903a1e7a3c6c8910f192236448888c8f3b22443ce486d912221b23c8c8c10f2122fe46088be90bf230442f484b9182212a3fcc8c10ff11fa646087e890e7235c439484991ae2122465c8e711c921f6473887c9023239c40848a191e622823c9c8f30f2521ee479887a90e323cc438485991e62162407c8f3101d20164798804916f22dc465488b916e222a40cc8b710312226468888890a32344428479991a21e623e9c8df0fa51e0646f878090cb237c432473d91f21cf2454c8fd0e79229e47a873c914b23ec39e48a391ee1cf2450c8f10e7914fe452853e8fab228c29f47d3914214fa3e8c8a90a7d1f3e453853e839f1f4c0e747cd8fa2073a3e2c7d5039d1e563e781ce8f271f340e740558f2601523c8c79500a9003e3c8800e8f1b1e3400747898f12003a3c3c787001d1e063c0800e8a4b07cc2858525112a239c3e28175035223943718719112623cc40782c706ad5146105856928a10d5e1c3835686b30e1c1ac44d58a1a1352257c50f095d12ce28784b28963143c25844b58a1e12d2225c511089510061d18400880b0e8c20243ff87460ffa245c3a50915148e28585228a3f142c28f45218a161482695c1ff1a5554261c69508a9d3084ca7454e5871a5392a57c59b295d54a60fe94bea8f71dc4a3d54d18baa5342a55c3ab295552b61d594aca963194ca58548987565222a1ec39f2879549e2b69456a877085ca1d5479870e51e2a00c3ab280151c61d39470a85b0e9ca16448f8a2a123aa06c0452819045e1c6811685070e44141445b8a32116a1e1c3a70785137e28a84de882f0eac20b441187561042207c3ab081d115628c845488a7146422944598a321162185c38f06150c3e1c7830e86230e3c188436b871a0daa1b2c38d06c90d8e1c68362846f084c11b4233842608ca11cc21304714fee10a93fa8553085c15442ad842e0ab2249c3ad092508c6109823087cf0ea41f344bd8a2e12f2184c38f06110c361c7830c8563085c15842ab842e0aaa157c217055d098e10a826287cb0ea41f243e187520f821f1c3a907c5104e1d58412882b0eac20a53ff8c0e4ffa273c51509cd138e28a84e289c3145427044e58a2a13929f8c3ab27e114b6289852c81c30ea40705443871e510aa0ac045282954960b49523912e1eee46b87ba846b166c11a552180720ee2a64c13529920ee2a8fc54d0d091f9e46b87e690ef227443b480791ae201aa8ec25906c5546e0bf81b0aa3319841dc88351199545e3d988cc87d316642c886da81c3019c2cd83e881bb038406e802c87730e7c1dc55158a9e0084a474d2b8a161dc42914bb79a560cd45db5513866a0c745c155118dde)) (q (ReplayFast.packedGroup 6 0x1c94ae6836f19ba1bc4a6d950929a61c8c0ee8183055a1d0caad8282ab9b2cbc0f78cd12ba653c406484ed2b9a343ab2ec0c901dd596e3bb8722ac430fdc687557d99de5654691957d1a0e583c68d877718563344597809b239e0dbcb10560f965e30ac04d8cef03de1dc4b0984f72c1e347aabed5951a463344abe56598eea1c8ab2bc613051955f6abe8724aca333448e794f1033e1c9422084a5246d56566778b2f185607bcad988270f52594404a95951a3e0a1c4418c9aaca32cbc0f795b3104e1f243d4837d19a2344407794951936032427d84f31a1e341cae6d5931a295656597876506fa33448e7809b1a0e4dcc279819f1a2a48dcb1995cd2b9e5652b19d3730e1a11042529378ac2357ac1dc54ff8bf60324a7f55bf8bce5872a67c7772b613346668828b299d556e11482a70059533eb088d1f19de1dbc66894cf08ca343c2fd8cf9050a326c06985b32ab622f445c88c50fce52944148275073608ecadf561199de582e0fb8bb0ab8b13c4b08478984b2536a0a4c14b02920a744008788aa9b05d4ae254cf9a36582ca6747f58bfa522c3fa861ca99f533c6838d1f1a361db466896331856080407e952f0a46226445f954d19a1593e0bd817d005958ce3b68cd109ee148c44c88bf2a9b553467c552f89d254baa67cd1b299e582e0fc8bb0a99f533c68d55c586ee582aaacc14d02d9533e68f8cd10eda5594aac4cd1965e3344ae294cf08d2118c6838d0f01920a1c6778c9b11061e8442c9632ac8b06040db54cf965e5914a67564b8f562132a67cd1f299e1dbc67754cfa99e341c68f8cd12b8a080c597964b193633bcb2780c10192343c3078cf90b66594469187772caa025405580f329261c8c3d286ed109210541f883c508b559560dc965389461c92b28c5e70c36230c46287a9105203ccac580952a91593e6778b2f01e256f63d388252b7a0e6ab26c7a70f995806a7f80ef0bce1e84b008d2290b721f442d564b9a3e17f459780c72a8633e2a67cb2f299e59160fa8bb0a99f533c68f55438b66550aa67d5c508ba334405e96451a46533c6775645840602f40db817d03021ddc39287230dda105cb22564389ea13a4b088d22ab8b590c5978d1b03fa0a1c6778c9b0ee2031cae28d072c5e148cabf8898ab8b2cbcb218287193633bc68d81fd08be571468787a50f421e9c30087e7294a209447b947b047608fcadf564982f604ec0da56478a4e548c0b756458372129421f56439a36347c677876d165e07f4ade9641ab2e0e6ab1fc7410e921c8ab1ec5f12c771e7c45a5639ab7a514ab1bc7772c3d58d63b283712ba558ce10186012c56112468a83f50302138424c81b4ac631dbc2f386e306e25814277952eac5f13d42748d231a2a58b63ba94928d3f1a7c3ae562b87ee58a630084488c9b19343ae42738c0209cab13c78f0f9d589601a80a4ac47017403656198bba098aa67c76f19a2080c59794cf073255268fe837119b954de275952faa5e06da668cb2f1856334468396192a6e18bc2318d0f2a9207bc04d80c901de1e9c41287a110b2180422483f71a2a33bcad994931a4554deb0c8c2b19a2341ca9b84fb09e2348c68a955d8eee524aa9bd619165e30ac6688d07013654dc6918cef0eee07bcaae87a3293e586cb10ccdd2c3f1bc439155379a3e2cbc6158d0703de1d842f38cef06fa54dcad9561d818e17f4a7f561b82ea0dbc0d555b386fa56cab0ccb2f18563344683809b03de346c27b96131a3e33bc3b8960f8a462264143960eac2713dc04d81ef2815583e64d87a71a21576644b959190920fc2ab8c3772bb1344606380ee99a32cbc6158cd119f256443d088592ae23442668cc2b165e07bc68d96191a46334431795c52c261e9c44c852099a3346cb0c8d231412281468f876d19de0a34b07836f19ba0964a6d81db03ba062c0c181871a2a13b4a298313063a3344b0d802d04520c3c3a88282ac3702ec1335619ac2a33bab0bc7630a45500e44c87a7280558561be95c2ac2713b4b08c7230dde3452b07cb2f1a3e346c3b881ef2b2e562ab06c1752c171b8c1ac56098efa14b2b03c7652c0b0e6438d960391962082b00c85908920fd41fb8d152bff1bbcad755fd90962262afdc8a32bf321cc25a54cf904e1ea422e94ceabef559430e55f583fa57ce293952302d957c605c8141036557be3bb959aabdb1eec3d255eb8fc220daaf4d4a50f41579e37483f709ad57961cb95e3aac605b2af0d407061d577e069844aab8707c4ae155dd8df6139aaedc3c70d2a055425a55d98dc605d41c384f90ec607cc2858893112a203ca4f88cb06b20d5c0d481ab0e361c64a3a807b0b9e18e4084809b0bda22b4a0b87fd0fa6095414e86930bfe2282ac1c5fb2b05575e06395d2abab010c05f55d387325746ac480eeab9f17f4ae65537ab9a20843999536ab9b5634ab6861cab97179c3b084fb02ee1b841fb871b2b42135aae4c71b0f9623baae3c66d0e39571622f94ceab8713e4a7855c182f2135aadfc2492b7b0cd45d855bb80b6523aadcc40909c15256a4a81aaab6f1644a4755b5829e05b2ad9c7650731344625f8d10ab63080c29655af83021392ad6c5fb089156ae2cd83e6ab53077408255a7985633bcac68825117e33e42d9948d050a326aad2c17709e6568e37084d6ab43207447655958bf6565464d559f8ada) (q (ReplayFast.packedGroup 6 0x5b762b886392db71984b6cc8cf2daf1f8410c4f83871e0cfc7c156d387220404316828c9f075b4c7c1831d06462e8ab6ac747071e1d5419f86daad9f5b3c7bf838f056e0b147c196d11f555b4eb678f7f1e6a0af47c356d18da20d02b67c38d071e0aacb1886491dde3eac16d8f34ad9b0e3c1c896cb80b608c2b64c5fd0c39537e23394dead8f0dec47956c5870e1b8c45056c3ad8633841b88cd6ad870dd41bd8d52ad831dbcae9c1fb2ba55afe60f8cfb06ee335a326c6510c995af6371871aad7748b49a882db25015ae62bc942cad6f1df4102846f0a595ad634586b0ac53034cb1456b3816608040db56b1829e1da4b57c1f92d5b05a43dd88970a4d5aae0c586fb09c554e63b19538ad5356241cd56a782ea1b8c1ab56a58d4a0c42b51c4e907ee4ebab50c7712d395a7e0fe965cad3b07f4293569b8d2a055417c569989f206aab4bc14f0d1612caacac4fb2b295a5640888a6ad271f843e8559586ee5652b48d407005a0a8c1865685864e5a12b47c327029a1a3417c55558b625552b46c15f09795a2e2758b94ad1307e40b656878d161acab42c14d2cf14e1e8ea93e3270e10ac9de56838b660fc2b40c4f509ee13a4641567f808201c2b3ed67d09ea13e45c5567d97f213dc5ca567b828606c26a0c14d029e3502b3cc7692be707e4af9567789e61012b3ac1f706f61d941958396ace70e340bf81e8ace305fc1b440b981720efc2205639abe258e4016566f8c1e039422c560982aa5822b36c2b32c624c721acc3592cd72044410558783fe561aa72c17f29c9530627d85e70ec207cca6094912a7556fe0f78761013656fa2e2c5c50a82171aa4ac1ef0f521f24a4a5669a81203ba3c4c17f0f1153fe3b681fd29fd5936b2680eeaccf07f4ab356658a16053ca968526acc704b40f681a8acc307cca60565f8dc21c6ab28c74928760c3242fc85f1131591605e91fcac87086c1478310ac7305ec09d81b2ac6702f40d8562f82aa58bab18c119055154e629195390e3158be28783870d2a0a4417b880d1151589e24984a6aa771d8ca9d5621875a0eac270560f82fe06d2b05c1c901e1582634a82f6ac0300740a255a78812569aafcd57702d91ee63dc81a4ab9357e442e55c58f8a218aadec18503d1569e39f874309ca0774a07559582ea1b8cae481aaaaef1eec3ca549191321ccca48452589f21492aa4c44b0892160cb138404aa6f086c123552f8f3e20daa69c78d0fe150163c2882e9a471d3c3914d1f89d634aa68dc05d29c1343e3b28d07abc60e6a67cc6f904c20da2677c03f2a5600b266ec03f19a354ac0354c9baa72148a615c7bb1763208c1cd4a03a94a09c20beca031762080466880b1050a0a2c6778c9b1a3e05f4a678d1b03fe3374a9794fb1a0e55dc45dc4a50e4905f6501828b1a3e0a1464d85fd19de2ec405882011a4605f468396452a9222ea0becc2b1a36280c1458d1f19de2ec4058960b02f930ae501828b1a3e0a1464d8cef176202c410081ff2a6e33725d8cc2b140633bc1458d1f050a326c67c8d071a1e346c5d88cd114064fe61028d158eee14b2687c1f109ee337267ccc2b14062ec4af78d1b03e6334405a8285051633bc64d8d1f2ca233740d181a108821c9425291a899bb1dc42918899117e52342d98cf89763348c6158bb106fa33ba5d8ca03051633bc68f87652b4d2cbe4398896940b463c877823d220d280e5978cd129a633bc0fd8a03012a02f46838bb11a46533c68d8771140a347c143962f1936282629194091a2128165d88d2314062cbca698cef016e02540558cd1299e346c39280bd1a0e09945048a0519ba326c68784e92c8634543a18745280a124424d802d01ba0a0c02d93f89a1f07eca054cdd9762348c5018b2f29a633bc0fd80b7012a02ac66894cf1a361c943b880bd1a0e282450280c70bfa3444b0087a10f4e1ea468794a51132230c28c82750a46187c10d84e92c86167c68a87410e7e1d0c336867d03025014272840d0aba12442ce83dd00592ec65018095165e33bc0fd87651762347c1438c9b2b7a34425d8ccef0eca534c50180bd1a0e09940558095165e07ec66885e72b7e4ddc64d837119ba05fc1b486fb0df2345420a941b2c424eca501ccd129a6280caca8d0719de533c68d8771037258e466894cf1a3633bca9784e903b234545d88349280a0cd424e91c508524cf2acac1b90e4a12942204a0790fa2252501cd231406347ca698cd1140e346c9b8c2032c11281e5018d1f050e326c6778b2f17620cd4441958928f5280e6778b2f03f6534c30995951a36080c0be8d072c6247f466e417d84061d946688a09140a281c50181b9036e47f40b8818102f605f466e8d1506e21b8c1cc91cf103e2084412880f119622fca3c8359028258cc250849900f600b438b861d26be4dc4025856f0c7217dc2fc803502265472acaccef0eca2cbc0fd94d3051a56641b88cdd02fe09641b486fb1a2a13acb1c557d83ea03c2a69cb2f185607bc67795951a4655f404a94d31a3e1dd41438c9b1a221e9c41281ef0e461bc466e8bb106de55aaa69d5951a4633bc6158cd129a6341cb078d1b0eee571439193730de20dbc66e5657873257360d5955b8f92209aa69d5952afa0994b2b8d2319de30ac66880bb015a534c68d87770e461bc466e8bb106920dbc19a9330a9a71dbc04a8a09140a) (ReplayFast.packedGroup 6 0x196c2c286130d5216f47b7502990da20d4245943d09923f0620e94891ead337e7bc8f631e963ba47a38fc119be3dca7e0c74f0e8e1c7a66fc039071a0b64387944519be33c4466836f2e3d3da67448f4b0ad63dca77ec13503423da2744c28f05263a242b985712e453a268148fc11efe3a2401d96ff0526083477e90672106510416d823b2e695106149909f2e923fbe11d8feea0cf0a4ca2086a920ce08ec03996d8a0cf5bfc16d8293041a0e4446b87dd116e0a34330862d0c6e419aba7c7e111ad51068469440ae9b15342a285c29f3700f47cd572b802a008c05f5441852608eca2096d31fc93c96a2794490bd93bf6792972b1dfa5d2e36c908d871e0d1a768c7df106a513a744c29304763a22754c10721193a268148fc11efe3a2475480f91ca93a26149803b2dfe08347448ed11d765d2477282db2e6b5cd446b5749871a0e3cba44e89ae960b6c744574b81f25b62ba4c64905be0aaab6cc38f1cda3a8c74b86cf05be0d02744c03b2dfe086407c97351d1140a67e0828f1e0e5b6481457358c6e042c3eb87df0fba21943d988b7091250e409986610cc607b43af9428ae5708ec1495723ade240ec16f96ccadb30acc16d96f0a0533fe401b96ff204608643ef87b32872068481454458c6e51127e0cf7f05260e341c7963105ba3f04b66c23b1fbd52a614585c09f830e3c1c69631056600ecb6c838f071a58c416e973b051e52a47e086a9071e5b3447a8fdaad9b18cc35494470a8a15342e190989f830a4c11d8fc0acef0e341c8972ea9530a4c11d838f071a58c416e82b32e7618cc14786611f815106149823b1cd93dfe11e82929cd322bc7344eef8b9e5182765c4cb080939360cf96ec85270a4cb9a8eee9a4f51942f642938526349c72687590e8e5c8c21a863107225d1a726d7231dde5b3472694a89cd3101405284f3283d393677796cd1cd2349c765972b2e92159c7268f7f04320b141618ea3094a39527bfc7db115e1f7c3ce87d710720a4c693842f1d965cacba4856708323a44740941f0b9a3dfa73ec391051939a673e8eee9a4f3b2c7348ecb2e565d242b3829308323bbcb3b87df106a349ca208eee9cd35cacba485672e463bbc73482189d973bbcb66972b006600ec1498e771d963932ba4ceef2d9a5c8c74b5747816a0a3282ec07d08053ee62e785cd1f725c9c82e56f3869a5bca765c4351d093ade75b97271d955caeb958eeea9531d643a38391294618c414653f581a652a27fac7131f113f061c78ff527ea3f02ba2c34d1f5d0a4e7778fa505255d0e2a98262ae831b342de508d82160e341c796ff05621924846573f80f601f47d7972720355c4e42087cea05f1754a9894d085275c4c149902f0ace15947a5502fa05e15cc7b7573d85de5cec17342939dde5c4c149573b871a0e3c08c82b0ae7303eca7b5737829e5a1c03ac07502d15cc633d86daadd31aa418d83431fbd3cfe15e8ff89cd30accb988e691e7e5cdc7a196d51cd20accb988f3f2e6e5ba47a15737856a3d1a734c2b31cd20af4b668e729cd35cc473456d5871e5b52b9ace692e670e341c783912e6a08c2149c38d071e0e441498e692e665cd600e82b10a9a08cab99c38f072208c2734c38f072208c402d8e68ae630e341c7839104730aac154854d003a08e2b78c38d071e40ecb788fc885270a4cb668e96ae5f0224131572d80f60282149d72b05265106b668e7685270a4c73ed6cd1d390a4e149803b2cee5b34a208e7d0f060fac41683b7084e3a42a20d677071e0e4411882332d9a012c00d854b1cfa3a0420983eb088622aa149c03b073e5cbc108841d0b9a5cb414987cf0faa20d44579441076d5cbeb3b838f072215f42c1823900b639f2b96c41d007659dc10c87df106a349e1db83eb2d9a39f2149c38d071e0a541498d26ae575b3472e5729884e3da2b93c38d07225c962ef809304c55c4e777971307220e3c2a08232ae473e94777572180220f0ab8fc7b302695c762ea8402ae371aa41a18fc0ae33152c20957139dde5c4c1e154538ee213a4a2957178a22034c0e7571595ea0c8457c5713871e0e440088230ae23110c074861308e95c3e3a781df2e1b12542715677871e0e442cd806704713e961c7839128313e262b6821928ca507a7bfc07d2cee029279ac57728e13bbe7bf8eef1e6a12847c44f9b80da3e0e00d80be9e6b3e6c79a84271f493cd679a803b0ae63e0c159970ba89e5b5c41b57098fbe5c1e3ce80a4ae0b584410c43d38b060f4ab81c05d07cd3eae04185d508093e1e03e80a49eff3e6c79a820b2e063eac46b8f351efe00dc7c182b31f0e1f7ab81cf35006e3e0c159849f1f1215ccb814f878f663e1ab81c2190fbe1ecc7bf8f879f0e04d2b80c19d02693e563ee865d916e19727c3c1a11f0d3dfe08581091f2a3dfcb7fc38d071e5bf6091865305615bee02083c2adf315dca1656f7915e17aab7ac79901415bce000800304ae1ffc14f54cd8c720424b79829d10061ff43d988c7299a04cab79c323064a04cca8b8660ade3192415556ef86de337ab76c07b01495bae2e791d88f331e643ed56e9871e5b4260dcc1d18360dc461656e78e8e1d54b72c49f0db55b8e2c783e6adc32eac2758bb2ad9f22dc3304f839e6a5b3c7c18f87071e332c1c68cc90e9e1d1c1b8872319a55b56b6a8340adbf04cc3d887dd0431)))) (q (q (ReplayFast.packedGroup 6 0x455202ac5c90c6e0104023802f00220e942ef873d051e044486090f721c2042c2b4820f00f63cc43f691d904aa089402a87d2844b010445687f080ab0e944328781091612240a980cf044a0f44a3c881100a9044639e828f00220054017804700820f04b8d85df0b9218dc1d2820b0ae21a4410c810b02221f5c3ee8e571ca6436c86294170fa622dca2394bd23b2198c33085ff0dc61d7c34488a710220d5a39ec041008e1f3434881130216431a348c57100220054017804700820f04b8d86370bbe08643ee88b70cc2198c3af87db115e082c2e483a50fae1f4c432854b0916122428684a90dc20f9c893946122461a44105807b297a1e041c585ff02a6033c11283d10f221cf2893d12722f601ec1e887808f9b004400a802f008e01041e0971b0bbe172431b8e5f2182396c87b90e121c6042c2b4820f00f65bac1a987ed04aa1f3445787f1a8c243ca3e6c10b0c6e0e9443487af0faa1e1c244943902a6033c11283d1032a1f323f6c54b0b920e943f887ed10da1e343ea848909520f44b9156eb853e1ffcb75571bae365c9eb9382c5058e4302b93d0c705b6438ab8dc2b30bbe154c2a58637074a0abc156834b071a5c6c86090f721c2042c169820f00f65bac87287f105f621b43c690df0912014c254972387ce43aab8dc5df0bb6175c2a585c904160b6c2b882d11cb2436c86290c92dd60bec3f690c30faa1614b8d90d8ae3f0104023802f21ba43e408591a70ada3f3c8b0571b8d86170ab88c07d0216067c21184cb026a1eb441c8865080a5c2629c848aadff163c1f256d1826a1ec63d8879a8f9b1e443e65677a862549ab2bc6370216067c2659439091641f643287aca02718dc085819f28c222b445988b110ca1ecc44688b7091204bc0a785690c6e042c0cf870d28b204bc283865b05a659e2804c3e7219d200e4368802a0071d443184fe78ae20b5cb8482189faf0b640ce94389fa31bbc26f4fcf85aa0674a1882189f7b177c20a4fb78b9a10947818f692e2217b27b9c4431e053da603e842501413c0e03e85cd1e053d8e2e684029e630b64a22819d119a1ecca1c4f2b85f608da78fc46507c93c0e21284029df30bec1564ef58f6a04ca768c6a72d1920062a18541089a0f943f7c01b08251f9601990ae84bf097c0c383628fb3044c15e829f0687595c10c4299806e0d3408482570fde505c40087d7053e14cc10c42238fca1f62110ce8919be0a641118ef904420af41618f0284433be42b9803b04423c0c10c81090fae1f7c43287b3106a04d4a278497200659dc80442219df215cc01d8293071e08643eb87df10ca1ecc41a944f04420d0c1798ed1021204d4b688fe69da30a4c1c683911da23bd41a68f62844300ec2b982190fbe20d4a2787b30fae1f8477c8f1f0d021ff41cf8391021204d40d0849720fa190c14f829d069a0ddc1b78fb7044232c277cc57300763be47e282d504321f7c3d98f691f9d0d0e0eb81df1e61088e2b9803b03ae077c1768f2b04463f147eb82190fbe1f743d988b706863cc60da8efc86873cc47e28ef906863da60d08fd086873f1477c81d703be04dc1a181b518390d0e1c7837106853cc6149838d1ed10d0e18f971b0cc9088e2b9803b073e0a4c1c6839106863cc4809810904321f5c3ef87e10f6604d40c78efd1ec6063c77e834d04463ef21a1c293071a0e3c1c883431e063b447b98ef4868718e42b9803b05260e3c08496ff04321f5c3ee87fd116e0a7433082f30d520d0c7ed56ff821218e42b9803b04321f5c3ef87dd0ffa1ecc45b829f113a0ddc3314fcf826a042c24b8fceadb315cc7f6c03b04313f9e24b8fe71fda59de2789066a1073de43594f2ba1063be416d8fd69e3f3c7c2138f2a85333a2466f8ec31f920a4c783829905e63f7c1c7833f068e19ec176429982120b0c01b903504ca15b47fc8faf04320d343eb87fd0531595e3fe87d6ac6b03e4036544183e2595a841c2c505863cc2833c1130c86122a814d71711493f0620e85cd0be10886149820d071a0e441104223852608341c68391052e0dbc64a8221844608843e887810b9201dc1314f1180160a7a768c57300765c9c7888f2b043210747684f79905223727b9c34d1927324c10e8cc89ed30e447b1c21d19253d5e45b88b09e7707dc1cd4d298ed61acc46e8829073534963b5839a80ff109c1dd404d841a01fc026800e985f0e341c78d251a520df46174efd871a0e3c6648ccb06de3062774c4cb09153abe0638ea983f658d2744ceaf1d1201cc72e4e8981fa3d7266fce891ed23d2c66f82b31e763de41708ee91d523ba47a38f732e523bf27a8c0fd017d3bf601c944f106e1ed477e4f3b9d123dcc74496ff1ec63da47578cdf05663d2c79d973b1dd20e341c782b1020e00747a894451e8d3d4631b839f118e233445b8865091212a47a890291ee53d46149820d0b92152c29f83e70b123d4279dcf730aa659dc79d85450a9a5bfc7b1863705660e7c149820d0b9e3f040018f470e1e198c83388c7119220d43e988af289e16242f58419083a3d443098f5d1eae03f422684749f83154cb3b8f3b0b9e15142a696ff1ec618dc1598f470e1e198c83388c910da22bc245945d099210647e050298c6e40a266fd6ff071a0e3c15496310556041c3248cdea05320d481484192879419e1cf8293041a22cc46687cf0bd6) (q (ReplayFast.packedGroup 6 0x37d41ff843120bd428628a8519214251a6b94905ea24f1ac446a88a2a143403c819804d09463ca48498497210e042c26584872eaa4272809d00f2066106420d9640a01f127c0264fd5ae3e417a63bc76d0ec617a240ac6372a2e50e2026c8152066013420c912720be106c8494815809a41d440a8c711db9205684e842d212501360269033102a41d4638c4350a26146407e8472902b013481990a11d365d448258edd0a2e07640f085150a3212542509093210e3ca40d9819f102a417c2658c7118ee0f1c62b481589423ca424a9087212600c4b8f8fbb213a173c80947958f0e2144781404da8d20132112d5030d6d013602681938a26145cbab404da142013431b856f289e20cc45b865b2d16424a026c193214215bca278833116e20b43fe88372c66392c28b85090a2a421c1d694b11faa5cec31c87b50ade0e7c163889d0212198c33081ed02ee089414f829d09e613541bb814d10fe221440388150f8a5a3c026960c832742842b7944f106622dc41b87b5105a1ff41cf96331c96145c28a900f210e0eb4a588fd5042218e484984991e520b1c44e81090cc207b40c9829d0f2a13e433147958a26145c28485150a32389c70e81552d2e03344398794a01f403c8495525829e07e43b195250a45403e80790a0ad630ceca14500f8ade513c31b8833116e403cb458662a01f15bca27882d10ca18dc245810b2c661214419900f2d16222c45b856f09fa5ac432d57578d52131abaac41d0b9a21a443588511066101400083ba8dab017436a57538b9a108426583feaea3145c28c88108f171e2c419574f9a0630842768d00a01f0b34807573b89323ca2b9ac55309253bd677a8836ae5352b42189074ae470254133571f8a2a1464256c0930bbe105a255c649055d11160cf909281a312b42558447088a5402066c0cd01a21e02b19d71f2dd65c8c2898c0b2126145460284e917f206540ec81e12c655c7e251971eae47424c807871321395c7e84996eb2142144c28a819503b2078480781b70e22301460584e9017a2fe2b8dc5170a2a3a3ab88c67306915c16214944eadd71d343a28722aa2f545c331568b8e22403a0cac1952d16300c27c8c04ad1713b42798c0aacef050c0da565789463ca2b20d12720bd09ce06982729c0b145c28a8dfd09d63812b02c74d0e8a56ae3408720ab5307ccabccfe70a4551a601d8f70a24f145428c94ad1dba10ac84e50c58ee240be0ff96409e4b3c941cd50098eda54a47f3d5510c3d3ede3b783949e4b55e44124ecbac061c62764c11b09253b0616a8fec9cab0bec19f48a79dba3944759803b1d663b0445385651caa3ab416a97049d1f0eb4a584e559d6608f475a8e5380b653825c6cec901c23ad2453c5170a320fac7288ec9102301741f147f1829e1dac19c8d068fdb1bec0c583688f1b0df41bb8bc48e7b1d9437096048e1317342e3c56b1e490f062349370844b1904371829e8333019cad54195971a5a2c5c741118eea51a202ac1d12b51013e02080472e3e015402790c102220b6487341118082011c860810b0c6e0efc0178013032a43b420a84c9091621bc3da8110832b010402390c1005e0892088cfd721cd013e02a971f0222066402782db0ae218dc1df8041005e004ca9396770fae1f7c3ed819f107221943ce88af0916132420a91831f6e4632027c02f02225c7c2b881991f9e0b6c105863700820e9446b88f10fae1f7c3ee88650f6622dc24584892872198c330850d029e06540c8819f0ebe1b84345871b11d223b4439881d096a135c03e878d009e3a3c0e7419982225c7c2b880550c6e0efc0208047005e004c0cc972707810666088971f0ae2015431b83bf0082011c01780130332432416883c18b8e08620ccc013008e010402a81112e3e0efc1e0802f002e005400883a70331171e3eb88650916132420a90d10996435a0ccce591caa06642ae86511e561cf486141999ca6395c2b8820b0c6e0e942be87ed082a434403e85c70566086486587d70fbe1f7443287810fa61e7445b848b091217442e986630cc20fe426881530e121a2c7f380a1114a066406281ce8b8f15f42a68e591caa082c15782ad06960bfc17d902f2186431411e835d21b2162c361875d0c56171a3f6c5710c6e1324245886f0fc21fb23e6c5c10b86181c3614111808e0104085971f0f9a011c020810b0ae218dc01782190fba22dc33181110e22435a088c0470082042c8654055ae3e0104023802f0b920154088810b218243443f887d710721e4486b47f18ae21fb239ec23d21b2170c2e086250d850446b8f80550c6e0104023802f0022044486090d1041615c403e873d0fae1fb610c87cd85ae432a39ec54b0b920e9443287d30f02122425483d120111a4633086a90b850446b8f804102221a4439e974f0e7a15c402081110d2201542e48637005e0e9443787d109121f341e888d70fae1e0403e91868f9b00442a584a907ce0b6c02a8041005e45c4b8891768e7b010402a85c90c6e43b439e886910a243cc3c8c07d08463b2a39ec0410916132c8794691841643da088c041005e15a479881110416439a088c5690b9218dc1d2869102221f4a348c02f0ad23cc402087d711ae439a112d71121e5044601785691e6201542a58637008200441d28865091212a41f381110f020f44875917105b6595c8bb411180fa) (ReplayFast.packedGroup 6 0x2e320cdc5170a32066a2c0c4a3021d0ed64538ec6874b03e4a7c429585f60aaa087cf2f00a23ab42c0804d00a23ab414a810f1e1631c478c42959dda082c1da82951e66228c0268e9b0ace0e8c3e788351e320e94785803b083a0eda1d2c05118e23ab214ac04d074a0ed414a4d0b8a2a14640458416876b17342e78f152e3e3bda1d2c10f07690a560268eed00a23ab428b8515074a3c741d694b109363bec78585810ace3c8c21383b3105a505c1058e9b073e1f4c41b87e10ace09947f68ef7052a53421d2ceed00a23ab402683a5076931be28a8519086652b21d2c3a50b033c54a8b8f18874b00ec1d2856704163a6c7228509083a0edc41688371062505c41c87d30fc222bc31f863b0c863bec2c08ef7010653444728403080a08642f6944b06ea05e41ab86010c2e5a522c0c241047a3bfc77985811cb1228e28b85150c6e18e478e8e8f1df521e60fe940a8e0f428c84b871320291aae195865b82d2558c1cb44cd899a32322e9c70d0cb51746a0283b68a7b128c6fa453b873e3bbca248bc08a3b18dc33044af80460512087c10f07d63c3a028c4af00a1133671c84ed1c7d12beb8f9722888f04640a244458a7a513a21cc8391e050f3e1798f8c833716142c18f3901c23d520c9c1ff0ee20e6ca3f8d2a82a354bc1db4051809a11140c98f231e2a10e40288f0f021f5d4472c40519e663c8c7858563006a5c144168839084601f404a81d903c206cc02884050ba6174429d853908020e8c28b851507d6111c0a88dd90ac600d4b82882d079e043c3c0415188fa129a087c1510ac600d4b828833111622dc72285170a12145478e83ad29623bec087819b0d161c1a0cdc4b310f221cc3e288a30336147427f40519d36158c01a9705106622dc41687830746391428b85090a2a132c2668f1d075a52c477d82110c72342c35586ad0fa617441fe88a510ee31bc25784b307d601441ea4c6f8a26145c28c8e1709da31ba74dc5170a3216142c18ef301c23c3a685c6390e0f196c2bfc7111e0910e6799804d0ac6125478e86370afe3c3c2c184388aff145c28c83e10afa10e600685cd1e5d064e2508439088a013424c857f073e159401a842903261c1c82b90650c6e513c4168d0b0fa6082c7ad4d0b8a2e14642c285831f22038481f4707809a15943838429006a1e44427944e8e0f1264746954f20d5064e24c819320ae1734845419383261c1c7414bfdab8a1122383c4450326419421c857f085200d40268565289e20cc45b8539012a144c28b87072ea240fc1f5843f17fa13acbab865a97fb144c6e34707885200d42b2944f1066222c45b88370f3e20b443285130a2a1464242848b0016041c0a887071c3a2ff40fc81670f6e1eec6e88871112e0fac293872b0969064e21c84450afe10a401a804d0aca513c41688650a7202543a285130a2e07640f087530996342c245810703263f64753803f098e3a6c36d41938a72111421c857f085200d40268565289e20b443284cb0916041c41c807d080220cc44588b7106e1e7c79481930cb61c4473a4f2980fa1c1e2898517007e5d5c32d86610e0e0acc0a2818f013e13fc724c0c92ccd15fe2898517203e5d5c2bf400d89960e8c3c888530f1e21ac3e7800d09151c0e28b85190b0a160c7c680e1203115fe81e8499204e01342b18e490a123ca47e58f4f041615fc2ea8fb3047a09047c68e7b1fc2160602d82fb04ee08c22bfc4cb0c6e158c1d1879110a61e3c45b886b0f9e196c242848b0afe16042c187030e0e0544afd4f298c6e342c43288c70cb63b263888ffc9d370b740db81449c97016c0384df58a2e14647d680e120a120be28b85151d911e1608c82ae8873416c222804d212e392c250902d083e158ca27882f0f0a20dc3cf8e690d523a5482d902d083e01f404a85130a323a6c21c8df50c263b7608084789beb37d42db83eb1a36412274dc5130a3241bc23980e9014139a62898e4d8a2e131a725c035094240b26fac5170a3216142c18f9f01c24122222c4a31e463c542228f2e9a93159ca2b4d0b8996419a222c07d084601342b085cd088a3c7424d8f0b006a513c4168837106220e43cf8e68888b17341d18791107220b45e083b5893e3c2a18cc64902320b84157404d809a595c222900f20663dc42b983191dba00d484997050632342c84990131e52403c8198edd006a20dc3cf83b5014a3eec03e8fd49a17128c02644458632111476e453d906e1e7c05243b5a0260c6476e900f206600d47264319809a145428c8497210e424c1da8319099651a21dace9b007a01b407d907486330134b1985130a2e0ed426386d11fe23a6c33d90a103ca1d4c28a851900ba016c825830f078e352418c8d0a876b01348498497210e41d4a8b905f099641d4a8b905f201e40cc02684a31e5200e48499013076a20b443288392c6642840a78497210e042c1cf8e4b0a26142428a848b0a7214f431d8df5019a1014040909d096a21e46f081f90f89545e28a8519086252b284ec04d092e421c807903309463ca401c909320260ed441688650216122c29e839f106e42846fa83cf001e18fc29985392c66392c2848081213a31de41888af1066222c63b84ff09fa07b438580d098ef07e463b80d09beb013424b9087201e40cc2518f290072424c80983b5105a2194085848b0a7241d441c85150a32))) (q (ReplayFast.packedGroup 6 0x4a8e3b8959710554a562628478844b089429352918d1a1ada053c0a7252a108494840a7883a109c95140a3814e0004051548b80ba5bfa9e1d5030a4d473646a88bc8c33226445f8618a397473420e91caa35f46bc9488425235946be215841d235d474e20f91d2a4074e8c9e1841f240551ae10081b0a8d3113ca005457829e57caa25c05d07c951160848c768e4f084c393543f873e51aa3ecc6430fb10a6615f8298a85f0b4ca66540b83f2591a9d4c1f92cc94dae0fa9568a3cf175c8f34fcd83f63f322e9c5690ba54d8616c94449e6315a4798535d83e65a6294ec1f52ab148863b795cea14707ecaeb452586ea14924b6c1f312d93a6e2768e9a8e1715943854111871a04427ebc0311fad428601a97049f8315ac7e0509d87165c5a849c0d32c55422e0bc95e6a10f07ec688507583fa53c2835c1f52ad5417e1c5948aa09315cc8244f398d4e3ce23f2c03b0fc9416e1bb96a6a0af07c4ad94bc1873e2f02472c20f11c9235e10588d690571dc44154ee988ba3ba2825c0db29bd3e8e03b8fa2a09300ec1db5043a0864124527836f136941261b8837d1319410e5198a8306ee2642760c5731d81095603d85cf04a940fe2ba86cd2a0d40ce2bb96faa0331a3417b501584b21fb2809c52310be112a807c18109c5401e16782d321f13fc619196889fdf153c2a385bc9fdb01941f14fd583b6074c0d94fcf80c207a27e6c393294e23da7dfc20101ae07a27ddcf9322cd3ed61f5929c9f534ea41f593d29f3f3e7c16182db26593e7e92d82c524413e4e8c783eb22e53e46149823d1fdd3e1632682ae9f03146406d81e89efb07dc0b44f7184260ea42cd949a9e73125cb46496d89da148a4b5c96b12da1572795c1f103f607dc5774f29911221a278ccf19084e10749b54f19a6c210849ae4f0b86da0dbc6134f058c161572774c4092b4e14b40e881d509ca1d2ca074ed5819217ec2254ec180765c2a75ac7430e961c72756c5152b793a6e0bb8e469cff07cc0d44e4783e606aa722c1f12c3537d63b496869bb3227c414947a902b00dc16d88149a174194b8f8fbe98ef18e414e48a78a2614546f08c5709f23792451c2db058e3d02385c3eb2a411b562758bf88c7f042c77445a790ca12220cbc6490d0904be73f8197025e169c2b38037092e127c8138ffd1d8e042c7e745a7893e3d3a0cbc0e10b3e15941f5812f0b4e065c1208f491d660144018819d02160b2ca64453d9d66067c7b641978b3e18fc251810f007203841f58565077220dc3f087b50b4e04bc03b81970daa14f47f646d5821600e47598f490a7a5c0231fcf450b3e04bc75e8051006215942d3810b1f9e3f722d3c12f01c20fac2b284970b3e3b540288031077220dc3f0859f00a2159424b8f671d82401a097c5a7025d065e16f81968b033db40d08f488a7b14f47a082d51f8d14f616182bf1e91065e3a681e10c920bec15682ab003a228a097c077025e09040408e60825f01dc7378081807a14f203bc59f00ee043c0288eb51e7212647cc8567041603841d0819b01023eb431b84a11f1a0fac45383b9105a1f4c36a8fa88103167c2c080779f3e03846fa8f8d07d6229c2b283b9106e1e7c6ec8f990a2a1464040812f1f221044a5680771f523ad4216943e825f1454265841b1b8902060708df51f1a0fac4538565077220c445788370f6a20b443288391bb23e646858e470a1210647228f910996121c24585390c7e10141ff80811f5231dc097819701a2185c38585e89c8b37647cc8df51f1a229c07083eb0aca0ee4416883910ca20dc3cf8e452a2e3e4a722c4191a163ad40cf8e9b1c8a3e4274dc4cb2e121e42722d71f2dda3df26facdd91f32049c0cd81d903c2127c7d68f9f0ac618dc7c98c711d6a06cc0cf8df5085e3e447d4800d8b9a00326facf9f1f5a1d343a28fa90e3a10b43868c6c9bb3038424a8f8d0aca229c1f584951f1a145c28a83ad29623e0428984971f5a0b1c31c97572a31342e28b8515021604247cc8e8f1f012e3633d8cf4914f00ec79c48a3846209dc1b4484190821f7a384c2d91be91b562e485cd1a163e42070c0e117191696a178e9a81c35d4482181012ea2410c7c7805b01c2152c28985150a3211e42398613083201bc8278013005e010420b90190e1240fa29bc0371f9d038636a8f550a6e03847568241114d14de36a8f8f00b607943a9828f0a6e0c3411b45378daa3e3ca7495bb1eaa14dc01b82c30ace09a47c78dd9114609dc7da807b04321f5ca0b87fd04aa14e42d24dd9807a3e3c29ec05b2c6914de7c7859f00a2043c1d288a28337167c2be85850b0614dc5c686d51c8a043c0cd8dd901c20b1429e4dd98afa16142c18b8d1bb23ab636a8f049c8b16142c18b8d0a6e15f47c7819b05860b3c0708ead114d1c0e17d82ad003a3caa070c5170a32038229bc5830b0a15f429b87031c8a3e3c5c68e398082392a6fac1a10e22205229bce390b06161429b8df50b4f1b4473445a585e20bec7e68109053914de2d380390a5e14dc2d245a78b06161429785370b3e043c0cd84a3007637d42d2c5a70b4a5462782cf8f1d5b016c795434386860a7274dc037026503867e680e11f0139fe2cf85809ccb00f40384e458a2e14641f04e398b0a160c6ecc8a70482066a5c6c5170a3239fc0708e64914f145c28c8fe301c23e12451c5170a32) (q (ReplayFast.packedGroup 6 0x3de63b58f79073560b6baf85af1fcd5e7e2d7861e92e307dc4b853e3af3e4f8ac15c17709da39fac14c571033e2052bfac76f07355e7ebfa83392f3d5d763b7861caaa35d74aa8861ab04f050c17755f78eda57dac12c1ff2b331dc4acc58238cea1b6ac10d56d2b15607e0e981e302096076be681f703e22e3ac0dd81b06e20df461c581b9aee0dbc64457f1816a10eabf1c6e102ee13cc26a5485acc25214aa64d7d86da35f29f1d7f112f530f69f1837106fa30f29f1cc8f06de35f29a2c41f2689420e8419798a7871da49e18df4a7172c3c5a653878eb21d5c2ec82632fc602340f451d5a3aa4e1c9f1842d08524e2ac0cc3751aa93de67bc86b4b02f2d341bf8b22a75305dc9d45815828606e2a8cc5af0d16053ca8c58138a1e1a2ca804b0f961e2c441bb8b36b023179cb5e580f86e60dd4627580d86f60dd46af57f38ed65fca587c37106fa2c3ac05c6590ebe07ec19696c730133de4b43580785aa496ac02c1f703da2c42c01c4eb188d60066588c9506ea328298bd22b262e0b0c93f57ff83fe149abfec8cb0e2959a6b348522aff70464bc757abaf565fec5a5833315f15fee195832d16115eae0be8b2306722bcab8ac74b0ea25c1615097ab06cd014e0299704966b00f40364b33966a5c5419c832716652cd65a58b09063e2cd2bfcc1fd2c5553a63b594e8961b5fe41bd837d16195fe658d837916610f6e1ed8068afef005c01280be9f0700447c155c78e961d0cae357f5af3e0c844ac57f38ebe36e2bf8ca7f063e28b2bf7c42923d15fb61b98d5eafd70dcc6a94c9b89f2326abf4c2a104bd5f9e1e38d90afcb1dbc1cb57e3811e5f2aa78d4f107e15f862f39750afbf1dac1cb57dd9892356c1bb8db8afb35f6463697db86e230dabecd76b06de35babebd32d057a4aca98fd289263e0b149bc55ab8e961d0cad557d5aed6303a17ac14d05e954ee1b88c34a4f7179ca9d5215a42a0b1c93d57d381b61152be8c7690ed636d2913c2c5244d579e3b595e6af9f179c6cc57cd83fe07cc0fc8b86af97176413157c98b260f82bdcc5412f715f1e9df841b273d5f166de8c4b06ee3572be1cc4f09da36cabe0d7c127d205f419c8954af8327c453f833312c130fe1b6837906f630fabdfcbd703da312232dc14f0cb55ef63a587430e455eee3b5876f1bd95ee62a186109a4334841be8c28af6f13ec2798e06af6b19f475a55cd83e20de4ae69798993b304c1be8c9caf670de41bd8c8caf63175c20957af8b5e4672bd6c087010a07a2badc68b078e5d6c25a560985225822bd5c1db06195ea6bc48a12abcb0ce4af257a7828e0c42bd2c18b091d340627a84eb1a015e8e276817728695e8627c957526b95e7e4b0832714295e6e1e3979b0a4d5e762c585c0af37217caef579983e20de41cb55e5829e1dac1be95e480eb05343468074af2f0c34185815b291d5e5619c96750cb2420abc1c75f2f055e4e09381a6af0707ccbc1579186e24a8abc7c04302895e360bf978b85420d9abc4c213042e0c2aa81d5030d695e0e1bf84f90cb25e0c2914f058c1a3c12a31c1f528c5548ea918166a3a74dbc8e993648d731ae4bb3465b83ee196abc3c5af2f09196e09683790cb55e1619092908d731a2c43888d30d6d1ad635c872b0d695e0e44b889511aa232c359873123d5391e7238520af03422c42dc85b21253fc60a68ff08d2b034c0aa8694ab93053caf24c9b99365af234ac3c70d2a5722bbbd777098d5dfe9a69343a6860fac99e577d86f64a8abbdc49509795de62da83f2aeef1234768407580ea1acabbac7690a4d5dce0af8310abf704b41bf966109f2225c44a87bb293e059c0e28e7e9f3f3e7c959920f058e49e2723d4a11c8d05be0b795faaee30a8417655c9ab92112abb7d769255d5db61008f80a8c7053cbb3946302d95dae27c837d29614e5609384a69f533ea49ca57699f6a4a4abb3c14f2ec15d960ed8310aec7053480c5761878e1a2c25a575f8eda149abaec76d0a3d1ee60f687b902d15d462d79750aeb7072422557598076513ababc7590eae1d44188975586b607a2ba8c76d0c32149ab9dc6830af55ca63b895f2ae4f047c0f457178eda57ca9aac7130e1e4d52380c70111415c2e8d19185084a42eab84c48d098d5c162c483d6ae0310741dd56ff89421254930810b27ad51a62189468a3bb00ec01991dcadef057c18756a7adee1f6ab4cc1fd2cd2149ab4ac80505f1561644d88610a4e0704ac2568f83e223ce1be88f2ad1b21f441055978db2565ab45c6d90b895996096816482df5c9c86e82c3227505ae0b781bf02d5595e16d8ec08a4b1d8c2925405a80a0eca69fcd891a7e0c7c5f356478ed65792b20c33b17b157960fb95e4ac67010403652a7a53246d420f92a6ac571da4112561b83160daa053c0a7254e4a6420d92bcac1b019ca4755fd8da20d22a12c68d284a4a72afdd72721f1579e1cb95d79ef21ada8bed17d234a0fac8b755cf83f21a340a687690a4e225c3dd880711aa40640b482c70d6557163af86590d6556f6009801b00e156ce346814d2a01565e368857aab23016c02c8310aad71da4ab4c1f90a4d54bea2483baa9bb004ca6e5521ab222172a8cc3c72ac212d4422c8711089545e24a8ed0a9e357f429354e983fe0892a6fc695299b0f1c25a52a383fe4a8aa64c119055952c6695947f1055) (ReplayFast.packedGroup 6 0x41ba03bce95007601dc76c85130a3241bc07d83a49db33b64019807720de18b428c8e9520de144c76e4f2380260f0a1d2c62d08f101de026823d1d2a04bc03b90971fa60e9416d92510b6a584471c902c874b3c8c02883a51db13f4e31c86371fa65c6c84059338c6e122ac98c433008a02fac97d60d01ca166ac96c4f903e654e2a3fd8c128fe5fd2c95c1813253080c0da46698cee19a42ae5927840202c40db41898b1e0f820c2c189030963d601e98f4ac071c64b0197deb23b647422c47398b6a1ce2c92c18b0df60d9ac91c8ad289906160c2802c99830a1466059218c0e5e72a5ac201296950961939424b16762cc2ae591fa93e208482b591d83c612f2273c1dd09cd57760c595dcb2371bcc37b855cb07f15c438882d7307d64662b790a0a84f036c22c473986761ce40e181cb0e5e509ac8bc2772c196456142960cb2271254769486d90da2332c88c03311a1643e288850d0106175420358eb87fe63acc79590d892a3a2ac85c4a11e4164263bc8630b20f017403859058082588ac81c839115a507aa1fc3d30f0650fac80c4991e5963fe76984991d5541f683e9438b1fb18dc286850f09093ca6286850f0c6e63cc7948484b1e7143428598f2b1f763b4c7cc86f31ef1f8446b58f5811600b2c79c70d09f90ffe288850d0b9a0ffa1e9c5110a1e0f4ac78c19f31da3ca427f58ef833e13fac76c50d0a1e042c2434401880263ae41c88868237046c01658e98c860a72202c5cd08092cbebaf8b2f0969639e38785690bd504de0698136aa63083ca9858e5871e1a743ae56b183ea5ac27dec0931f79166e033859ab1c716ec2dc855cb1c31df4303852d03aa1162c6fc4a10365166e2cd83e4a97743d48c290bb224a15c401988e529760862c6ed0f521d20fac87556db8a96150c2e152638c9a0aaa928c5712db5492693192490836494263acde5078e387a327c3c718e9192e327864b0eb955362138ec0a7fb07b40f78afc8c8f1d7c371954d27fa1c62322c6470c8a1d72c04c1fb0ed660241cd58db83f603c206ec139027e0372aa3c0d32a8d63661be982ab1af180410e88f6b1ab16bcc69d79f0e6e1ada817c76f205d634634c86970ab9633e1cd81c9319b208c3dd98c4b19707ec18f8c2b253963266158168b18f3da43638f02ad5307ecb5480f0aacb5594a4658c583ea05b2c61c72b073563063b6969cb17f1bbcc5ec7730e3962ee3b3969d112e226446a88bf0d6262e639b861eb16f0ce4a3d58b58bde58ec05158b3804a1052b17c37d28810c5618a962eb16317f40639542b15f0f84be498ad8b2e1d72c53d6c3314d62ae1098282b15311ac146406180c20f8ab5ac1fb073147362d785fd239a5ad2c53cd8d06da359abcfc7672f3d04de3009629026e09d2c4fc5fb0ece16bc30f88bd118621ccc4f58a5ad5203bac51c45d2835490e9219258b14307ec7bc589f90c25d6ac4ec5af0d6d626e037805700ba11628e6d1cd0c3d575eaeb839ab13319cc392582d8ece60b2c4bc6810e4919d633a8724b12b1dac8175893824e543ac48c5bb0b72526ac0dc2732c5204de43087fa825f04bc0264131826e000c09857418b1e1702ad4c76d2b51492e2c59740a487490c1f5924a9aaf0cd418e8bbc988b31146ab83771b4532361b88c8cafbb606cbee588f8eda1d8c6de588d9892622e6dc84f31b5962267198e3f09e63212c43cdeb1b0e0df462c58858b66186a40ac57110294d862b493609e6300c4798584b8ae6612abf9c7692fe560160fa9804afa31d9cbe85763864e5d8aaefc6012bbd5bde35396f6ac1b166cb0654698bae51a2068c51101a12ff62888bfc8f9b14643e647f587161fd20a4c14d0291620ec4298831b31621618e83371a8d620e1928d2cb06360c4baf58819bce378c2768c5ab0f36204c3c8d98b1030cdc19d8bcea5c74d34971823d250161fe9a791c508564cf2c3ed449076561ee102852caa4707e4a9152e7a5ce08f49425879866a2fdac3bc015003a01c2c3ad7cb04cd61ce2c585770b8161c612387e7104535ae6cb8d6b06de31a2c37c017003e01c2c36c16d2ac7558c1c9586b80b6611ac34c4fd30cf222441851db89b606328dcc0390076483a8d6d1b9235a08f48ed5865866e3022c2dc20508ca52d26a7d85b063a0cdc6a7505f81a6417a2cac5950465618e699832317ad554e69a832317b154c62ea953111c918763b695530c395d76bae97f48c331db430c8522b0c30b7c18850a9a17608fc854510fa1ee453411d910eb0bf468c87b823d221d6176bae958ab0b736dc1928d32a16342c41f590bab0b316d42d98c0c8fe307dc3f858578b5e1d9c35c575daada5d72b8ec0832e39615688590f3047a4672c29d0a9047a42eab08d6d90ae600ecb08585184520d1ac26d84d068d57aeb6c95eb2091613e177984d85f60bb286fd84521ea437c11f90e4b08b6114120823b22196116c22914ab09715ac2b292c0b093159c2b68573273d611e2ca948eb08b08f487e58438c72198a87dd125047a43eac20c8b7307f18dc331583da2ba439c11e90feb05f0dbcc1755798eda55e2c1cd839228960ee6bf833517bd60e6877823b220d60de2da85b31c2160d601b90ccac7b173c03d963d014160ce01b8f88b03b15ac94d57bfb03a5efac18c76d1fcd217e42f9628b05f05d4a20577baef6131abdfd7cd2f7d))))) (q (q (q (ReplayFast.packedGroup 6 0x5af2471ca5b031e009c1d38019075655ba30cc85b14e607cc52d84fb327627141d383a90bfa179c30c8a57275a0fac9ce485b94b664ec4e283a907560eb44718377146a577442d8a5f08a629ecadf88ed1259216e5358a5b09f664ec4e283f710b65352471ca5b031e009c1d380190756238c53d95cb23ca0a2c05f55cb94b6063c01383a700320eac237956f817e4752229c3a90756181c231845291c764ec4e283a9075656fc49688e314be23b623297d291c764ec4e285fd0ec213ec1d583ad0a22034cae58a6b2bba28d483788ed11c62184b62994b14fe295cab784c314c5654eca89953136d65c61d5996d30f603ec8c1593b850a64eacb7c3a7075602cc21f596d874e0eac21f91d514b5487e90f9228b2d71e9c44c8522b2d30c0c11b596792de57744ae5965a81254a2cb1c3a9075a05340a79961944a657e7688ac2b2bb01b47dd595bb2b62b743b68ae4b2b71d9c3b48adab2b3617cc2a87133079655e9f58282a75f10749d75953b2a62b82caac98b1da2268aca9c4ed15ad57de3b385b12d6155c62fd95f68a4b59842929570b2a3654427984f9159d65464d584eb134d518e52d8027003202fca31994f1509518e4968a570e4a19cc34084bf14fe5f044b0946314c5653e1d483ab2f8a29ac52b83f709de4e941e384bf14c5653604d9250b2970ea41d6868d0d1628547688a62aa5b54b4290593b850e64eaca4c143094d651ebe28a6ab28b0a84173594388d265061d383ab086d64f6c168a7eb277632452f8a7b0bf624b4064993b150a1d84c9e954314ad230e46187a901d95af61bb96bcb27764ecc9fcfd114d564eea76892d14f6632452f80c9327656b443187ab01e264f60fa8960b27729ec2a3854f075a295c2e085b3233a64e62659196b26f07f4c9ac0f10f4e2264c604fd187560eb47e858c98c1e6322c74ca350dc2577453558c987520eac072845ab173076c0e981b4b1570ea41d5860708b5627609398c8b09302f421f58118c0e114abe2c1812c415dd61b8950aaee7117c2295755ad3e57a413953e781ca4f9aba4c2a105c10fa634e830b07d25e5a953c17b027206d230ec5e70c3946be8d792a6addf0df460d4c3f983630fcb77574586760cdc5ee5351a6a24acc1649378a4fb49f416b9228a4fb49f490b82c1240949f615f82d924f95cfe19692a2abbf0a841a45521aa42577a112c68d04495c9e1b896bcae0f16d4a784801885e200226cc4d9094d4a6619f84ab06214a5e18297549af70b8c1a44c8d8cf215ea61dd7c5191a30ec1be8d7a991b0dbc6464671b092612c94c8561252d199e33386710ab95bc65ee837517895ba61bf8d60ad9b3db48f8569580720eda788c34d1e22095a233c0db0c0e119ca07568384b20a0aaecd5d92ebd5906baf889710925a0aab2c5b30eda5592b18c1fd2ee956763539772ab1b11cc1458470aab311342cd553f8a9a15142de53218c5a1712400c801089a0f0c00880132e320f9290fc2c505ae0b6c90f5229a4520b0c16a9320a45348fc15e9228a68b562407652918d1662723f5c5f10fd65342928c17506ee06aa619c31f2ab1306e60d8c3f301e30ca34fc5170d3d046e32682b081e700fc08d40ed81da070407951d98ece208c41288d5117e62e435b4389871205343e2436783b60d9a84bc76502ee13cca20508181925b02503c523140e135a1acc36f2b1a05d41ac506f8ec2604281dc7e7049140d619b947a9fcf17f43b68fe73181408e2a58553055e5e5a80dc32f067605f27fcca5b14b200b24b3c96712ca00b27efc16b185707dc6154fd793e605f44fb976713f13f4e1d391d49f93044cc744fafaa7e4a7a7b6d39108564f427a5d1c5268a4cf279fc21504cd1e6621592b0813b00cc10c879901393c1e19b96409d87303419a8dba9cef15442a485be992715041f34c2f842a62aa298c38f02ae5c9c170c69d06190a6e3a5836684a3118c9b840a59ff2324c1598f4b05260e341c882511f5e5c94132901b206a3b0c2e684250ada549cb9f80332b3a1f7c37f870f0f3a40ec83780a51e0e063c1bb82e305c230bc7b68fde84a33d2c1498251069a3f2414d903b2e925b3214dc251069a3f2466f8f4b00660e3c1c696fd2046324c14988d10fbe1ecc7eb8f0705ba5b32128cc931e960e341c782511f925bf466f902300660a6c16e97490a623c1c81d87df0f663f5a14dcf4b2d9a0a4a128cf4b05265b341288c931e960e4414d88ad0a6200cc76182211cee03e41719035051a40ec2e7861331cd14c664982b31e9608642b690348537324c1598f4b0ffa3cfc29885390432000c14f425199260acc7a582930fae505c3fe823b1fbe3cfc29c829f0536002c10e82509e7f1ff4a0b8c930566476412b822100160b8c7e9829e99273d2c149838d071e0e4484b8f3f1ff20af46494f3fa12e3d2c8408ec300663cfc928508184ca4202928d0971e960e341c88ff9069a3ebcb928265203640d476185cd084a15b4a93973f2b3a1f7c1bb9706a12f3d2c1c6838f1f925bc466f9631055600cc783863305b65ba49285081ae8a3fe2837c031033a0292816c3771aa93f4e31c903a9edb0bcc7e44edd8d9a55ea76cc1f703f62c1234ac6010d2908963b485b5064a0874948822511a606fcb4a4e958b9e17c23d8c7b1026501de03b8f6c874b145c28c818880ef3b6403b902d18e2) (ReplayFast.packedGroup 6 0x1b7432a898f037634ac1be8897129e26cc4d188d5067237d238ac601205103460688655024e297cbe281270ec600ac0108027003206e4a7d8095017a269c4b78967122e1b840fe8523112a226446587a70e2a179c4bb81bb210e0a1c4a949a78ec607e4291889f105222643d388951196049c0dc80bd012a53ecbe289a703762b4c55389490dc2421c38a89e10bce0a1c57249a7b16e06ea068c0d10286269a52fd7c514be3c0605e81b880eb0ea41d6973700ea2b047688a20953f5ff444a49a783725f1415980bd134e297e27584f5153d269e1d383ab248a49349098ec1083a4922068c4a301a1263ec96953903f2253a068c7630a360ea41d583ad131e48d49198f01247248ec27c9951129e588426f81f902e2076c0ee87490dba1d2c25e845b134603444cf498f8ec6195428d83a70756263cca99245249a52dc4a789a703f21b8429188951196297c38a54b7875649341d392450ec619540f98523112e225446a88cb14be1c5439886e115a61acc19d896e94bf0acc20e8ec12425263e1d583ad2bba297c4c7946386fa06eaa11d93b12a5404e1be90968227190c0894ff988e211ec723c0db08b530fe3b296a894831b8c3708a40950b0e141c5993b13b129fe125826694f71dbc30f4a738bf617f4535cab331922762531c37d2cc6556cb3a4a5f86e206ea52dc3130325295e1fb94d4946b07c40bb81a8942b1b843b287188fff59ac82d430b83c21d7214fc69d0615044e089834d053e1ffca6849cbb08222c24e2c17f06c52396472841d282e648a203c2c92db1003e0078857080d264e105856d0b9a5a4c10c4961adde30fa496c4c50d092416c9d89c690b7173420e85ec86cf0a8418583090e920d9a30cc5fd0bf6272cc648a9a8c2363244f044cf83ee0cd4bfa43fd9da22b1a1e4ca311da22b2a112c9532d0a26fa0ddd93b005600842a380270aaa0e741d3854f00320ea41d68905138a0e2c30c8a8510b624b4539850b14ae089450a899303e606ec7fc94b72b9611847e8896108da02d452f8a6b14f61844276876d2ebe404cbcd94352b0a224c1e48a63028e216428b84bd08921a1c3a487550d360ff4452942314fe1b9426797510b5e4e5c2b5945a837724b45398a15132607ccc9d89c509ee14844498859146a29ac8498a5f03760ea442d80db0756116c2fa904b14f624b45398a15132607ccc9e8a5683771864542885b075224b45398a15132607cc27b852111262164c9d89c5146a29ac8498a5f01b60eac22d874b27de06ea51ac6191fa22a1250ad93b138a0e2c1d4885b142a297c8258a7b0bfa24b4539876d0756186454295ff14d608942308a5b09d2147c449850b01b6116c4f88a350dd22284ca58a7f0e96224250ac85b142a27c451a4a15b27627141d58619150a57fc535892d14e6216c0158021004e006450a996f1ff12856274978093e305fcc934225925a29cc42d8619150a0ea41d597d314be089452d89f1132657fcb518a6a93e3089452d892d14e60ea442d83ab2fa6297cc9d89c50c322a140f984f70a42224c42c9093327d08964968a7314ae0ea442d83ab2fa6297cc9d89c501a618042858619150a0e2c1d68fd112c227c4535899309da07cc290889310b21e4c2258147078e298c76884bd142a1a6c1128a7e93e30e9c059844092c318645428fd114d6216c0b881772d66264a496d96d0c322a1442d892d01fa533a496c619150a3f44535885b2bde296c4c984f10c322a1442d82051a2a18645428fd114d6216caf78a5b0eee119452f83f732e1216ec9d828d0c322a1401080190056009c42d8ff90eea24b47e8996d328629ac04a8a7303fa02f44c9817709da391c39187250de21a0451a837313e1216ecb684190c322a144968027003202fc39286550ce61a044b0885b14e52586a31896090b729fcca58619150a0eacaff8a6b03fa13a43b48523112e2354be086b28c3359a442d8a730c32264c2759946acd3216c539876332762714cb680952cd2230c49656698c3202c44c955bf87520eacc0848c3818e07f4b34485b8c32264c42d80bd32d9216e52d86191326216cadf8a7b0bce230aadfd94f12c3114c52f48c3b2da025430c89932f8a29ac277993b138a0eac9de83f714be114c2328a7b125a1d8446196c890b718644c997c514d6296c277937114f6179c9e64619874e0eac30c977314e6216c0f7892d08d65fc242dd93b138a0e2c42d8a7f32961d7cbd186192b965dcc53998e9115225840ba95beb1d314342888a6b1dd2297a4b0d8e903da2582c74d7a3075a0eac51a95dd14d605dc42d8a7f0ebe652cc9d89c507161864ae5850d115256fea5b87c531d256fc53158e987520eb47688a15029a2582bd1c3ab075a1b8cc7457738c32572c42d8a7f0ebe652cc9d89c507160eac1d6850b03e613e4291889311362294b6298e8ab9764ec4e283a9075617d42fe860114f65dcc52f485b8c3252dc2628a730ec6216c53584c114c664ec4e2838b2f4656fe0a78960a96f64ec4e283a90756031c069892d14be238e23097d290b7130453184c514e613e43b1993b138a0e2c1d483ab075a577451a84df2c4205d43a581dd08b6297c06994b712c118661d4885b11c656fc30c904b14f556fe53981f30ec6296c27d993b138a0eac1d68a5f0a46224c44a8859293e232c849962914d6577451a9251084a)) (q (ReplayFast.packedGroup 6 0xf344bd8ac71292053cb2643cd804200640368fef07561a2c5628a8d12020f3249cc385037524d6287850d1581243636e86e30dc22904bc68657151e24fc5688ad3144216bca1249058406228440f88b9036a05fc0dd839906e228dc526979f14911346010801900da3fbc288848112c62a5c54a8a8d12622a3c0a7875f0d1617ec06481f50dc22414452950110ee2184b4b84d1089124161c2838b120912062408901078e2434487c3a9075a45dc2659174921b2b444b7951915a524061d68ac7158a2b042d799392f5d12061d583cb078e2b1c56283cd8b5e46121e5c3a9075645c21d8c3a90756114c1d896b7123624c449c97c5078212fc49f8935079624ea1d8c4530ab200ac0108547004e15542a7801907520eac1d8894f12c625a425f97c5078225ac4b7896707970f1c1fb84ef27490ec6074845300420e741d3801907520eac1d6806d097e24044cf8aad121a2a2cca197c502862a6c55784ef230646548bb90d722d20fec1fc848108fe0f2c1e6803907625472480c3ab121e265cbe283c1151e2404543490f874e0ea41d5890f078e21d48b9916322e211a48bb841b154d243e25f83ab13465f141e08ac1153a24061fb84ef230521d606481f5029e5d84abf887482a7033401083a700320ea41d583ad12fe2bb44db97c502862b5c2538655097e2a64565815315d2114cb5b83c1157a01b455583c707ee45c20a9c68b0ece16bc35888db11b221dc45f9767157a6324a4689e4819b03440c780cd15c225fc57681ed02a606ec19c876b12022534b5b8ae9097e2a6456585af285124065558027003203a405f88e387563f4a0a9caed12fe04ccca18ae9129a0f240dd8339319a5fd2099c46b14ad0336068813302a625cc56e8aa3131e250c06689d911c62acc06986011201238e1d483ab11c503364c789430ebe07b4cb1890f073a0ea41d583ad319264ec559837d0672262c2888823104e207c41087bb0f9220744658f7d025204ac1448adb14e624040e380cd0f2e28b456795dd09be2914b1087492d8a076c25e868b1585295e1d383ab2fe128b627994d52cbe3da40d5498fb2c61c544808a7315b6263c559860113b264ec1be83392c8d263e22f95be93170ce4b4749018ebe07b4cb18a8507520eac1d68901159e588426f817103b61d2436e84bd30262b0a480c75f03da658c54283a9075a14343708177039e56cc4528a250d16657a38ac0c9018e29aa0a9c133074e0eac25f8153087e00ac010802700321c520a9c4bf00560084013801902a61c565538967153a57940dd4153812a12fc0108019016a01b4ca18fef328211740a9993b2a2a65620a9c37d02a61c5448095e512ee420448b490192924204572471592764204562415392d22ab4af28ab88267034409981bb06fa07c427d83a7075612fc0a9871523aa02540d5817102ee195cb108ac12bca2b4a38ad91f0375195e1d583ad32cd054e0dd8657293e20840a94657837613ec1d383ab1c8a02548ea415391f25a3a099c1bb06fa1d940f884fb12e62b7419c8397104e20843e488cb02662914ca6906f12860a2c56d4133874e0eac1d695dd159e3c64b2f40d182661c544c580d102a6195c0dd47af86ee543232bc4f90ec607cc2918895293e0e9c1d583ad2ed60ce456995dd149a624c2534153874e0eb49ca815287fb07cc291889f0a160ea41d694350712053c1fe8a2c82a713e43b181f30a462254a4f815282671c544c584f90ec607cc2918895293e224c43d80d1056625ec52b865712de1b840bb94d509aa054c4bd94630ec607ccbd0803100fa04ca32bc3a707560eb4aee895d094e0ddc0ba81270351054ec6c81ba8267240427c876303e6148c44a88cb031e0e74085819d0266263c38d94750f5a1ebc32b85cd10ca1f4c3c088af09121a240a983d1165e515252bc4f90ec607cc2918895293e0e9c1d583ad14ae245cca6809b12ba57744b781772f26129a52bc1f30752295c4b498c92096254c4b189770bfa5f8252bc4f90ec607cc29188951196527c449887b10b20eac1d68a5712de57744ae837724a25af4837842512ee58a41448952931703441d383ad131665244a7498b81a20e9c1d6898b329226ca4c5c98b0f76225cab5498b81a20e9c1d483ad13163b4419d994903f20e9c1d689a3029e4e540b4498b867607e41d383ad094e049c0a18169029a262a38ac97f07922bb40fc80d1074e0eb425381272ad6225c3dd833b02d10f261d483ad029e05341e440d181a22bb44bf86551bea236c19d87149beb226cab547158ed20ea41d686b31bea1a341e440d18caa1d8c0688715327640a4909894f13060ce435988db11365ffa909c3ab075a0df4bb584f9131e0ce436e86e109be25ba814c3ab075a26cc1be84f9131e1b7437084df15a51c5606887630caa146c1d583ad0e2a137cca981bb2f9a34ac44b8895113e23544658829205226cc569837d142940a6814894f13060ce4359502986fa23cc50a833912dd297e1d483ad137e3b444e949a78b62251a38ac6550a361b7438a962132a6263c4d39463129d269e32a86dd131e1d8c0fc8523112e2354a3189b313060cec359498387520eb4345868d32a91c563a586dd0e921d8c28583a907560eb40b881db03ba12f422d89a709f2253c4d989831346267c0fc838b029e1a2c38a49a787521d241d681db097a) (q (ReplayFast.packedGroup 6 0x143454283b10ab200ac30c89ff055a539452286e9052222a44069762819b25341d5846715660c9c0a68fd1159e143454280cd05122764069879302ee05e44d589f1148903361d8881f0b5229141e689ab0c3227fc0dd836d01990f360dd836f2fbd0f264b983a9075a3b445128327029a3f44567894303ea0f243db929c8793250c38a850d150a20143c983c9203205e414794e5148905162548145098d0cce1428952828b12a40a2833312aa1fc44a783cd10e2216403a802b0042009c1d38019075612044b3956f12c60eacad596b708ae25dc4b485fb2eb50f3603a8fd112de1a040158021004e0e9c00c83ad11261f0c1e68973094e049c240896709e21ddc39086f10376543c4ae43cd8ed225b21e4c9ab150a250c0bb87150f2505160a287bb10460f340dd876b1e75051603a81450d02053c1d383ad079a06ec9ca8f7c828b0ccc3f88019005605144c383c913fe5f0435543c980ea0e9c1d583ad0eee3f444fe84a70caa27cc1e489212d6e57bcc3d8a011fde27d423285af09e227dc1fb93ba879321d44fb98c908a626ec1e48a008fe30ccc03a861912aa5f040a780750c3212a435589ff299e27cc3f898c512425adc2328a0130ae27da3f8c9f30f6e1ef43df8871117e236c7eb845314021d9cc6a46ab829e0e9c1d6876903f24f0cb568655272918661d383ad0d026522199c07505660ccc30c89732f8206ec0ff93c30caa1c9232bc4a30371186630c8333095201d40158021004e0064240896712c6080c7e8896f074e0ea41d597bd0e4a128c0da81dd08b625a41e383f727064e9421393a68c330ccc159802b074e00641d68145129e129c32a86188903258c7e88021074e00641d495ef328601b47f784810cae3eea30cc68b0c31195e22e89688c330accbe081bb0ed6420a199c14f06661a2c0dd876b03ee03341cb8bb08b531dd4b0f439786661eec46a816905b21aca066c1f70ed60ccc1d383ad072e1aac411812711aa033435943c98ece4732066c655094d01d603a80cd141e2bb44bf8333079215642a38685074e0eb40dd876b03ee62742534133942e16bc514407582660e2c48280cd0ab2151c2aa854f2f8201d44bd84d10ebe571446985a912e612fc4b5850f0c322284b6286568c3317f4300897708a625a22d4c4d12b8a236c44d875f2f06253cbe2896f09d6147a03ac1bb0c32033448297c10ab2151c342837b2cea208c3dd80750b5226ca03ad675104623543b286592d0e01d230cc3a70ab2151c0668685075a006401586188e6301c47dd46578dc2195a099c90502664fa4c9d895306662782099c9050ab2151c0668685026625ec4f088e3327516a6be285a915a62b7427594b0826724142ac8547019a1a141d5875f0cb224241bd890d31921cc4345980b2d0e5e5448b88db11ba25a443b88292f325b1c415894f037e25cc05894cd02663f4c5ef47318ab2151c2aa854f00ea25ac25f977d12e501d61bd86590ebe0e9c1d483ab075a5e543f881f70d0e1cc44c196032f8a129c09386ab00ea051c27784bd30922a72486c75f12a65e54345868d14bd2426c9d89530cb21d7c1d483ab138e24244ec84bf13a6053cb4388db10ee1efcbb398c5139e23b448f4909b276254c28d84c70952573c52f4905819a25540dd80cd02fa0ce448489ff1bb22412484c0cd02fa0ce43af85590a8e1a1425f89f313f224243db87bf10e2236c7eb929108a62802484c3a7075a129c25f81270b4227e2482cd2b09d65dac4fe97c5130d238eb3a8823104e1eec44d87f1136616a4be28add1a3e2b4a3f8c02b074e00641d68619831e051425345a9874e0eb425384bf024e2b1c2d0c14f1ef913462ac85470aaa153c1d483ad0d161a344b58ed112b10fe6765905682a70a8417240d18c025e6a066c0d102a62b740668adb037625cc14583cd15c21d7c4a187152d510f3619c81ba819b184c06643b187520eb4345868d32c103360688153019a26ac0a18adb14e62b8456e875f150a0e9c1d483ad152216bcbe284a7098e2b3c32a8ed10a1a1b84893868d1449054e066815307620f347f784bf07f226cc4cb89af0b5e26bc1d383ab0266266c2f397c727bd0fe67f78205120a0e741d383a907560eb4be28143094e24e4099960f0caa29042688619152e24245468a8f150e13bc2f3924927be4eb49ce93d9277a16842d4870b08fe0fe4a994619926a18642f383a70fe24e7c9ce85af09de2b4a3f8c3a911c61fc230ccaa7153a18642d7868b224d238e1d584ef08362b4c2d793be8fe34f7c1f593ac89a304cc55280b111c50f360668153076200841d3801907520eac7f7806d097e24ec1e6894f132e246c4d789a310ea3eec2d7899f233a45ac8c2845d0836266a1e6c93b0042006403684bf019a054c1d88fef120a0e9c1d697c50286243449a84d1094e24e41e686550fe224fc4a6c1f7037524fe1d383a912c625dc4b4896f1f7616bcbd7845d224e13bc30c493b897e054c06683b1120a0e9c1d6897b136625240a181f50fe2129a482c7610ebe2b923f8d7c509a20ea41d5992903ba1fc42fa845b156e25a45568a8b157217f42d789cf28520ce4c9d47f1af8a243449c893509a219544828611079a449c4d380c712766324c9d89690fe22ab249dc9dd0b5e271a308c9491572031c3084905af8a2434c948171127224d448281b9012a) (ReplayFast.packedGroup 6 0x85437d836a837707c40f7892881a33cac1c940278ede3c92010d15107d6457200cc027098a00640dd802101a225cc0fb99632bc65fd210fc1fd2c3908363b696ae804315540dd4019843e0834240802703760e7400c85550c2100661d4904b051200640108555144900861d3821d00410e9e2aa89d8804315544ec80d1004e0ea41d68ab32a8e1fdc3dd88072d362b0c34d84bd12e6051c0fb816c8033008400c846f00e21aca1cec0d1004e0ea450b893120960a2454589c701a6180410e82750fee5294403881f2d36230454684c31521087e54a820d128e120451480d1004e25dc0a681bb09a207dc56d816d0986114c3db8ac5156e21c4a6f420d81d20084240801900de083450b8a290ab20a1c0dd89bf018e034401396a90eca28c433a833e841b08340dd80e9004e1864233420d80320084074806f0902153c11b8027074e0ea42a386d10db245f410f820d22f2440c11e90ea843f009c36c83a722d6440411e90e8841b0084240854f046e0fac886820d043e468c1d691970c6e0eac8c2856f004e1aa41ce85cd0fa6231c2e9919c8a8f006401080e900de1acc2a780d10a8e0e9c1d4913f22820fac42a914a8d67034401383a707523eec36c91448aab03448624481804e120419e83a9075a3b4436886d90aaa06ec00c802100e2034401386b313f2053cb9484c513fd1ace0dd81f701a20e9c1d486b310461eec0b6816b029e2a34c6e82db22f91ace0dd81f701a251ec1c986b308ce009a359c3a707521aaec6e82d722f9155624080270032008403886d90da20cf40dd80d1074e0ea44bb896312aa63741458287122e254c0fd888322fa1e9c16b88250725120624080d10042151c1d3854f00320ea454a80710b820cce199913e890306ec145802709020f2ca8a98c929da0ea41d68ed10aaa156606883a7075244fc35591408aab258c546814f0d651206a7683a9075a3b4406885590a8e15542a7814703c662ac359896b12d212044b146b383ee03441d383a9227e45040b687bd0f4e1aac54594cb12611aae1f591450c5a452a308c4c512851346068972889030f1c8a04333a2820fac8a540d183761aac2688313004e00842a383a70a9e00641d4807106520c744aa89590d3a120433d80d10b82184419986db1f7603dc9f740d18376134424089730ee207fc2aa854f0a8e15641d483ad063a2564768896b0d561accadf8969050e03444a946b3804e13440dd831d12b21a7419489550cf60c4c3bc862d0db51aae26889628c3324c40fd87710a4e560444c8a8b0f4e632444189c68c2313444b9891712ee63040fe876d2806254cc64958112d10cce268897312d225dc3b881ff0bf65d7c4498899294a22fc30f823f2a8e0cca2d4c7733045134619a81ba890313140134473910657a447b4467898a2a4222bd4091105114e1d483ab11d90ff61be950a879b076ca0843cb8d3a0c3a1e4c2652ce10ec690191ed271a10948ef42259e324dbc9b2841b26fd05162d895e6826707dcbfa40cd864251ea03ad16922ee0fac8ce40278376009c099894912f601d47e88ad3070a051411283b115ba1dc41e58ab901925a741e489e10f1203344d943cb804e0ec456e877112f604cc4a481f53192278429383c9804e04cc4a4897b03ea500a1d8c075028a58dc1124145804e25ec099894903ea0ec455c98c913c2051456e845315ca562c41387a9110505160998027076218440a243b1804e04cc4a480c90762051456e43b1804e04cc03a8fd115a6008400c83a9075612fc5638a9700da0f1c4879170828b0e14013897b00ea3f4456983a9075a1dc495193e32f823b4430c8ac7275226ca099c027028a04cc56e4225804e01d452694ef06da18640be4145804e01d47e88ad3074e0ea41d587772bde61ec23284bf154e2a5c55c8ac707ee0f1c9c183cb274a03ec21491e0826706ec3b897ff113e20a447c947a819b05dc27683fc80570cdcc4a402780ea05141d880cd07520eb41e48ed1026600ac013956b11321e9cb4283cd1246115cc648225110606ea22bc9230ed20e9c1d58473143a10fc06480952d310f367e89685144255ac44988590756119c2368a1d1436424c1428a5e804f01d47e883b1019a0ea41d683c91da204cc0158027122e13444ac89630b6a0c94bfc40278756119c23680270b6a0f32015c5470a9e170c22b40278ed200ac0108027003225bc4ac896912ce13a428f88971126235442c97852126508a22bc3b107520f241d68ed1019a00841d3801907521cc41e6c9632d0a285a099c1bb07520eb41e48ed1076203349f183a9075a3b443b483a72ffe225c46a83cd0caa129c093813312b225dcbc38962826707fc1d483ad1da21da4b568147029a12f4099868729d10f3635986b50d1a04ca1e4c4c70763051403a8fd100420e9c00c83ab097e2b041d896b708a601b4ca18aad153a0fdc8c19165084e461a1d8c14500ea12fc5468fd115822b147f785af076234541e48021074e00641d5806d2bde119407d8a9d155a0fdc9dd97ef27110f2603a84bf151a3fbc7e883ab120246121d8c021074e00641d482050a566572066c14500ea0ea41d683b115863b445128973064e0f24066995b15b629cc1e689ab08ae1efc46d85b10d6d115e4b981ed07520eb47688a25029a01d41d38169024e04b44ff8681094d0f365128fd1159e)))) (q (q (ReplayFast.packedGroup 6 0x99c04a90970f7e02540b881ab03da257a3dfc095212e085410992c7042e0d8c0ee83650e960d2c03685490f86529443d954729aa29741fa88fb083a503ca0692e88e63085c109821506ca0d8c3a4976488ef0854bfb826681b3085c10a873080db0364482806d14dd0c7e189839280db11dc06c806d063e24145588285128203240fd828715b2562c41387a901e111de48287bf01b201b418f8875148629bc1b8836f15be26a4142890108ed24160368285121224143b897ff113e20a410b821328f623041898335053e255a482c06d063e24a452e81fd01922414c9a8a76921301b418f89090f7e0364036831f03fe1dc4293889f105211e4309890d28f524264948a5d14fa1da4b188899117e555448449178b62187a486c21704260c4c19a8337063a2434487c29f12f124361438a2688ef0a1c23b4909850e29da482c28700d9240610982152f7a02f4cab47bf80da0a1c3df48f98d0e0c42479c7750c611efe0368285003e084c00b87bf00d660e23dfc7bf0db239da477c0c92d511ace4d4836f14851826494892506de246206cc06d0d66182406c8c2f0e86566a476c5b311c707dc19a80268fe316cc013471783f65fd2304c4c500da1acc30485490aa2170400b801f00de0c7c10990df06260d2415987f1151224bc549871714a51fc603686b30c1215242a887f10b82005c00f806f11c616d42d98ae291c710642a4821521ea3b048b5940d085e127ca5d91a491b70cdc2d880268fe301b43f886b290eb085c10a836306ca07743a58c2e8fe318242a485510c321efe2a382131409182610982150c121df4234828303aa14b2359c06d050e1aca3c4c2130e2b614c85346b3850a0c7c79f80952fee236c38a86b3128a2ad453b8a4715ce03247544715863e11d4a6746b3afee085c38a86b32fee1e24101831f036a0774617874308ea14b23c4c3130406144c18f83910a9215440d68cdd0f12186410999588f13252c55d8a830e2f03243b796a88e2b085c38a87170f124c743dcc4c506911e262ad854912591c5e4f68a0b06e227a238ac01f0426005c3df86c98a92154430cc4c50b7d184619a96a8863f03943078c2e80db3cfc30889e3138601b44c09057104e1ea418f828b123a0df430c89d703e20254bfb909713aa3ba4b2e89cc8c230c7c30c89d70efa01b44c089c3042e084c10a86111382099c1b78175012a0a2cbfb84690a5a58fc392895103a61fc419a87b9062205344de461980da260418f89c3042a1dc430c89e30c221dd44e08267012a60bc27687230dde275230cc9c30ee201b44c0837d09f218644e0828913aa0fe484b4619938601b44c08f3f012a60ba2acc12d02d501b62a48017063e18644eb83c100da4dc41e18557004a094420989c90ab2007c109862d075a617c210842722c91866036831f10aa272427a84e913c658b44ea45a1904e226cb4e455985160c7a036c8db13820c7c145806d12390c86316983880db03a410b801f042a005c036912322b60d3489a431f8ab20c844e189e30b4226041be831f1372238c413881f0f92203c38a89d50512270482d86c9024e0b1c30c4715938605dc2798a6312a10c7e4f189c30b4226041be81f10642085c18f88f3104e1f2417681270d92270414489d509e628d2364c9c306fa07c40ba81a507f3025479f431f9386085c109831312a20ce418f83f913bd168619082170b420c4c38a8329138516864f189db0b4226e44e188db13820dc47db878911b6270437189c306e21dbc41388211136232c38b871b0cb2277c26289d709d613d44ea89c903025accb4e891c8b431b24190c9c30ab2278c190837d06e2260446d89c08643276c2ac85a113c619544e1876f0642260446d89c10f121b8c38b88ef10523edc10b83130d67050c17243f9853e26f2190c55913c619544e1832113aa1acc43a43219386276c2ac85a113c619543b7828913821b8c19083f88d6723bc414905686430a244e086e3138607c43b7838509f213ec4eb89c91dd219ec4e689df0a2217ec35989bd0d1a0c84450881f11e51ace4e18385042e084cace89d10d16228440f898b12a116862ad85490d0a1684359487589e628522d0c9c313c626e41bd85490ab61a1432a82170052084c43a898111b6270437188e3104620843dd88071196536427a89c9017a254419588ed137a567414f869d13a24a642d081271fa923b64e189510656582426089d091c7270cb3a895091b7085c10a89c490eb270cb0a89e28ab321d44ed89c3042e0854a84828d0ab2099a454c4f72a1521d6409828c90ab02f479f4813842a203605882668fe304b434089b88f7f01acc1e4789842a179c13380bd13911cc6892834d226d1c5617389b88df307d40b246c9842e1af60a182ec8d6713144eb4619842e48a4947428983160a22308c217042a54222acc76f0c26025405a8285139226044e0855906de05d4a20861109f6278a308c20504261ddc29684c501f61714c1e45599392275c4c089c109ee60ba2aac76b2d51153e0f6905b09f2204c44d961688970f1c42c887108961cdca664547802e007c036445788ae5a82268c5fb004d120635e86c90eb9119e04595d488a737ac62c84f31bc10eb60378041007a47521d5c37b18d90ea600c86f50df2638a1d3c37719e10e768e79373033e48da1b5c1f303e207bc5a34289842e) (q (ReplayFast.packedGroup 6 0x296430c828b14ee179c13380f92321186652c8a8300da09a410a828d08ee410c9b88a6f0ec62214431447784264bb4944823d26ea455c8199377083a4d7a237c389028a00a4237806d04d20a3410a82670162410c23b861920862aa451c8aa1133213e41444619a6ee10948e780f922ad11be1c480290516085413397f726e218621c4c89b0c5a23040a285490426005c461846f0a8e0f0c1c4985f155210742109168918700a430c4731820260f230cc2150516099c04a97f70c322b7c39888f91185186604a806d0eca186446188f909ea428c49948c39186542a460c025042a005c541889b0712099c7a88a6f0ec622143f5489b80da09a410a880d851a175607e82668713084c237854710190516014806d04d2084c0a283890baa2a0c4c88813051a151c9b8880d8c5a65622eac5d52086204c0368269004a155c1468855101a0944209480d8a8e4dc4316821321da441411e91848bab17540368269042626d4406828d0a8e226a406c28b15ce1dbca7d897d024e0cd47ef45d591820854406828b0ba91b2614586c891831d940368269051a230448c80c703f65ad44138f3f0f52025407548c18a8e084c44dd3710c5a60f21c4c0290712226c4608adf06e2290a460c89b208601b413488c111f20a340589927030224041b8836d302a282a480ca4f09d628fa47cc771208601b4145885511f213d44a580c70c2225f247ccaa906e228e2460c89b042a2304145826711871dc40ff806d012a230c1b88a091249230e0368a091295230644d806d04d20a3482180b110ea2304527837b302a27a2460c37115aa1dc40ff86e92b8221ec44985229137410c5418a3314de0dd43b1888513da1facc0a48758302649a1c4c14507122a0c4c88a6f10ea221627a885514b121d65418763042a218e13387eb80da025405888c312510e260a280290712293c4da8adf2b0e207c10a97230ee2142c036838b042e084c10a873127e646dc8dd91bd043a09ac1aa8a2f11f22282398c77100da02c4851894a8713051401487650e62209c3d483891e7e02543f580bd0162218c30cc06d0c32290a431c06d03fe13d468889328fd70254036898d135213d44cc80b51d5e24623e6c335063a255a398c3992b0e25c21c4c145005201b410a8267012a542c52189a9016218620a2c029031e410c0a283890e6205d451995c314851cc6014818f208605141c48731104e415c53787bf0ec607cc27c95748f97195410b8127058e0bb44f647bf842a1efc5374731913600a40c79043028a0e24398966114dd1cc63e482150e62290c3dfd72326b91cc60368215051213e427d8aa104ce025405a86199d5e25021c4c029031e410c1c485d588ee16960368269042a5d1c13344778a92084c2a8821508ee099c07c861930790e260c79043063f084cb5b8547307a15242a884c50b850a263b28175042a0a220a2c029031e410c01285571506293c0a283892a162b7c18f846908c611bc2a3841322a90e260a29372863f05d4541821515ce1dbc144d723288105160ba8a8303e20a2451781452b322b7a0a2ca8303e2063c18f8abb028a119422e8476828b0e3c5418217003e15241098551002e05140e9820506220c2403587490f9a60f218fc1f100da034c300838b042e084cb148bfd10c6051c414831f06110a6623498a8828b085c109959d159201b413485510a5a1d043bd877d2f2e2bac57383130d160512144ca8303e201b4109821d063a4bac1c98823103e201ca52969b2a8e2b2455d829915aa102455484f705110a662768289897e2b7a014c06d042e0854144836506c61cc436e873f02e207440bf8029150628bc56a89b5063a07c410e83890b4a0a6426b45a590fe221440388292d3651ec1cd8ac915be1dac2618aea871301b40148731145e087410b821506c605fc4da828915aa07441b2873f0426099c14c926b0b4a085c10a836302fe0d2c10992cf0ada01b413480250426005ca6885d5282e22b42f587eb0c2610641468f5101f2441a14cc06d04d213b42788adf155214b4acd8469051900a610b821506c605fc0e8817106ca1cfc398806d0f7e240410e838913220c7479f87cb042e08541b1817f13220dec4c28289053226942ad802904261c4c43a84cb09264bfa14cc2170426085496e92cf24d64b942d285cf01061c3c14c930305c6486a3e5c01900da0a244d2821d0ab615242ab8551118262cc21887ca9183084c97c871325ed1f2e29689a909d62304b4695a28c8700d4b76438980da085c10a836302fe1efc3988901043a0a241be8a6709e60e242d2c21326010e26144837d14ce13cc1bf8731042e08541b1817f1202099c2d2838903760a2c05a8a770bce29622d2c213042a4b3a1c4c21324d6173c10a8267012a085c109856d25ba0a24533850d042e08541b1817106ca1b741a5806d0c86135444287cb034e0a6401b8109019608641c485a48c87190cb7987d89203284c1be89888f7f01b4480821d0f7d240610b821506c605fc39882891426287c48089888f7f084c39887bf05660c5c19f92e092035c8c84b47bf8512085c10a836302fe084c3df8991134a1d9418e83951046201cb4d89a125de21d627584bf13511efe10992f30426499c3df84fb0e1a3b0497a849f25d11efe1448217042a0d8c133809502e21efc53387652c5d1efe10b821506c6) (ReplayFast.packedGroup 6 0x5c603680c70052279c33a85551455051606580d9043e0db41048007005200942ab824d0406533c23184132bfe05140b88179036a050c4fd424d80521dd4a49814502f22b3210fc855000d051610b82132b3a05140fd821504ce025403680c700520e2c10b82132c7e5e9cb2642098032036401480cb0eea001c036855b0a92155c2a8892910aa524cc598933127a082412694531282533c231821f126e0d341fb981a849b0cd4489421f842e18b410f893707ee4cac11e9276843f007c109801708c6250403784e914b6437a104c933042e1524109801704120d3496f92d9083a0f0c96b4209926615241098215002e4b2c968841d07864b2206cc217042a00a4a8480d9149624940658a3301d701b40148775000e085c10a950910aa0a64a498a390f421e9c51f8859104a03aca3d8a4304a2424c51d40eb842e084c189831d053e284206cc217042a00a4a84895b042e0854014950901b21dac51940d98412085c10a80292a12249406c80eb1421082610b82150052542419c8a3281d7085c10a80292a12084cace8a3d0d16053c00380eb13d228ccc0486550d7903ae0fa8217042a00a4a84839710460e6c51940d98d520c9c178806d003e084c00b806b043a0d1c87e40cd8eda087a003c06d04d2033400386c904260364c37983c81b3082410b821500525424075898d051626b4c3789950b660362104c06d04d20336066828c81d703ac06580cd01d7001c102802901d603f468a40eb800e1b2410280290eee084c2968731040a084c29681010f12068cc2a40cd8052001c3bb8551042a099cbfb84690e461c943a58edd0c61032e03682690519001e06580071322085c10a80292a1228cc1b9989713d9032e10a8267042e08540149509000e1acc06580eb06de0de44f482090c120c7c06686751495082610b82150052542405a8a3909ee06ee18e819281d7085c10a80292a12001c06580eb131a0d340dd806d042e084c07e821d25b506ee0038217042a00a4a84898d06da261435980cb0c120c7c06686751361032e06585bf1425033eb1f97a88197032c2df8988819708540148007042e54241b785bf1421001e10b8215005254242df83f9000e28444c48a130ee2032c3ba8267012a60bc27687230dde287a065ca131152169450c400787f21e1c0758217042a00a4a848007131a06ec519806d043a085c10a80292a1201b4ac388a9110a209c51c81c7018e033c06587c90c3106ee10b8215005254244c683f901d601b4109872d0bfa18041358a4714760a2c519826703760254bfb882708321f2447d8e9b25d6102451f400787f21e1c28580eb00521bfc036838b042e08241098215049e1f2c96a926706a60a5c148824d0bfa17fc13683552b0e209c0e7814d12ea0a2c13392f32fee15b420c85f128b622d400396d686ab084c93380290dfe082448392f306aa218a126c21704261f2c96a829101d60d4c036824f07f21e1c285838b049a1a4c13a87fb039e05344af4693842601b407580d324ce00a437f8025042a099c979856d06aa17c445688b510721f84b8e96d925d64ba4c9880f921fd0d5610a8267004a084c00b88c0849b085c10987cb25aa0a5c075835506a601b4126824f07f2142c1c58025042a005c3b89587110a209c40f80c7019e1f24450869304ce4bcc44d88c188323d44976489b8426499c2b683f90f0e03ac01486ff0412516c481861912152216ac394a704e9218e2b6945a8f970874036478783fe07cc4c843f98b7e288c03683f90f0e007c1098017043a58d487f478780da084c10e91b68c33084c933821725aa00a437f8209042a106413392f3012a02d42e7856d034a23fc2f88109006e22bc3c345bf805201b413482170aa258fc3929797086f1a04b8840eb80da09a40128215002e03ac53785bf00da085400b828b1252099c04a97f72eaa2974303845f3136447a075c0eb042e0854014950900da10dc1b789a903fe1dc430c828b0c12099c04a97f72eaa267422f806d018e084c10a80ef24de4b343d3823b0f7f20941cd461980da09a40128215002e16fe14685a504ce3d4407c911e886f08549368217260a084c963806d04d215242a88437051a08ec11e9117260e4c2c07c85bf292e46ec354930d0066151e16296dc886f0a2c10a801f002e01bc88b40eb842e085401495091486085c10a80292a12263421b8a33042e0854014950900da2494063898d03e6099c04a80eb04de087450895d1042e084ca3d903506260a7c52540eb80da249406380eb0ff510de10b821500525424519806d0516291c21b85a5147110de2fe81f309ee52fcad48193112608fc501438989e6598a18fc8270f520a660368289842a5c8c84341bbab0e5ad44a041458a1e143455f402980520e2414585a480530e24014806d042a21548218267012a05144c889b512321d9485140eb8f5203aa0a2c06d028a252c0638029150606ec1c48855042a099c04a904301d61e9c412906b12f90516014838910aa410c0a283f5051201b449480c7146605d40dd8269042a099c04a80eb0f421e8c407949f20b606943df87cb0a8e0a6421b849f22c10a260dd802900da09a4146838910aa085413380952086415c41387a9051234444924289a0ae209c3d481bb00da0a2418f84f91a222502237c62d0a8e60f21c4c145005208541c4846f1506))) (q (ReplayFast.packedGroup 6 0x1460268fa3047a01347d180510dd2103c087891b03363dec2c0882f1e9e0e7c0bc841904ca3cf4a718f76905f18cc31b882f1ecd16063888f48881f3d3c7bd81790832049c253840f2e3620dc7a087b50b022272374c179086a3d82028c1d903c21ba44738eb300a2067c09381b31ef605e43a687450a2a3d8424a842f125e1c747bb870d1905239e11e804c8dd3013411e8f7b1e9e3acc028812711ce129cb8d8f408a7b2c6c58b84eb163114264858c5e881f159401c944e879350f401c8ef4862b14f477642098db20d220e7c70d0e2240420bcd6eb02f2103c0ec81e10a2a249470281b5024e1b540fc814f039e05a43dd8897041224b20e7c515081e05e436a893112420cac4964179881e1d3428981d903c205e46b496eb12520f240db4179881e144c4988d03039e05e45b141cf8a26145470386e90a3237dc28b8dff03ca1d4c14582851c1632ec6ca85fb01a60db43b78329062a3edc6a1881f294a203c13a964328f105e620785130a3237dc06485151c0e05e41c389311a06145c6ff85091b2a0db40fd83290726209c0e7814f17e524c60ec81e12c0a59dc494492f9eb6132c7b3492d9b2613ac6cd46d58daa2fc2494c40f0a2614544928e0f1c0e13cc6334925924631b42758c64924713b427c8e089243103c2898515123f2414684491da11e0b6c7b348a38eae3ccc77682c51df51d5e4518fd905863dea207c5150a321d5c2078923123a247c8318c711241248e21085190a2a1d5c207891f083640e4638891c9237158c2b38f7a8eaf1d5c3a6891b0bc2099448e4921884e108480f491fa0f21084829491d923a3b8c2119062923b10b42108ecc9237150c28a8519295a1044791891b207210b4763491b884e10a4771491989ea064a489c2412e150c2e7c8830a921f0a4c806823d1e8d24363b195f4921754ec620478d8f1a2e141b88b869213485416d92268cf300f4668466b8cf219ac2ae49078c7215a438785cf0cc6231ca0b87fd1e211e2e2b784270e1a1e2c1dd49059a02340c2778d12920713d4a85490185b6487247fc7610bce5b221c4c177071123e60f784fb329923de7d588392825230e2fe8026910b060444248c180ca3f3a45dc09b292922a60c586fb2f15226e27a94be910b0804a9a4863882a176c391485d8436539c2c8812e90ab4a3c16392749027038c016480b815e51aa404d60d2836166a3fcc17703e6281a3f5c2872e490f56b8983d48f9b1e1c1b0818c8f971d443a186da8c3b13d430e46678b2217022c9c5933159006600c866681e700640794669803219a23c4c01931e91e1e00c991a830b00640c247318032593a396c01931211c9e00c98d081bb006406e46c98032578235ec0191e091ace00c96908d270064b1c465b803233ba30cc0192a09182600c87268bff0064a5c45bf8032526a2d2c019280d056600c8158805b0064016455d803215722adc70d0bdd155ea15870d0f361e7c45b88b50aa3198c23bc53928c1027603d809c88df00dcb6f43f99dde3d5c2e943ad806e151a1cbc3c72a410d5611e93d086a716c48ec434fa1f6438218fc1f730d90c2e1498f6f047e3d0a14cc1df061503ae0f980ea852f07ec1cd42918eca5c9a144c5fd14f509b63b3929084d707e4ab2425183fe51fa10fc0c931b508562ba924a80d71dac0354211867a5d22104c7712ffd05c60ff8ed882ab022cc98414988c66382077c771311d03ae3b18c9a819707ccafd406d84220522035c3390cb500a61b6980e804b1dacbc240078032001c0658029043e05c42ad85510a92155c3ba949331660a2c035801f0426055423b862d075a60f2003c02901961dd4a49821504ce0254145806b04a2082427480072a1624a2003c4e9042a032c13380eb00d6001c03682170426031c0fe950b004a5674077821d14250826035821f01960a2c10a8267012a01b4499820914b109460368a67127a08263b890a282e3032c014828b00d6001c1098aa108de533a0aac06b26de152400b83c31e31032e0038813019505169f9831081d7085c10a80292a120514492806b02aa28cc0fd829901d61e9c5258825066e5f7a0aac215042e00a4a848f3f012a01b40a28925018e01ac52396c1146505160038215028a02cc1334145842e085401495091472001c1008557016210640dc81b727e222ec8ea40d981626052067c0db281d01ae003881300d500960bc802514c229bc285806d0716257c0a7952c804b00a4003806d004a155c1e094cf08c629642098a5d14a657fc533909310ba21cc26284bf14fa257cbb38a6080d7082406c802901961dd4003806d042a0514067806b1426087442a826729262964533850d02f2055453080ef14de130c1a340ef812a01b406381fd09d203bc3f587a10e5a529447b415580da08740b880c7000e00a41c581552d36202c40481cf0ff207f4c6b8a6f14ba093e23194ce80d7085c109959d028a2984287817100da082406380d90716007c00b895f00d607d40a795f9042e08541a8834f2225033e0a2817100da0364014824f043a033a127c21704260854962834d25a505c64af8313042e084c191833b14260a7c53e4145842e084c0a28313066a0cdc48787cc828b0824036814528f6209c3d48288828b03641b6820900da08540a28171043a099c04a9087049b07ec3d087a7294a209447b872d0735) (q (ReplayFast.packedGroup 6 0x309a273c4f909d6315a0c3c1870307060c01643efa4fa25846658ce507de339a037c577324240cc02084e7085e118422d80e300dd0fbe1e395db108a0fba3dac85f2cc11e2e0ab8124849b0c7410e824c8ebb07e4b20475b8ed207f4b8346f7a43e215490444e7a84e626a206c40d0dee139c22d4757acbe5684aa047538aee170a3a6c5732eb11d16031805f03d11c1e0ee94ab27e2182c22c46538246194c77c46e98062067ca1c46c381fe07a235dc2c728891a4601f864a8d1f023c0f446798b620cec35a466383e20cacb324661819217ecaa1465b85b65842006c00d1181193e00686788b2700342c94481801a1202326c00d24c5192e00694208c8b003494b463f801a507208dc00d023514c600685308c6700347c24609801a5eb22ffc00d0c95162600686448b030034c57457f801a639228cc00d1f7d044600681108a2f00343264515801a59ca289c00d0cb512ce006952a88db003447e440f801a539a1fcc00d0c110f9600686c2879f00342ff43c9801a1aea1dac00d28ed04560068114876700343ae41e9801a07a21d2c00d035a508218ac00d11820f92005c00b0006028214ed6811249079619c90c483c311fc34784b283b3016cadb4137843a04da097d6f51a91043ea9380332de903862a685450b8101de13b8266809b0044b00400d80ee144c0708753001a1d1402686db1c990136070810f009a08fc097417999d233ac2758cf0821f144c28b84c701c200343a287530db604bc7a288e701c3043c750817903ca127c0878ea701c207640bc86370a26079428b810f098e1aa4741971f18de399c1fc8e5082f3079408784951d19043e0f2849502f23d9c0bc80e1053a0764087417982f207941df8e4b074a00340f08fe304763e3a0f0c17903ca0efc7258315076603840f0829c876700340f284951fd608ec7cc431582f207941df8e4b093e16220f0c1d903ca127c3a2874d0e3a05e4006841903c23fdc8328d0b059e31bc2e7959f1dcd078608585130a3218dc16d881528b2063c46388a710ca64cc24484ed0b0107660f2849f0e8a1d3438e84a1074a003428b85150a32132c70f8de51c560f1c7f190511e1e0b4c31b863f10da5162087c1e5093e1d143a6871d01c2079425083a503b207847aa8f5b18de06cc18a810f114d0a7607081e509423cbc1d2904f093e1d143a6871d02f23c04453810f03424042070c1e5093e03820f2c29d09460ecc81e8ec9053a0ed401f83c9001a0ecc24c90271fc2128c81e8f4f05a218dc2898517098e1aa42b88661118e1ff40f28447031e232445788cd111a05e420c85050996407cb8f8fb31d2a40e21e4c513053a145c26386a909460ecc81e8499204e18dc1598f4f0ae2198446488af1ffa1ba481c41e59fc207943a9830d1f9655141e78fc8876b39ec1d9c3b5076639821dac17900e602d41e443b382f210641d9829d094608ec1da82d11d810f260808440876b3a9c7298fac87670a74251800d1fee0ecc7a282d71fb90ece14e800d1cde128c0068ff70ade12647f5863702f2144c28b84c70d5219844668835323201cc05a8ebc853b00341d984a72e36103c1da846d00721d5c14e8ff71f8618e43c58ff2853b11b401c81e5001a1d4cb8d830d2a8a05e420c83c91fb23eb4179829d289e15cc7bd429d8212145c28a882d0ffa0a74319987709250f26b8d81790832145c28a856f287a20cc45b83c9020e124c2a686330a8a1a421e4c17908320f24a1e88370f6a00e409a81a11f8d0f26a1e882d0ffa04241e4446d83ca00343a9971b061a55140bc84191dfe3ccc77d8ef30ade0aec179846d2eb23bb2236c6390a2e145441688330ffa22dc63b8661020e1aa4ba68492876b103c00683b3094e5c6c0bc8419076a11b477f8f331df615bc31c82bb289e20cc45b857f0cc511b60068e6f2e3611b416982b91fb111b6b8d846d021239aa236c179083239ac23687fd07923a9a236c179083220b4a1e8ea6879318e4a22856f287a0f2441983272d9d103e0f2800d0ea60ecc253971b061a39ec0068fe12a8a3e3411d8f4e876b39ec01c8e5887671b3473441cf851601ca0cdc32f06522f32087c5170a32193c63d40e1839e1c1a028d735082d003602881790a26145c0ec81e10a2a1d6c207804d001a38e402d80731ca6131c03898771cca043c25384412be2124c23e846d0a9a228c11b833d076a067c61485b3183d0036028840f009a1d6c0708495033605e47538e8d0ac618dc1d98e511d0e10bc750800d1d050ece0bc84351d0d0386028821b081e0134070875b10ba39ec2b28ea70766049c44e84a72e3639aa1d9c0510eb6103c026821b01c2217473d8ea702f210642b283b3106622dc08784991cc23a34c1f8e74913b05e420c83b3106622dc41b87b5058e18e444e8663031e1bfc453485d87d639ea3adc21b0eb61d343a2885d1dba04ba028c5130a2e014436884c68dd305e420c8713283e3a54374491d85060a32453c5130a2a114c45384ed09d6317a48dc6d9068d228e28a851711463a3c48e8f1c921710140059932905f15c416298428dd3407cb8f8fb28b1316242508f2e8b130e8410587450e9a1c7428b85150a3215b425084951e663bcc78e870d0b1218dc3748c751c551ba678e81790832132c78a971f1dee173ca2d4581878e3892028c051081f144c28b86d9098d) (ReplayFast.packedGroup 6 0x1aca523cca7043a34b2522c33b1695290e16a82d72461250620c894091831fb474745e1800e17823f4c8c12d751efe3f487be944b51b45124a41ab2226ea519c1752cc528c65188a3306f60df46134a3f947e2f5c1978cea947f0ca419a8bac8c530cd45d246238c4618a414c4803a0ce200c7e44a3d9b3613e46214a3b861a5e242d24a39979a04b46204a37866e0cd45cd4997932e0cd419d8db6946733ac1bf8c48946332246dc83791a3928be3b48dbe8d935e243644a2da69e4cf4213934a945710749a34a29823e07a2507c3350f1a283a50aca152fb90a961528364944f3da4b1d9454944b2f3c18e8bb894471de436d4a21a27e10ac8a6497f884a4d1a30cc61912fd2856bec8a148ba317445ee4a0f866a283c5e54a1f943e288467583731ab52886785837919b5287e6248f0b187125fe4bf8dc694275fb40be497192e20bb21d3c3a719a900a601496e88d2b0dbc6b3461994264a8c34a45e18c321782087c425021d28760fc8bce9437001c39686cf28cd286650c90b3083a42f250cc42b083e461a50bc08f04c528566aa8c4306ee366a509d7d90d2b34b46538d911afe1a546c74a11983e33841be8cfa941f0dbc4c24a0b89ea13dc6274a098ec62a7c2914a03851e416a34fc69f076503ae1bb80ea9403637435282d5128527fe048841093fb1d14a4740af8e1e464a054c0a9015e00b24fdc4c713f3126476849f7a27a1c3c8a749f5829a343a4f9c1f1073527c6340946693db0ca419b817c93d31bc4a3349e7866a43124f2c14f1a0d27860a789e093c70d7c31949e182da112c3db49dfa1ce57ac8a849dda1ce08ec87f49dba27a27668ae89d78482439a4e1c9c324fe499c11f928c9387270c120823b25e10e563b5839493ab0a4c736823b1cb9274e2b5987d0bd9274626386a72ef504be019812e939f5a9c10c466b8c06181433587ca93975ed44e549cd843608cc207c293081d272eae3861893933fb4b0696a507c1264e1d18992938f1cfc3a58630933f267c5e6833717d1114e22984e718be13b46f249c3a5c208f499a49c1830a13824dfc35f023e0ac24dec4a3044126ee1c785a5005a07a408f83108d270bb4a8d82b08ba30c8c69c45199b1a368c69c8dab0d2a32c2059c0b30402528cc0f8055020a146434945b78aca17442db492f896624ba4dcc21d2a8d26962b289a4936b406c4da832906622f6a4dac9b502f926de0209906936b0cec19b8ba293673ebc8d849b1871a07a23c5c2a30f1526be00380190e3d26b63ba86310e961c8a4d5c741200526a618795df0621269e2d28346934b50142db49a3887a0f0a219c4332df1268619d83351899267e19d83351b15267620991e493370e3c2ae86a10a2e5e5a4cccd030326338a4cbd86517ad265633d83e8932326448e544bb801a12ec0f4494b8692252a4c8c42527d9263e2cd83e11fda5a924c5c233131608c24c6c3e107c6262e2a097209313128417749879b8e373462884f91b8e542c6bf49858f1a2e524c1c0690e6126062c4851705d925fe6a18dff19761a546fb497d97d62f345c4901317c524ce6bf90c51b8d230649988c105a2496a4bdc6a1062117fe2c485fe8bc317842ae49798ece1ada4bbc7690ebe38fa4bac56f0ae6607496146a38116116a349c0d50d25133626684f909d631fa1dac38d07660ed4351497389f2600a4b8d6fd094d25be37d961a92d7510c0cc49698e8a08c24b3c6a107650b1e9429273058e481a4b1d0b1215d16a634e833d0b51257e3b9857e92bb13e4a924125824a00b2351c6f50ab91a7e34f86a30ab9256e27c8c2092b307e457c45ff8bfe129a4abd1c9238610848e346a5a1b243341f590ce8d431a94350855c92ab176c1d94953aa4655a2365c18b03d11afe35f86cb076525468f191d707d647c24a7c6c50dae0eca4a6c08d01cd252eb7b84c692934d7c9ba83eb26d1251e8d1916d07d645ea4a2d11922360fac89249438042454a4a0c5f323c924fe34e86da927b1664cb4493b8982066249cc1dd126f07540da49358e921cfc36d49339182483a498d84d069124be0b081e892534ce416d922a8c7f18fc9bc44bb89760f8a492c2d3251d248608c802c9217242c8da85612365242e2b3856d23fd23f68d8926f00625cb2473c5bf0e3912f63d687de82b3056425e48c98f0e137a3d6c0310f661e74a9e45a78b4e1eb2460c2cf05a64aca453c7130e224f52451c6cf0b860d241a3858d30c12216a32855a908b5aacb9247538216067401896d101451bce1ad82668c7f0b6c91b43ef8a2e0ab200fc073051601cc07f967f003e12cc2bb85c10a96553c07c801b20665c3c20b843c803f127c250801e80b332ac6ce905f1a65007e0ef857700b2007c3a4858d0c7e1d4a02cc6252f39007e0ef801f0e7e18ac31f85c4803f01cc07c967f2a9e016c02c801d003e522c819857700820ebcc3d8495097a131c36c946f07de077c1d9801b087a176c20b43ef83be0eccc3d859f110a1bcc3c394730dde16e415882eb263a0a14422839d07de5afa44ec7130bdd21b624f82ee90bf61c41cd424d849a087a42ec5690e1a272c2ad436186c2098a42ac5690e1a156c7ab866487530e341d483b2821f01f408747d5a9021884747453f8ad217341d184cb0c6e1f5429f885110d6242a3d8c0310f623da2422cc1d183230a46118c1327ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x438a544d13b056e43e209cc13907f126160a1830705c91786003838d076a1d242f0851706c91e363c6898517ba0dbc5e5429b987a0a6a0c6c01d0319174654485d094fb177437e45978b36165a34bc7490d2e178252fc45901c656da2cbd6f707c23fb42cb830e81cb183c0728282949b42a485547458c5a47920c6c01b031a1d12332d7972831197e5f385b117d114ce33285330cbd290616b9330862f0c5c5208ba3063a2e7a520c3350646332a4f1c157079526063a295b6929356dc00e9022928313cc5b949298c5a503a3ecc5b322951d4e8a4870d22991bce494927e8d7b29849ab46a1823a0aba348c7ed291119be61d8ac10b620a6a2e4d8191b35124e66d83711a3911561b6837b1add0a6e5598d5f06ee36fa130c6911b1a0dfc620402f80e60404017838f068e1b641498f5d047a41c2017d54f005d033e2f98266805f01cc07f80f501f20a1422a83470692172416f8683005e26dc02096fb1c96099c55f843c805f11541a485c90d021a0c33782df1af60acc1a380730516171414280f901d256f4c37981504ce1104017959d04c25c9406791e50b8a29842498abd2ede125c76091ad248e1d4c9cb4261ab3a22a413084150aba1a8406796a50b3a076c14d44939b9a372c5ef8d7f1b8624f4526402f80e60a2c2e2867101f2099c1a486810d0619bc16f82b3068e0a1407a80e930ee56f4c378e4b2c1a56ec0178f390d7a152c537894104c629841a588a9157a1bcc249893d2ede3b0453e87d9272d24f66e68d7f06fa31423e6cd8b0b6236222e4c45506920d1c03980ff01ea56f4c3785c9007e0b747298a412b3a1d04c3d84c68b9311541a485c905d91a4e9cd8ec12575172622a8349068e5dc4039828501f256f42e482672e4a098c2a1843d2df5172622a834706920bfc03980ff2ee20acc14585c5050a03e407495bd04ce5c94be582632fe247942e485dd14c20ecc55e8693302a34549e586f30e261c7e6b78d9b06de31b2379d39f1d824b02349c77f27a247c495786ff2b3d115636884548d230dec1bc8c5e89b32ac41f3445580e60a1407f80f501f261dcade986f08aa0cfc34e84d9007e1a4472985a50a2a2904157974304cd1366039828501f256f436b869300e6115419f869d050a03fc07a80f930ee56f4c3784d9008238e40168a4109661bccc3a89e28d9736f42758dae8a8f36346c384eb1b09136636b807308aa0cfc34e828501fe03d407c98772b7a0c4c38f84d90a8e099cbe582630bba253a2a3c073098a03e42209437324a3e7c55c44d985fa151c36584d88e3f0cfc039828501f261dcade8a9915561364ac88071127a0c440ed880a8d27099c38f85dd1529151e17e81e90de6063226cd8750c6511560398285067a5b2c15986a901fe03d407c828b01d261dcade986f06261b6436b84c5098224bc22a82dd0942346c0a182670cea50dc64684410f9a24cc52f89490b665dbcc928ec10a8e479c8d6810f2711115603980ff01ea61dc497828501f256f43498981031a1364a88845489b301cc02e89b7019e0f9c26c859288ab01cc07c898130ee56f4562828501ea115402083c30a86285c13346198bce621222ac61908aa476c2534619a86e1862562c073050a03e421e972504cd260637982ec8d272a64c3a89810d25278e36b89e3129d0dd66ad83751b712b0eb6198a719f525264a48932958330ec2d88c3c957b2af49c04abf800e29bc04994270ea2290255ed36d23a2043c946435586aa4bf255dc2d7300d18fe31f92889573247c4cc4ab781f2099a55ad21924b208f490743ab8756338c610837d1a111bde93e86f687570eac6cd837f18850eae1bc83aa956730f46264ab1a98e164a557cfbd28352ab63f5826694531504a8f493d927a56ecc3594c70765047608e8a28954306845504aab830251aa553d22f25060b0c98d495592aa2a9a554ccf5218a3382553cba7066a338a4d8c11f023a26c41554aa582fa16d42d88cf694c360dc5304aa38bae1052550c7130a090c5e1978329062e2ed254fd2930f3246c24aac32f06522f3a2ebc5d712a92a76b868414953719a43e54a998402546a54bc2c105ae49e2543d391150e4ec2037c9b700dd18a60cd862919c1033e40897030c1a033a4afc95f067d2a5637882628df31eec37c4a938afe0cfa548c5b50b6636ea547c7332c0d2a3622697192895259e1c7896695174dcc8f7819d24ad2a2619a831d17852a1e20f91f086b70d6c158d74305611ace34e86b2950b1c4c0d198b4942b3c1c76145c18a96150c2e04949942a2522541cb912faa2f6253ed1bf021e4c8a2a3d3a3264e47742a347cd8db21b142ce87cd129d29ee0bf8a1694df29bcb924a779f7a6494b924a73903622d23d6c19d0f5929bec9284ac949b1d7c5264a6bb10e4314620495d92ba360a533c37d1aa51af635e845894c71d2c22c4a619b9616c46e44a5f98d2365c705976b1c25297663485b118d5296e3a489a894b3531c2074a5789f2303a529c01529d5293e3b288ee899b146c26643a98ef20ea23fcc4ed0ff1293619c95c8920f0b044834a4b82861ee24dfc56d1d29248e27b89228deb1dbcaab42a58dea0a924bbc76712ed1036305840c80df01bc00f46518ca226fa207c21b081d16662cc83b2801f0e8c00748e58ad62392322c38f0c8929261d195308c8f0ddc32346b3af12) (ReplayFast.packedGroup 6 0x15ea4c8c19905060394be441219322474a028c12100a1136e491899880a3024426d80509aef32941398d809adf159c2b18561258535a689c90f7058a469a616cc2d09ee3472688cced03263462491cd1112465d3a6b3d1fb25764f7c08793ba924b249486287cc9a2716bc8ec4a91afba43144b942a5854a15723e6ca910f9924966ad8d131249356e2da85b11bcd04de6ce8d33026e32aa2abc5690aad355e0cf85069a2716cc6f44923924613c468947018c2a1c02154c171055117260b88d5703ea2d1a22ac4550b91355e0b882a917ad35265a28b4709d62d324b9c9732f85104626d84109a73615438a842d30bd34b646b946531cd345e5638a0492b325649b14c7d828657524acd3a1264a4c3c483939e925b109c20e924c923f45b48b28425215d07ae0f581b32f7d0fbe49684f5123d0aa60fe895881cf0aa41f74085810a039a4b7c96f05fe51ca5cdcf2b170d24164828b9a984f142c28785111c2d248e6888c26824b1cc4092491f925a13a46d94905923e24142748d16853b248c14e8c67191213bc63e418386c6097c0c1459984661654a63859898ef0e3c63b831b1fb534ae27a84fb184d349e1d9859d0f0d338e67194b11a05253609d83f885030a044a64d1f847e4aba66dcd5730c52a1e8a2918f048243ba4d9cf4b136609045434c8fa33a09048794b1b859a1e1498e453f884214fa1d2c1df07492a66b3682cc8f133e0c3c4492392462c6a1adc08f06b51ace19e86b28bbf1db4aa540938bbe024a4bbc51b12ed26be316968a924302c454c4217842e2482451c57511450f561d083d4874b07441d248638116218a3b9c773135d321e2fb85f90fa5320645b853295172a2c6438c8f09d63202223c2cd088e4c72602c2cd29924c72565c0bd302912be00984ae8283050409d802c95172b2c27c84ed1c750e761ce8a8a955f2abc0724a438eee1c8208fc2ad0556047ca6d43f984360a4c1fc49259c7a43146dd46f389d23012166c6f316760b344929208859b0b3416592168de71bcc521928505b2481a34fc7410d3d29065209351059a0b449444a37946e32ba520d35114824a0259dc2cf05920b4491f4b1baf6e336a587d38b161e2cec1b78b1a9a2b303c5c8837d17b11be63b7839b0c22208c0e486f89a235d3c612c4e909ee3092687c05b2c6530d68f993e7186924de49b8031006e46c249bd20f006646a21cec9370739342e409845885530e341544a5b818e15523c4c0072e561e22355c6ab12850d961508a5b06c9341e1f59130939356744e44d01988213c46c24cef897e589a651c36f1945337602489ba959f06bc5674cdb9c1e13c471b49378342068c8d4470788b21c1c49b4cd783ba116a668d1ab033e068c91e4acb9596390264dc203191b06dc8fe8a16990700e48604a3d947a363263fc0ab18eb02dc016413984360a4c09c4c6f85f608e25feccd719c20dbc60f4a3d9b0e2ff46204a0b941628f2636c7ed04be10521afc2fd05fe0d7c14c81e894cf31b463746958ebe5ac2284c5090d2a31d45334c77871a00a263ac34b06ee1422638cd891bde0df462d4c6f85ae4692636c2d718cb08f48884c1b898a17125e5d28d2c224d8a4b0d6f106da0dec5e543a7847a430a014c3a7183625840144c398da245f261ad60d0462165402f845a874f25841d38c1a985f304427c8b92914b17f4452497792ee1d8c3b68e429027037c4094c2999c6310c1b98d5498473ce42634c1986da30d24fcd60d13f2613a08dc11d02351d563aa931e9827440411e916a97fb03ac6a94be38ae23e5410c496797b630441be8b9282274e649c6932902264c4211ad1f3046a259a1afc1e906be1a825dac5a506212ec60ce91fa94b32964a4746958d2a363255dcabb05190dd65d8837506f60db46bb4b17962e5fd25d0cba117660dc45d14bb1892633aa5cfc5b129192e6e4828d1c972b06042704651ae6619425c2c1fd2805194611989690ca2103a160d0f90582438a58cc09b01d92c5eab6861a91830bb425388c112e12a5e01a91b08eab2a5cbeb469f8e921d443aa869e936326c41564abb81ca47cc9f3463f8c7e2aec95982d9241d261e49e89868127024c1ae8262961b0cdc5c94acd8bb650022f6cacd0bd92bb611f910a95d72d3427c8b10862b00340f4831501be00b2347d52f0bdd0236046868e95d304643194ae7928e258c216842b22d11fbe1f083e30a961fba4d6c4691359260e9f981b727d6260a572c4c107c52b8e1fa93e695c310c42334adfa6aa4d6c388935295bb0d7453e46978d321a5a56dc779000e0ea431943db8862175ca44415d82ba0f6a56cce731d461c3c74e465d8cba22c256bc5cf156517fe26085ff2c4d1a8e04286a295ab10ac56a43db81c60f6a508cb0d302e2c42130c2611421288651090aa95ab00d42e34ad3806a2b462e785c686430c8486f4acda8920eda14bc2972b12421a55ccab9159a10a42159352959b472421391c6957f16741da4a2b959a2afc2138a2a959f04ec0d6800d00592b369a0935308364d22248c491201d2b2e2798e34959300ec8724ac7850e5832562d72b2f1d19b6336867d0ab92b0605b80ab0d912afe99f84212675182630480be95734d0499f842d23812ace2b68d2704312ac68a782db21912916558833514892ac657c833716112a5614d833b0f192a2654482d10576)) (q (ReplayFast.packedGroup 6 0x319c35c84bf18c51ae65c593f908ca314463085af0d71234e62188a30e621c7c33a88d31ad924a60fb876f0b6661c4602491d8e621c7c33a88a291cf131463348d389b62e2a451cc29114630dc1b68c2091470dbc1bc8cd890c71cc4c4b871e9027086cb7b47318e625f6c621473186fa40b2388d43d05a63204419470785165a2a375d31302024472361c7110a651ad65298d0a8d43110c23a467fa276553c996466d807e01ca1d2c04d00ae00441d281af096503d607a86c2826319b4098860108960704516954f227e109c647466d82621804225866d2a9e28b2336c601229904c6b2a866d0cfe02f40588601312e112c08d8d7f1b8e2d3c12881311b9119fe05b80bd01621804c4b844b023619fc098847a8cff4514b1193428cdb595405e80b10c020704c4b844b023604c423d934c8c634d1438b4601b12e11ce392867313690f2e34e8ac127e60f2a225c49f0e490f06a81956a872f05c41cd424f8e0e5002112c26512390706c4c85c5044a1dd400380bd0e4a5ef49f5963f0e4615d408885bf04ce163c143972508b60702112c1c1044a181c3ba9493000e1c9439181b90aea16fc431858f1272116a112c7752926001c39285751a4658fcbde8723022211b42df858f0382089405b886308b604ec409422584ce3ef49fd89288383001c3ba87230e5a1c942ba950703820c846bd98b911450706c4b801f0262286c1a44131af7a04c20bdc28b02f504c609887750516001c39287230aea1cb40bdd507027f01cc1904131800e04c42a085431b2504c63ba87230eea0a1c14587490e9e1bc4376813103724fcc1338ae904c65374186801b04620c82098c6eb000e16fc3a487750c62524c05e80b70156218c088811b2b1a04c47b88c3508b628ec0ee81d50f0a06d2098c28b0642588c2ce411b898a1c94a6789ff0782127c32a8cef2c6e0a2c003824f2ca614ac3bb818f292606e4bde80b7027e62e40da8d230e4658fc2c481dd02f61cc4376862d0ce2046c0988225072e12fcc4b866d038208bc5fe43979bf62d9c65f8601049a351caaf84728383620c47385b51ef21ad4c5081c1037e234c5b0844b16bd08966cc8d7f0b6a12fc1cb41318dfe24b411280a7006e0b5410c87df0fba1ecc40c81310705046e2c486a1023619fc16f85bf045e0c3a098c225125a029c16a989702fa04c419c8349145533be14389ffaca627fc0dc48e79afe2d3c6e198091b9519b63bb866d11ce151467749ffa99e27fc003845d2ca614ac3bb872529265ef405b81b50e46218c0ee87310dda116c1ee866c9d6715dc333492da49224b49228421248137f6287850d1bf927feb2994cf13fe3c0423a49ffaca6533c07e81b89363619ca274643ac76190a4c1c007130504fea5689ff0365012609f804886bf0d7c4d847038a8a15043814bfd8a2a2ff2757cd130e2d3a9e1fb9582921b1d8c746890c9d4322640e4957e9d1b0724b33475d878a1d72602c33507352ade23194d6925f053cc62480b83ee1a2c19c8d2889b707d43b5833906b7633cb5441d98192532c22587a081ff0e3c47a403f81fe0a140ec8ea105161714366968b0b820384ade987730de3a3455b82631d4e3aa41ad80ff01ea131426084db079616940ed803f10160b344ad899889b70e344978c0502fe062c26d435b871a0b9c177836706b6144a754ca2506ce2552753c10101f201bca1b4ea185161714366872482a300d40a896249d2b0cbcb4447ff8ffe415a746c10101f201bc2204e8784d63252144d8210511287650e8d9503ee2fca50ec1ff1439056634d815899af1a04a884397994e363c1cb8d908e371d9438d4c6da7264e14210938e98bf109c9d74c1998da335c1b14a1798be39ec62849bb898a0d1a027d195009e42e217fc3030465069e0f7809b034d023e07e8347011e0bb415082fd05fe11ac1458267050a03dc081938703d23a1c1b04471885642b2047c34701fa11c4142800705da613cbb8826700920bf417f80f702064e1c0f48361011e26ec2948c1888e30a2c176828501fa099c07b8103068e5dc417e82ff2e4a4e1c0f48361142e152c2a183c3002211c478f8e878e4a1dfa238c28b1c8e14a42384e618b66390a4e4d60d13912eb67308bad03ee33aa741c4a1087d39ee27d84ef18ad39de5c4837d179939d639b962a9cdf15dc1e14c9399260f0a735ce6b25520b649064e6b85ae0b549294e69840201540d84e45a3e24abc72293d09ccf362462d8de3202637ba730c1f903fe2e8a4c6c4bf131914fe10585830a7d1f5625384b70fa93066145847102ba131a5fec6a106212b7628b8add0765083e107853e8b27164c1f34a1997fa0a9615283791831247e50c891e9cb309048b54e51889e137604884dd053134768628d1c9c9b1bc4c5e4e058dae1b1422d894f012238121b0c08f053217741b04e45821e4ec271dc5af0d692426484932f25860b0c932497592ea4a6a71bc21300ce00b2712d7b92f39387ec128de69c2f37acc128d8c9c131b342e24c8f991e452226ec4dd08292bb6576919c9c0b1374551464998b26094620411f8c92047a152d7eb1881045e08b82a49a471d1c6914d2ba6c2462a160c2c1057a0b5c89d495b92b630b66958c2c92b734244ad8d028817102c21f4df79ab637a26fac33331ba0b448be4dd9805260f21d8c12107620b5c8d74d938cda) (q (ReplayFast.packedGroup 6 0x175a35fc01f0d7d1d3e00f894e8e8f007c4b4400d803e0032327c01f0c9d120600f84808c9b007c326464b803e192a319c01f0c65162600f85888b03007c2c04721803e3e0238ec01f1d59145e00f85168a27007c28944b3803e12ca236c01f08d90f9600f83e4879f007c1e743c9803e0f2208ac01f02290ece00f83b283d3007c0f442359ee208d238dc40927cd1b3e02e8e648d2313e40f996612942494215bc2b7059e4892046c01f011a098a321c1f718651616b069847284d0bf617e82fb2eae4e1a26ac01f0c4a2b6a25dd82d0b5e39d225cd7e51056382a219c1f1179d106e10194f52c9231d40dc43a3941636521c8c015054e28ea14cc01f28d211341c7958d159a12ec25c852905310e3e22687ee832f1c0c0cb438d993a32521a6c0c9018e305c6518c4484af102422d4001869a0af42b687130b9e0e0440b8819282e1f7412b800104310c2e62f93b308364f32179c6072cde297a165d0cb059601ca175c5772e810b2e91b810121950ad633d982685630b2415a82cb24090aae1268335049a07dc1458d210ede0a14bfa8c9d104a22fcaa58260849b2ecc1be8b8083cf053cabb892e835713cc370817703e2209c41087c9103a232c51a81ab2b46135438d91eb02161ec20efc5b50e61075e1c588a48383007c02284350c1106d63488266814b001c13280bb0305007e0e080a5093e1284177801f014a128424f81c10e9e1d1c0eb81df036a1c8463b401f8382007cb7380a48383079c01781c083d730ac7be41e7805e39720e0c24d003f0bac145968b003e127c052401f803e0bac0f394a30382131499041c185d602942bb94a90a9a0ac41c6838f03820bbc15541c18562077c00f81eb03810bae0f38391051a18b474241c1803e075c0ef82b10366167c3a7838d0e8e1c7417580291ffe0b340e0862d19210ac625080a485270e8c03e879483cf01bc052401f814a079c3ac94150866503c00f8e84849b0a4c11e8e9684433014c028b9a83830a4c7ed82f31f8904fe1b98b3681ff15ac321944c814b04fc07f82930436437c05286d12119029607f80a50526070466f8e89044200ec48d8ebf1db63ae476f8ee504ce0b5c2c286390496264c75b41c181fe0e341c897232e4a04fc74e8e5d0382243c16b8ea283830294b6c87db115e3a0456c8fc0827f00bc18580ff83825d2c7a1838f062e03fcba58293043604fc07086cd2e7904fe145813e81ff0704ba580ff1e8507066918293071a0e3c12689bd1dca3afc66f8eb9058a5d2c75d82e705e63bf46658cc906e20704669424d871e093415886cf068d0ac605282b11ce639b420387df106a15cc8508e9085630a4cb69823b1fc909366918293071a1d640f3838f07225d2c54c89d5007e5b4c133972523ca10eca078a4729ba294c15882e719fa2c9c666824d192d2756ba589d499230e3c1c88c9119960a246674d23812a246c11049819f4a2602332c5910cc927ce3b789f28d5b1134a00465d884a51522b1c5630c2e1ab432e85ee9a171c349b94cefa6fa4f8438793de97632ec40d0819f23a12ec65d8937c990300c46404cd9a18a0e0a65fc70f0bde3d5c2994c81807242ba630c56b088930de1808968978b2f1487742758bfa09d248bc767122d1c8ea3882ee8b7f16fc3914c35916e511a535ca6b085a0fec9e58801275529ae8d98a6b094246aa614c003043129ae24f920111ae29ac24a91f894d71f7445b82db0c6e51648fd43fb985215b41058a6b084a107421085cd074610649cd91fb008a128424a849f2dfe49849eb93e1006e235c4a486370fae0fec3e988650f02122402584a907a2324c9d54c2994d6108495d4a6b94d647a421693ba959f189c23d4a6b94d64e2421393ba94d74ec420c8a6b249e461407d8a85a9ee3e6c0a183a494d74a9420c96b9278212549dd93b70e1a25242788814929363e4a194187800e061a1d2c91b0749216e2b5885a91bf10b454245c98eee5442208c5c90553146c154409181221042140c05f0501192653586488f872524a0c45ed80862b3a11ac2130469134e2b585ec88930cbc2ac43f78dc213ac26941a7819205dc1fb81a70f86216443d84490e66237a610d6311d4259e2602c1ed03de07c457c4bfd93ba44f25e4cdbd09f2312a331c1f706f2558c3314bc5806e434a5d0cba10ed21dac6c34ba19bd21dc46c54adf95be4abc2b2929295bf159c2b9939095832b043b787651c252b066cb87611b352a7e92d954f21b923de265842111ed28b66ee8dc30bce377a513c567107222b42d9945493231094513496185660d224a0c961174101860cc80e500c22642266c4cd31111bce27c894084a70d3412946d58daa13d43794a2b9286114c8ad482f8e1e20ba48dc91b1cfa03f407c8e849237246c30984a3012a12840528e8906165b5415996d90fb622bc7bf909f201a28acc73909892370a4c10d838f0cda246c1904a2b9f72426250dcadf26724ccc386933692072b0c67d8ce119ea240c6794445806a11124ffc0bd088124b68a782c522550d7e28b835e923b0af4af548d385ca12941734187830e536a451c97331191d0654f82412d99103e20783350676357a207cbc9066e2f1217fc7490e82103c17f48638bee009a398c76b066e575a38fc86311451ae635c891d18d51ae662188d3162a0a2c6b5876f17161cc438f81e50672) (ReplayFast.packedGroup 6 0x4ec2518eaa827702e409d882d10ca63b424b8ed28277041476280391dae01fc7704105893e02e2079c3eb01fe1c2a05cc201027603ccc8982010276041475580b931f63ac209dc0f30426125408280b90a1a142c1708e571e5a3c6c79080fb31fa1c3409d886907fe3c4a170c0f30426125421a941501720b8407d847707a60e94842447781e6125405c850d0a163d947ba8f6b31fa1c3409d88691eb20ffe4448155031e14021e9c2db006e243c0c78f9a874b03cc24a80b9048263ec0178fe885c303cc05c850d321a252472f4105894203ce1e980070426080405c850d0a1604147629037205639e4386813b203a10c43c4818f01e61404784888f0fc20b8209dc42131d503ce286850b031e06b40d785010966221c41c886507fe63f40799024820b12f41e980070426041484a8e93074a3c847b5803b05b241640458ae1035a06bc09d8512874b425410980b900720b6482c808b08622a3482380811f3a014c42187e111ae3daa082c4bd01720e9401c84771d3e02e401c847707a60414336909a820b00f405c803908ee0414b11904c874b0f4c25e83a501723dd47758e5f09c653dca7c888700ba3cdc3c180531ea50e9610980b9007611dc7968e9f2e7202041d2805d1f4e0acc82696d91082014a25ec0b904023b8476b84271e5212f401c98fe87a715bc10083d3042515be07e821288ef15bc23b44e3884e63ca25ec0b90ade08047708ed708ef109c4d898f288033a4c2138e9e87ff022c04483fe85c3235c7a642d981aa213cb804213817241dc83682132042109cc79888b10661d347af42138172128478b850d1ebe252424a90688403084c05c9077080241a4836870d05c24084100847705b2400223bc70d085a142c6ab888b11622234466847728b110360cf88d705b612f2200d06d085a3ca2109c2130172100401a85690856513c419888b0fde20dc3f08f6b3222402a109c981092a21d420080b904264154c7e886911121fbc82c42139302100405c850d0a1e142c217880114be1ce42e482131bfe10b483f8f6b1292642a109d58d081a084cc7e886f10d21f8444487ef09423dac46b8f208427130482280531f2e084c51690850aee164434f87870b7a188c2714a2d8a22143c2c183d71d16012cb3f45c9897e172421784010172144428681c3039607342878a2d1be6386c21685e71c3241fc7b5828b12922dac0598bfa945b10bc40080950a1e10342318465145a29ec54c8b6116e2179c5b64a998e76070c0e6872f0a1e2a64aa18e009533026c63d85e718f129ee21793f10406637a39cc42f0a221434287850b0e7237f47138e1508c638a42f3844b1c551ce625f873894bf20fc435888b31fa1fbc83f47398a1a142c6f084c11c6a1ce46014981880202e47a68981085a40aa4c0d02b31e6223c3f099111ff521d605c84010a2210947818853111663cc81584250a223c0c429888b31e621acc7e849520fd014e288850f00a50c3603e85110a1a0c32200c875206e12847968031212a067c4c0430d88461004186498189423cb405c84951eea422416d890fa0fa63f2028c4b7089a0f8c61380510a56003243ac0b910ea4224c7e886b1066646484a4875a12a02e4286850b323210a4419888b09fe067cc8047ef885a63ca20ec48d184d0ffe7d8990f20390f4e0808e4e861b1434285842331dd0b86286850b323210a4c344201893a3c5a0bccecf20da10a4810410587d650fa07fd45f07a5035e1f583d281ab10741ff40b9a0f63a9408080731d4902ceabe95ed02cd027618b82e11369015604e8055020200fc487409d8166015407c8101007e0804074818f0626394c72580410e822554c1d82b32a360c4c3a0809d04825da42d992b123624a4cc8b80ff24dd0276722809d04ee5c92059c31301660154080803f123502ce02a81010172392a04ecadf23e24c5404e92ae80ab02c402a9815062d01564c289b50d3a0a1452f80b104020c4c059895500aa03dc29880d504021fbc0ed817f2046023413340d581620a14100854b191a099a02ac2011cd20414c0f805501aa035c1868981042e011c3a040b3800e02cc43a898514be0a1430080b104020c4c2358a7b13b659146478941065e0cd40bc4a7b84ce080414589810b8229ea4c2c0b10626297c54c8acd130a2a8a566c201016259ea551c1db02fe0c3418c81b89533050cc2746eb80f601f43754a5f8162605418983cb1369294e5f583351b19291e145955305160cd418e8bbe94671d2ca3495ae8b0328cc1f0858102fe531a51ac1fb314928ce00683e2827f2c4409f8b2293fb1174ad849d583ea225c44c87bb0f4e05b40e4957c83bf07ec0ef49bd917e1bd2438c1f7029e56d43db87bb10e2208cc6184b492d30ccc50c48638ec256521b9c373146516fe2b682190fb622bc2f788630be11676b1f859d0b7d240695a819f24210b1e1639229058a24021abc17506ad253e017891a925f00bcaa7891ba5c6243e487823b04824bea487cd1f24d11d063a0987e803f007c61b408f803e023a452c01f2ed903d600f80f48b27007c2c9435f803e0d7a415c01f1c09205e00f8adc8fdf007c4fe47b1803e349a2ccc01f0b31182600f86088bdb007c2f64795803e2ba22ffc01f0bfd0f6e00f83da862b007c18a44d9803e13620c6c01f03191d6600f8aa2823b007c08e45d7803e)))) (q (q (ReplayFast.packedGroup 6 0x1a744e640538b0645da028c5cf04a5002e029800b035e06b4006800701560502005c0530ef20a2c028800b07fe2a1402180071f0602fc56284990112021c260867509c2066426c832105ba060a005c0070d320fac0058f8280a70144262958d09820e3c0cc828b159e014c3168067003a3e0c1ee8265031e6264089940d093e12545ca8213056a0b3409142138abe184c3a794c5069604fc159985f307a0d3ccac85cf0bd629cc1c0413f8246617cc1e834f30aa65645338e6b11ee43c2091c90530a9044e3bc800706421b44acb874f0f0e17fa033c051098a563422884c10332014c3bc83eb0b260f9c2a0940d06421b44189862d051613145678779000e0994208811303ae048c17686f7067e60f418881db06c600a450f871f0dde4314612813f00ce2e8a091c6d109820d7c19e88c0822731fc05580b70226048c253411385da2ed419f406793aa1482032c06700ba084a028c45f15ca006c003811300a217b402640518982044c02886d1086a117c2188ae500ca166c1f087d52d4a0cfa089c0510da210d422f843115ca007420c8779067a1304be481130bfe18844b841138db21b4415986cf0b361aa430982dd04ca1264c2f983d197e044c76090f880a3117c2cd828b00a20c82200c62707650ffe2eb84310d590fae3a4869b0b250f4e1d987870eb10e96bf986b686b3109c2e34315884e4ab2186c70d0e264d9a185d1930e1a4642170c53d0de62dd42768b7885b30c2c63642a78ed20cec746967884270574ac64201a89226fa0f3c023054e098a0ebc52b040d073608180f70239072ea4c844f2969000e00181d68387000c0f341b380061c020bcc0032d8904ee0018792820b000c3e240ff8006228207dd3ff18a503ce50c894531ba0ccc3528a01128e173c01b8ab301af09041fd40d586be1bda05cc5750b121572004c58f1db9000e05c80d50006397c20084a31cae1d34416886531da125c74540038006002406b904101f601ca06bc6cf0011035600180090172035424f902100a6405a06ac0b9093e39e2029c0fb00a3017459a400b80ca007402181ad035e0c52001c0b9092e014400581050006002405c850d0a1640941f590851d1640fc07d90891f2e014c41f883d1116214406a905508621e240c7907f084e13fa028c003020a01448128f651d1600bc844907f200a3fa421382c92bd5014624b80b8801702e41d28003820a000c05c8201000663b4433883b00a63e2c00480811cf1000e001882d0f062194c76805080071434287800b31da121c00182131e5a01fc790400b90ce20ec005805181ae014c05c805101e640fc2518ef081e7002479390731f4203eca7c40518426395a005c8671076014c05c80f300163a6481f8e62801700e407988671076014c004800b01023e82005c053001202047d3807f0399002609d81b30a1a142c16c84290012002c0cf84ff110e222c432883331da2f040e18179209a0144844400b84263c340058e56801304ec0d98429042602e407f80091e4e3cb45e081cb1059002609d81b308521444286850f0a16067c27f8887111e222c3c1879f1066428429783d700125892005c1790016070c22684bf10210b661098f21036604ec05c849720fe63b44358833178242520e6c0b900a640fc7ce41cb8f06014c81f8ef081ff06cc2b2813b006a0fac07f83b683870ffc109813b0172070c24b830c8387084c09d81b3006a0b64170400b8a1a142c0058de10a2238740bc873b0386073439781cb08c2117c25941cb8a1a142c0058de1036604ec7038429039605e4286850b0a22002c70e844d0366411c1f590910cda3a4a0e5c50d0a16002c1ff8e06801711dc285800b083a0d640e5850286b30a2c28583d316c5072e20e850b0276026c0e181cb039a2fcc1ac819f01651076005861308ee084c0bc81b302761444286850f0a16117c63984bd083a2f0456a882d0a7221942428f1b033e41fa20ec00b02f2117c20e400b88ee142c00584e30a070f4c63344e38a0605e4109813b06b2067c0808e5686b3138c805400b8a0603a423b8179027606cc01a85110a1610642308c731c4212f42b5800b2c7a367420e85110a1611dc63987352d560d646b8400b8a22142c23b8c73184e084c09d81b3006a02e432a850d0a1e10745e096ab105a20dc6b884c110ca1e7c711800b2e5a191c243819f1e35140e28181b3075e05e423c8409087d140e23d817889c7084c09d819d03463c8225ec21302763cb40cf9094896738ccaa18b7288ef084c0dc43ff836604ec20f842920b10f4e0d9813b085610a484a417982f2084c78b4179817205e41d2c49720d105e60d998ed10d222241d7813b0a1a142c0bc98ef20d90c36286850b20b23c4cc789054836702e424f81b285c33cb4830830d212906ce0d9813b20561cec0e181cd0e5e3fec0d19037085a0b84389888f11161e7c45880a32a8617ba100c4a31e1106ce10081051e1204ec0d9902b033e0e9423b8c508367041481583d3040204ec288850d07fe080c0d981811ba211746e28477885a40da1ffc2011faa144428681cd0e5e142c6f08dd3030222945f28b570c22361a1e9c0b9093e40821d2c5110a1a142c6298c591dd2315a170c50d0a16068c389850284030b84100866d1cf10b861008e7920623d3411e8e531f15084e25180b88403129405c413b8172) (q (ReplayFast.packedGroup 6 0x27e92a92ab081a4f22042c4952316127c24a84a107220f14157830d216e01f42e68d6f27ca021495c89010e1a0c9c221840310ae214c41c879f111622b404f850701d2146c23d86130bd10c9e4c6958c810b08f4884919b064e4354c8b88d70c2602148904391855e0e44210842d075b1c542cd90b5089a42ca1c8d0b9084a46344009182871f5bec2a0970286eb1df455b435181f26412193c55b116a26dc3f088d721a90c3695b8a6b23f2497c9eb840d27b90abe2bb858f1cde170c00884c12dc5094e4af8348845f1bdc4ad409d855e0272116c03121590856685937684271d1c0c0859883c72ebc2f38bb281e7453c03781011a1e03ca0e1c1c3219102163ef879d0fae20e41fa84232e3a021435041d98aea1b34a7e41cb84fe61aa0e1d54f2459070601a803b214d06d60da8b3b156106d6872900721810636142815482b34f3438793ce82831dc43b18a2e80c70c4c031813f8cda0c82031c063062604fc47a82870b22523c00d96db1dba651417782630272099a09fc9b500c718943158007062616e42dd813f07520504143815900c6189400383a90c5619344f184d482b30c4c1439797062d050618982b4827f0a2c039862b06261d2434e8287139a0c8209ec14f03ea0762091c123027a04fc631868b05162c5462181df18a1048e6348123027a04fc631868b0d5229744bc88dd1052310c09181331715048e091813c827f04f46218b8b027e0a2c26d8b14827f04f46288c690b5e310c5c58339027e30c4353815f0d521714494821b2dee26a401786b922b904fe5c5813d0d1a3144193813f18d216bc4bc88dd105204cc621413f827a04fc3b58c42827f04f41458b150b6a509209ecb8b027a279c621413d91ce31aa091c33b1715041e3b58fde81e74b9c9ac40e78e1a1542071c10f2171028616b85710c6e60fc26588c7119e21943f08c290915022666382891b71021607486eb014100b601684610c1e03f401f985b0c160a2cc39828b135e085407e80f702061d440448eb5101a021407185950cca0c14322808c81c700fc2cf80e70566038c75489dd144a261438f40e3a29a43944fb87e501c5039e4aa913f229a43948a7913d007627dc16b80e38b7e366a044d7bf135e0a2c10a80fd0b1600fc142802d30e6072c2308a1d01120ec45d6408988320bbc79a91d4810b1064ac6844f01fa0a2c01f9873123d00b614582851c49002e016800b098a5632005c0890d8a00bc08380e706260994313862d050e0214016800b0ef21aa4145800708c61a8c07180450942503424a8f5102b2157c2a185451272116c3ac81b5099203cc14a86f702460b2c8b090e7075a44b2091c37512824314591890d19e103ce1458411031e00bc189861302460dd44a0995901e60d3c8628a6730022d346b08dab1cb6031c1a881c2824700bcc1e4113958660f2071c46301121b14017810701ce0994313862d050e0214016800b0ef2001c338857b02260f6c22d81e301c60cfc0918abf06221e54a40813e8247523c52c82fb0a963062089c0e70c5a15ec005862708c60224362802f020e09941438085005a1de4145800728e61ec46378113129a2b12089c6130dee240c4a3917d0d4a250cc6e89450b9e34b2083c72501cf1b44044c02d0112553c19040858c5a19ec042802d00160a2c003866b098a56343518c7d05dd0216042833d0c5a039c49c867b098a02ac0c7877909820a1c0178313056600b4005828b0c261b14ac68acf08b609943ac88c1099250344c5855f01e760f4c2f985532b20d3c2e785eb116622d4446881b19b21402073c67b098200b41458f832e5605840eb81c104ca2302042c4c1067a00b41458043028604f47c1816103ae1822031c2330f86266a02fc2290d6500b604280bb015a1de4313869d0c5a11a42188435001600b436880630d9100b604298990d3a189c31680bd08d210d40058779000e15ec36d833d005e00b43d88abf005228aa016c0850d3a0994313862d017a11a4218843500be00b2042c28704ca189c31680bd08d210c422f84350832002c3bc86a90c26025404287250af61a5c36d8313005e0cfc15984c11182049c07382330afa03cc083915b22be385c5e589a50619041e3248509310e1884862897d12ba1462079c943128e32fc8be40e7800e1ec455f9855152260f2042c28b010a01cc3688320810b189c316843508d210c400586d10ef2018a02fc77907660a2c003822f040e017c2a186690af5017e00385e10f0e0632016c28b08be0a1c02f80ad017602f42348779000e00b4042823106020bec10380a50e3a626452c408588d210c421a800b0ef2189c031405f80be0212031c063017f0a1c0334063817e018c143823080c7128c33d801d01ce016c0318673092e044c116826501e618844e2809d0666041a079c05b0c2616645ca80f313b5044e1438232817f19dc33d8673000e1a742518081017e004400d801d045e28ec1da84aa820f114c64740bf8d3a001c33889db015a02ec083839100590226316862f050e019c33982650016189c14580072d7219c433d867701121a7426284a32b1a020435189db017e041c1c887ed18fe0a746474107958600a435298dd1402063c63f80370432041ca1840bf80be08bc1e9845a8113019c33d96b92d9608c400e8f8301ce27144ed831706662b0a033c6db126a) (ReplayFast.packedGroup 6 0x13141f5849f09420ffc681954f0fd10ffe24f898887f7553c1f5c04507cf128414a435183720d421f0c5e710c50f7607c8f9a859f0b3c16482ca87a707ec0fa8bd887870e64ac5818c853f25ac14f43b58ef624fa1d8c8f5066500a601483ad84b2099a05cc62501710e761ce803b0066475a1ceca972525017602e81c109420e720e0c1c10fca43a202ed54f00e60e7425194e1007e0174a13802f0f950e769f2954f126d0e460d1812282c713e40b1438f81f201ca1a8c39d02450c9e217958c85d701bc020807100b60baa186d3752512090499842eb805e270a157c2cb262e0b3c15c927483b300ec03f40e793ba0c4c4ed80e705d60762073c31313b6039c8b082d1055d0bae3169156855f45448af954d22b5039e24f916105a2039c856941522ad039e8af85712a4e1f743ed88b7115e039c8ad429583724294091424f8c3653cc58c422faf9a0dac6244163838a058c73f4213885e004a107c53917c5077e2bb9506833f11e438d847a830b24b48724161979e2fd457e908117d900e601d8c82802f00e401b90e8802b467421391a2802718b42e284c50aee26bc2e282eb0cce0f0c00b85c10e4e004cac6847b005a391c20a801500221b3424a86d309825aac0c28161053e1c8c319418d8ed61d947214185820603dc26281e92b1a39447fc415585b62cec07940d582fa04b45f4409f81f2193a04ec287163d0216bbb88f480d30fec9ef404580d201cc022406981f20112029c2b301aa0b32022c00f094250b424a8543008a014c5ca900f0e96093c24a900f0e92128400780fd317264ac23d800b2ef5014e250804500a650b42a19489001e127c24a844b013e01a49b993c5255a4f3c31b839080d302c42a4854502aa62e449c82870c4e18bc005845b2b1a106c101801d00d214541098931309e02748a44053a85a150ca44800f093e128424a80450896027c2a485452df202c449c98b900a602140aa82870c4e18bc005845b2b1a106c101801d00d2145410989310dfa613c166809d076605f450d868719e2077c5984085816202140aac47527ce0a32042d8b912720a1c313862f0016116c4cf958d0836080c0348515042624c4c2782cd143633ea029c18f22ae462c87791930e2620541864045893e1c94a1685490a8a150c24a84a1093e5be4022800f00a6022ca44818d08260554b5580db01fa0abc22c81db030a1d443a1806930f61654bbd984f0db60a54014822f22b5014ea1685490a821254250849f008a003c02984e11382137c0ed81dd00d23e0c39f80fd050a61ec119984f0c7e256c8c64053813e1254250849f2df2003c0cf8085232a0c348d0805321e5067e04f84950942127cb7c800f041e46540cf90f0841f0994186832721e643d487c90ed21c243ac2c1820e864f014c8d09189234a44a404184210996289c2024053806e18dc16d8327233a460c0298992864f0b6c31b945931ee233a186ca9f2182435c86890d90a7e433a157d42d0a86003c045841302aa2a7407e8a62813f50b42af84950942127c1579198810b021450b84f309e23732042cdc51cf63792007c49f001e1284042942d0abe027c157835101090abe8d3915f21b643dc01b8709233d027e007830d097e0664157809e861b12540078085064e0c3407e800f092a4f1a193c495001e0a2cc829198861b11ec9e341f3ac1a6152086c2d505ae2a7a050c4a10371021624a800f010a26dc8cc4085801e0abc0428199013f0e3cc2f4085801e26dc85e849f001e021425084a9136e43dc86d91a705b6042c31b85a70dd1021600792bd055e4f7c120919f005e4d4a007c9b7093e12542508085001e028404f92b3153e4afc40083272552110c21084cb2ea6214c4458aa1251d027e00790f3092a021400780a1285a157c250809f1002043204fc495010a003c050942d0abe12841e2810d064e110c04f90ec821b2f14907870925110286a16855f093e4ae495a92ab0e1a200419392a108861084132927132065c7204fc4210219003e24f849509420abc042809f064e110c400872503e60c34050921f05da003c1d641f3893e125425082af010a027c193844310020c3439283ad05de0b34007c801285a157c007870d1a1210848689155006e1c22050c49f092a12841578085285a027c19384431002157c18683ad001e07cc16580a121a107ce01b8709295e60f2007c801153e462401b810b041601142e684cb2ea6214c43584870952324c025800f010607cc132930c875b468431b915b0723511c46787e111ae435a186d195033f067c54f93b926f607ce01b82d51fe9067e386819f230260cc86a419f85b60b5c91c409fa316464c8c6870d21a62054502818f2c1a063440440858942127c042809f231a42d40cf81f3241e3cc494441f38e1a60a4869419fa5662a7c2b6810b0a6e4de204fc08507221284157849f10020c9c221809f03e60c3454f819f0372048a186c3c50ad21c34086830d30524342186d20d1e624a1a0f9d0bf12160f141d6810d8e1a18dc2e684cb2ea6214c41c88b710d6222c45685d30916121427e85050bd21a2c08681f3165d027e85c90f32342027ca9388d7058a615464794af2445027e3eb88391e06460a042c4a1092a127c04291f724ba4f6c9e292b511ae200419387d7276a110c21c4085893e12542508391216e021404f88012301))) (q (ReplayFast.packedGroup 6 0x132e39487330c3d12f620a97e309961cf2259c6d70efd12a617d865089230d1c245c4c7001e545a05cc62b0171121e12c80e4890b16cc46144819a0e44da23bcb0d170d11d605b80ab0d650cb63b5832d2b99104e02280a087ff0de4b9f432f824e06e2128c12b28ea2642008c011003608a436440f581ea2542048c09100e63eea07ac0f51f7506fe0178fba81eb00bc040891a81233eec07c84411f7600bc07c874107fe3eec01780f504a203e4048977f065e104cbd885db090206fc729891a865f000cbb78fbb005e5dfc07c80e904820cbc72243ffab7a3eea128cfbb005e131412840f59f7661bca13860b0c1a03e454d80f484a33eec07c977f088250dcc3c40f59f765dfc48d95bd0396509c14295bb0a9611044ce987881235dfc47a976f098e0a2c074977f1f765bdc768815f1e7227ec0e580f5167650dc22094270122298472241dfa1e63b048b44155886a0112079c4c508ea03cc71c81de81e70a2c26285c50942127c02280e92a9e323c1ff825130f229840e180f321564a0c0aa855687ff0a2c26285c52a9e323c02283ff136a42ac216914c88eb0a2c26285c508df246c22cd54f21bd114e1598b1a8867429c12090ba8853159c23742d189f622ea163d96b16310aee3408a42843f0b1c10f82d105750f860f7809b07c110860a1992a883b049cc954415a0ae5a34ad2440588da1bc408886050ee5100e3d380ec87fb39846f8425185161714c3c86bc842b21147de420982fa60340be8d7d1b7d044e10a9378816306bcb248007035a02ac28985ed129a050c25184a107fa1c9452580b1098e08240058fbb138e09941b48112816302c405e847b016202f41fe8251098d0ff624c80ab000e13040a185ed1da20d12128c1af0dae14b436c8045150a128c003831301561c942f6918d1f76455c4538deb16ba36341288dee850703040e3948305050b264a198dd05920cca0ffc1ff03fa2d2a1fdc44d087d0fae25082ec879f55f4b2583f2870b0cd41c2438986fe0e221e3c767173d007e0ed801e8787175c26e418d8ede06321d4c673317d0e5601d983482f705ec2e241dd83ba20aa0d9c61703650e160fb86f8834f13c40d3432b8656198a169c5d71ca1045e00381168307001c0c142bb85760b4c90242b9a41e090492c421f953e19fc15c82c6837f5dbc7d492430482595c9c8417f951e61720b0c4f524f503361fa98a280ab616432f40258ec65a72001c00317e6087c012967d179e2fe41fe8122804b087c5fc8bcf02fe05841b88bc704b22e640668003143a2fcc0128bf5032652fc5c2805515f905fe0668bcf0006542c5f940cd843e2fe4066871302fd03360b08bcf00062fcc10f8bf9004a2fd40df8afd02fe0dc41c28bc7012a09640668b98837f2f3c0018bf3037e60920b0c00302c22f3c5f99825070b087c5fc8bcf06f660545d3417f80062f3cc128bf282c32f3c0018bf3012a02c457e8161268a561a0b0c095070a087c5fc8025016205840558bcf06f60dc45d38bc702fe1fb467c8363082a0a8455d416195fa000c5f9821f17f200945fa8bed02c25a7c3899964870b02540018a1d179e2fcc0128bf5070a2fb42fd94ff30ba06fc57e4385812a000c5f9802517ea0e145cc80cd01622bf21c2c0e5129a0e145d38395000628745e78bf3043e2fe45f886d50dc2064c50483130caa0bba1cac0e501022f3c10f8bf9202a2f1c1b8915e870b000c5e78bf3043e2fe4185c37b3049000e0018bde84db05fc1509410837b1cf40de87568007000c123c4c530f1000e262800281530314b54400380062bf40128bf5179e3abc5fb4003979e00945fa800308ca2fb42fd81bf098a2fdcbcf88c5105261e41ca4003804a2fd42628bf70b5e2f3c0df8003024610cc14482851731000e0128bf5098a2fdc5e781bf040a259425f987b17de1cfc3a1989f17da036c22c83c5033202a400141bf843e2fe41bd837106fa2e9c5e3812302862482054c181201e1244390800d093202a47ea400397ee1a2c1c2802517ea087c5fc876117e22abc3708b99000617f443b80ff096a207c0df83c2843f1c943408bdf179e00945fa821f30f20d24098812313e6208c46a843317ee12ec1368bf3097e2fba10fc67512aa2f3c0128bf5098a40bc5f94025843e2fcc5e7802517ee61e4c4a4025843e00945e7824706262554512869d0cf6288a123d0c517e5087e012828b15fa2f3c0fd84c517ee61e469288270f52087c1ba8bec804b091c2628024848f2f3c5f9862506161b04123430b979e2fcc3b8828b15fa2fdc2d09034848f16e42dd877912ca0f3c1d983a917f21e1c5e386d52ee900965e79879004a0a2c57e81fb17ee349441387a90b3e0c2c4418b98804b0a2c57e81fb17ee349441387a9104623543f3859f0efa087c1238bed0436181c231937102461cc401286870d162ee41d9947317de56743778bc7051e1ffc5fc430b904e1ea441187e705162bf410f824717da086c2318aae83f30a2c039849f09421254309804103be004c647987901e645348a381b510b9077e54381df3071013e4e588f280830114250849f0082004c8198e6f092a013c8c590ef2326434c85a830b30510106250849f05de100c1f584c12df61524020849f0f96128400783af07f664243f48cff174e33cc68281f92ebe225c42483ed078e33f4a1386b48807) (q (ReplayFast.packedGroup 6 0x187a0bfc285008205fc0718c0b01b25efc19a8cc7090a37aa0bfc0e301b20104bdf819103520cd45c781a306fa05fa0d4c0412eba2c5c2fe85b3050a32d20c8c0e301b20104bdf85e703460cd40c884611b8e12141428cba8323038c06c85e70346038c2678825117e207ca528335008206a40c88dd28353038c07980d90082040437a9887050a32d44dc8d3d067a44f20d1c041171e000c82b8461104a2f944de8bfe81e7038c06c80f3034601046db85b10566014c080828b0b8a45ac8d190f50bce3b020d1c0d901c601044cb97bf0516068c01385b31bed068e02097bf132e5fd42fe81a3050a33120d1c041132e0d4a079c041132e32246dc8e4106a627ca071c041051636d406c97bf051603640208c851c7e301c19a968f1042232c40f880f104e20743e488230f7603a40d48e3301c656d471686431a9a22a419e9443140635ca071c0410516301c19a80d9190a07b40808e3d0b8a356c7bc8107011f452c32a8127011d033e2608e8e80d30acc8d190bb230a043c87a405389420a1406782b300d210d407b8103093e038c106833f0dae1bdc13382fd00a5038e24f82cd019f01a421a82850372085412580f3085e0104080828b01d2091c0d18313093e1c9410280cf1876188426680e2840b127c10686d7048e040c0808205307a12a417640cf80d21c9402097bf01e611841d7828b019e0aac0778527112e224c42494a51aee16cc1f942ab8e4a621c6dc85b30e2633ba067c0412f7e01a423090c5310e033c3f841a381e601a421a8419008204040748c8f0866276c38988df0346028c3cd881907020e0c1a5844b1912283c817424780d210d40dc804105160024b45872505de0814518826105560e34676826b17450856034843504cd038e87980e323050816020828b175a081468c8cf519d632642d98288840b0a2cc128ced17463a1c67040898b66036cc1880888323033c476418997d62e245e6976b17c904be40b82ec81e703cc1898101051604bc759910e825f04048d1810101e6090487b40f381e601a424f8435085e106408080e90312617c8d190bd21ee461c03e812f056639546b441898e0e03ce080914c81b717ec2fe8cc2819f17ec2fe8cc080d303cc020849101e6040424f80cf067e040c36286d709420114009806901b6242417d985e81b7004c0798045093e128436b86c5019e040c020958d067e01a408093e501b6110c074816f05f60d7c38a844f318e43b486882db231101a618980412b1a2aa4080833f06260104145818913323444c2a85b3060201a4169872083130594c5e86ef29f6248a0b2c95b15562412067c0f3067a04040098165019e61520b2c0f3067a12840228313008219d40dc829d092a1304b55816500060e8c6a0871f063d0596080801302ca011421680cf0e290596067985e81e70104ac68013008a003c24f80f30f96391c1428495042903ce08080410026122c86f80cf850a262a020c46b02ca091c1458c1b019e11ac07981650082033c07e84650202131447a859715cd05960b280cf01fa11ac0798ab882cb0104067828508ca11ac080828b000605946cb8d8f0b66452c2e281892282130cbf3416583ee059465e8df901a627847008191294a207c69284c31c210646aa389b904365bdc6a2416583ee04cc41288bf090a1bd465c4041819e0a1407e846508d60404145850b000632cc6e08d7f1b92034c0fb82053076133c2cf85ab14c2208c413881f098601043dd8861294a370cad6954704e6053c10d8083213a44fc526816503220542285c50b098a033c07e899f1571142e23580cf01e5141e4ba80090ce112e630f8027117a51f46c842058516000c6598d7f1b9217f447140cf898a0a1407e846508d604041a38349056614a425c85071af60b744e48205019e4752102c72506920acc14585c5040a03a453082670be6142c64d81b70092260c2ec82ff06c1142e0918d67157a068c4b1893c8a0f0a2c2e280fd08ca11ac07481b904ce17cc8ea8a610246359c5d88cd08973128424f820d8202023c1a44189898606220b4c28b000628740b487bb104612e46ca820d1b2d0566453815880df01bc282c4a109c1140e2218a6e815f464405791568a0315b410c42b98572070a27fc2d522ad13f65438009232501be03784e1093e46448ab9193178a434c87788d10fba22dc24a8d2a89c7392c48d406f89c201bc71c894e89c34a4c27093910482459c017933c89c319b48b34255812a29fa03dc07b29a609520bfc4fb02fd137e624812d19d510ce21990aa89bb0a2c0378d0f125d085610a826689b30d7413344d581625e3a236c1e300050d468e2819d26610b666a5831d1b4105262b689ce817317eca4e95ac802f005c90540098d9a4c8400386cd001215342a980b92a7d002623685750d9a1a14159849f0cda002420c90ef1d82459a004cedd0b161b342c68009092e382431682d90292647426342d98d9a5b6c16c85f32802099a16cce090c5a0d44704866d0c5a184c251849f04ca0b645e29191223e2b448b3446d8d9a00642e24437a7ee46421e4d63f08d904fe1329114803304fc2c88725000e0064abd8603079104fe09f84370e490f26003872d07910d4624f84a30e8a0d4200cc0192af512f631e954884a307f4ab48ea112a506a6370876503ee05dc1be84f3082a404c25e82510351) (ReplayFast.packedGroup 6 0x5972081c4bf1bb904065ae8b390ffe2c4a07cc0c701f103f6aa380f9850e329207bcf930a0a434a079c4bf1bbd03ae5988b2b09d62ca2074c2af0562070c16a82bf24e502e65188a1108ae0e3205ac70f0291023e11d911080b7109c9e5403f805a01bc04780b5075e56f4017828501f2106401f802d1366246c02d948f0b0a5c6205ac08f007e0ebc01680e901f256f40178285123656ec56f8e53322a5b2c2a582b901225a5441b879f016a18a40cd81532bd6098c47e40b5ad2a20dc3cf802d01d247141a880a2811f023c05c80b501d60a2c0168009231e298432a86d109f903ae0168436817300b4877808f00120ebca4391570caa13f4502991501222474af5913305663952047c02d21de46448c99157007651443ef883503b2463202cc3af00dd014e1d794b30ad6159400493d08083583448d402d8516010402980f301fa05ec075802d062602e42fa84c12b1a113c02c8121143a000c560808f126616cc25c4059817205ec020958d0c16113c02c8285020603f407980530202175448f8c8d075502e601680f305160104259817b050a040c07b80fd00b2014c080835f0172051c0ed85d514ee247c0db83aa8173040c02c80f701e60a2c020802d09660d7c07e8053020202e409b81478206016407b80f30516010401684b306be03ac362833f02f607a418883c3322a3fe209bc02d00b257f4189817b01fa03cc0208101028e05a4093816f02ca338a05cd15f08e24542016c05301fa05ec02c802d12aa475402c802d02f60104ac680eb01fa014c080844d01721b4c09b40b982f60104ac6844f089a016401680fd00a6040409b8059005a0c5c08180f701d615fc298828500120fa4319835d0ba900b607e8053157205ec02080b92b1a110c01680eb0d821b4c142810301ee03f40298101051603a450e8003011e24cc8a690ab227e00d4c639143078607a40a397171b2a121465d40b982f60104080828b0172023c3ec893281d701644da932106920104080828b01d505ee02c804102020a2c0bd817f03120d2499080ea831313040bd417f898226d20bdc00700a603f4020817b087e102c2638461050a040c07b80590202099cb928a6f03165e94b5581cd055a19140f484990d3a056c66e417b88c2014c07e843f095a17520b9cc95172e04b460a41378c522b9c4aa40cf819e129a087c4df17ad03ce02c80f331320d22079c7250cfa0164c4c89b500820404145817b01d724948a540db9472338206cc333155102e602980fd1571023e70590c51b2d0166c4b828500b10226be78dbe80b3016406c808f01720224862876d00825efc06d8523112e226446a88bf008203ac65785df1b1503ae2d883a50e6e245a06dc0412f7e0a2c505846101e61f3427c80db3061022605c808f00b2036402097bf11ea043c0758a0b12e6118445480f3133e2a5427c808881d7036402c808f0172043c02097bf0eda014c0808523113222fc0b989a1067628dc6df80eb026e103a0b9cb97078e2f6a087c337066a259c617950a8173016406c80b9021e0cd40b98b9d2c2a2dfa0b9c0b9021e0cd404780d900825efc02c85fd02e6000cb3e861d2af216cc52941738bfa0cd406c80412f7e016423081732af2542c2d98e7714a505ce19a831d032a6094507862111520fd4a8985d10f6a2eea087c0b901b20104bdf808f00b2014c080810f0bfa05cc0bf861d0312118407984f90bfa1db42919579112608fc2d994a52a8e36020c4cd55024603ac0014173821e02e4047805901b205cc0bfcbdd04d6294a0b9c0412f7e04dc27c80f2826f17f430e834b0eda148cabc8893047e16cca52887b04ea551c13881c7049623ec3f695a31b09043e05c831301b20104bdf808f00b2014c0808c1519622e5c27c8323193e1a740758ca105420d9c3328c8e81d7598444a88cb293e13e41bb80eb0d221b8c2a787af29b2179404a8c81285d02e606c80412f7e023c02c80b9021e058c09b8bdd090a2e720b1d0c51b1904de135902f1961043e06c84f9218a03ce5c38c1504d6310205cc059011e1db406c80412f7e148c44f8829113222fcbfa80b9172e177c0c440b980b2023c3b680d900825efc291889f10525fd444b87bb01721304a2b8d82817309acada84c11951023e02c80d900820a2c04797bf01de043c29188970f7603cc05c81932b6a13046d340f380b20a2c04780ef01b20104bdf810f0a462254a4f8313148e04dc6de8bd9189605cc0b18953024e19ec07982e882e71a741458c3b2e0a0a8439f8994826f0a2ca8583351a29043e1458bc9218a0cd452b8b9081e70a3c1508c3b01de149cc1288931b7a312c6ae880f20b5038e6f78c5b17ce362419a976a811f0a2c2e2805912ee03640808a150172038c0798dbb0f9a0f04047940a81e75dac0f28c8a81c736f40f28e4281730a2c541405981b2010408080e302fe36e402c84611b2a179c6dc8c491b2a13ec8cf4059808205fc6ce80e31b721d840798285195601641898cdb1b0e16cca4688bd11722124a5295612a8e204c6d240598082367465580fd0566040402c914d01a61d84020810101d2361c2d9948d017242ac45e810f207501660208d9d1956034c2fd876114e22f5c53680d918925efc029833d0a0e34cc02c8137029a1fd410e87f70ff652942e6909d0bce201c43088b902e605dc17a82f9097a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc3168287163e551c10d995881ab018c020803f01aa1aa43b5899f03da118c0818afb16a207dc692809d103e529441187bb007e551c10d95b52dee2d4a081c76b00821aa44cf96a90d52267c0fd8d2510461eec23180c917c256d4316810283db00fc5ab8be50c22079606381ec83b3532c0208c591ba62c6422f8dc68243532c6e040d580c600fc06a8b5b098a2d5a06ac06303f603546f48be531320cd46f58c3f0eca079206ac0d50082118c08d84c501f7267c0ec40d583f60354031804101f6267c6f48c5d08d2118c09081d90c4e1e9c08888251aca0dbc1c940fb81aa018c3bc80fb03d61b6c2628b8c83d718b402040fb898a2f9462c84c10656053c6ed40d5807e010406a869d133e1a9c263846303b21dac0f5868703e22bec5a980fb101507c60fd80fb1a51076601f8b5b1be2293c6eb40fb8caa286a06ac69d133e1a9c26387490d0e046c1108d3713e219542518d290386035462e4063a18a018cc4c899e80c7076407d87790d3a4314189862900c65cc207dc03f0ee207acb0a851b16262e2419a86110326246447780c109ce03ec4c341eb83d62d720f6c2871969048662e8dcb0242375a0f5c1fb17d6294c1ad41e587360724af141d9933e43120e6c4690081072e0fa8bcc82070dd4071c4bf1b9d01ae0e580e300d600bc098406b8206379c6c4806b18b662040e680e381c637bc0ec81031bce01ac6f184eb2a1636220ecc1cb1b120dec67b838f3029072e01f81031bce01ac6f181cb1b9211ec274918c839701ac0e581d9012a02f473341d98206379c0358de3039637bc2758d8901c6542c1bd981519ed038e08180e31bcd072e0818de71b1201ac0e5965518b662040e6d89719ee0de4a8541cb8206379c6c4877100d6025405e8c5b3102072cc178ded1ac619cc72641cb820636240358de318b662040bb832d312e33da0dfc02d08f5040e2628ded1b122f9c4cf8103035307dc692947d1045068e0f89013082a0df4212873c80d706fc2628d89037e068c6f7811b18b61bbc5f384bf1bba37b403582bb19ed068e0df84bf1bba068c2628d8917ce37b43af814f067210740f541a397ce072c6e481a918b6026c0d18d88839707340e58dee839b55740df41cb835236243b281bf1dd23754064861117cd06fe6c481a91bce1dc470f81bf1bde31c41b8837b1ac633dc80a86fb302a5e3465b80951a7e0a5a0dfcde70dde22446f681e517cd06a601f8b588347316c0fb87650dfe31c41cc8827007e2d641688dc92ba6068c0648dd4834707dc3b286ff18e20e6441387c918b6399c7748de709f24944ac78d628337583479c89f8831310ac01a83af012a086c87381890516456c14a819b222e09dc56389431afe134c5a78cb301ce172c7e6419b8a7606462519160831310ac04a821b04ce092c13b8cbd22ae00b45b280c704de1fec3d480f103ea000a0acc159266a00bc8ae417f8162119a0b7d559128505664ec954f26e9044e10083ba81ef0b6419283371a5d03d622f94d6816b5634020405b807e01ca020c05b0cda010202dc06f075e03dc309805b073a05fca1b80f480b7016c95680f700b64f3c8c8806f00760994309915705ae02d42e7911e81eb4ac494492b30e1e1a3a02dc06f022603dc04f80f500b600bc01d86130d1e4642089c0f701ea016c5208ec081ef002402040f5808219b4877405b80de109c14580732321010602092af26ea016c16b82d527a6128c92c405b80824f4403780f5262a184c957803b00b62b5a07ac041255e09940b7409f82b2044a020c287008205bc0cd80f721a603dc04f84190b3e02540c880410312184c037911f140a128401d85cf2c1a03d426940f7813e02ec2cf802f09c5027e0cd859f01ee0f7404f80811569027e0d781ad013d03de0cd8191008206242cf828b0c2603dc03790d3223e2a1c1d7803b0b9e02c4269846722fd03de2cf8d1701ed066e020823d034606a416a86cf033506a604092ec833701bc02083af012a167c0cd41a380de0ebc020859f012a28148ab960d05aa066e07a961083230994020816f82fe01ba020c16f008243ba0b7c16f00de3ed436790ee82df0624132926f0b9e184c0b7920f0a0a274c18a818882df049c2cf90ef0312099493785cf1356184c017928102de13848dc819082df00bc0b7899e83230c54269418980de4ac42cf835502fe02048c8417f826e010414383af031205fc5438a052322434cb06842b037e13fcaf5417f82fe00240209192831305fc02084a3232505fe1d794371d820b5c8ab80418cda01020bdd61109c10106017804100dd05be3bc96e4808305bc14383af008202420b7c13702de05ec1d787991eda0904c3f417b89ba13820b7c287026e05bc4d589c70c2601bc01a984b076e20dc41887e1115e05ec0bf92b12502134c42d85ef0a6a4a7c37f85b70fd6246c35486af2d9656ec9599705145105feaf5891b056629040e595bb11e66424514417ba55e4d34203830c82df184c09b816f006a01ba0b7c06f30960edc41888af02de51349e892b104824d3a0b7d26f262a09049844165934211da09bc165026e47d20b2d1b102ca01bc8d883af02de1f7c41a94370e9905be03791b10ae60ebc1ce821882d3514405a87dd0a7230d20b2c2d7239d04de09b91b0828f01bc1d78440826f00248f890b5048200bc8e241218136) (ReplayFast.packedGroup 6 0x7b601f8b6e83cb00fc5a441d9807e2d7a0d9c03f16c5069e01f8b66834700fc5964197807e2bc20c8c03f1609062601f8b0082d700fc57a4121807e2c2208ac03f16f9044601f8b10820700fc5774101807e2dea07fc03f15f103f601f8b4281f700fc5a340f9807e2d2a073c03f167d038e01f8b4c81b300fc5b440d7807e2c0a04ec03f1689023e2608d828097437c004914f011e43e2016c957085a25fa010c11509a900168af800522a2035c856809d02b2455c2b0915b085a008421791550b9a00b402591610e1a17c4456849d10721e448ac404b800a4544252802d81ae0b2c11690a522ae00148a88021085e45542e690ad22b610b47c387970f3e20e445a879128c2456424d91608043035c856915b085a00141f39150800b0ebc06b90ad013a455c4ed983d000a0acc8af915b005a00840c49117087e645c13b915302de455c04e83af01ae42b48af8021222e10ac01a81590aca0edc41688310f0622bc2ad84d30bde458429a86ff0b6e1aa4514948f0466012c17d8503115500b604e9157307a035c856802d0c260954039911681af457c87380d7013a455c132911701b2106421a915b22a200ec06d916101c60b2c0738ec1227a044c15982c3307a1bfc0cb912c81c7439c8af8265222e036420c915722b610d48a8819101b700ec386811281b3455c0aa915122be035c04e815901b2456c2138a6081b3439c8ab815522a200ec8af8265222e173c309835922b5035e04e80050566439c06b86d122c20b6c16282cb225a02c4bfd40d781ae439a04ec09d21ce1b6406bc0e72279027699091568043173c0ac91510aca10ac01a944d09a622b40b78943107245547b9859a800b455c87389db307a457c002802104d209dc88b94bd215a05548af81590ace454401d96d911ca1f7c8aa883502de0ee2010d15f02b2439c2b39157007e0bfcb068021215a549c3ed88af0cba455404e862f0c4e0ecc06b8419085e250c4ef40d784ce024e0498a76813b01cc1334021a2ae5834010915f02aa45444ef842722b500868a98155004100164ed915f02b2439c2b3983d13ae455c01f86130b4616c403991172e460274134827f01ae05f406d80e301b229240029155073e0e848a8880122a5038e8af86170c2a159c73880ff0dba1afc8b098bd0c6a06cc506800481b700fc3d0881f01da3edc59140d98c7a18ec896865322b1035e4ed815913ae60f487385670c2616cc8af86150c2e168c2d8809d04d200fc0399723215a445c8ab80d7067a47cc8a983a101b200162e7820b0fa61f443eb87f3000a140206cc0db01b244b206dc2dd05be0b2c8b0865b02aa454206cc6390cf6458206bc269007e184c0399723215a445c8ab8e71068e0bc417d912d01ae0364320863d01fd03665249155086205fc165803702120d0a06bc03f0f42207c0768fb71695027601f8073101a455a039c2770519013e03981310e4a002403981cf0516013c7c196590dde0f24a4486f10e4a0a1cb5c8321158e08c40318333128663744a380d70e3d01ce0718724809f1c94004804f01021b3c3ba80072f7a19f42ce404f81c61a0414384190eea59641e4963f0de25cbc00480f500e6013c4d680bb015a128c190859b0c26036411c809d31ba251c4a282c901b5036651d80e906360362027c007086a013a071c681001201cc1a440db872a2b5a06ac481225d01ce0058673138e62f200ac62d0029018e01f8063013a010423484631b022cf45e680c9039603c43d287a1294a01cc18987a3293e21ec42c87bb1afe1df431380d51b1a0a1c652909304e63614125896f1aa623e4620841d02d5035608d8c4101aa036c12981a70dde3612039c03f00c62cf4020809d08c6360406481cb01e21e84a5280730642086c07e40d58efa1a0466b89e91b0a34048458d52813b038c1898063007e2cf46c3809d082204c406a40e380c62f34031803f167a072c6c38c211b16626406acd8d0ec6559c01f80f91679027601f8063045e310459e8041013a2c64a658d7f08be360204ec063179a31046c380410f4a1e9c3dd88992cc255ac6c68d8b0c5a16a42248ce080c700fc03180d50626038c110809d16ae31640ec87a7104a0e4c1cd837917420cf467a409d807e038c11080d5062601042348463013a04040f681030f4e20941c98d2504c20cf407d41039632532c6294101813a01042318469007e038c11080d50626040434e833d020604441c988270f522c640904111880a2862081c03f0442314c60f94cb0f4e20941c984050549040606a989706910276020846308d200fc071822101aa0c4c5898b4f16a204040818b5b1a4a209c430955d16aa424c04e410395f60c4c34e833d164a0de41c988270f92189c12981110dde2ce45aa84f106e504062348b4f15f62c4c3be82f116ba415c27d882703461f245aa81010d3a0cf459283731672189ca39410196aa2c4c5ae9057104621cc57d834916b60acc25f8b532d2e11f440196ab0201038e03180e3007e2d5c06a831302060d24c4c8deb03ca30fa081c06301c600fc5ab80d506260cf46f481e50aa9038e06a83130082118c08d8103098a0d2407d876b01c628d40d4c0953029038e08180d506260104231811b098a03ec0648be10352038a0f6cdc1149e3732081c0d5007e046c5ae876506262bec0fb839b103e5294020846316a2)) (q (ReplayFast.packedGroup 6 0x5242098093029207e4032837500b6128424f82ef059a1c946168c8e82930194049805b06422b1c0a494d703be05bc0f9800112c601d4573839083e7019402d809306ea0c84563828706660004190865700ce08ec4da819b098d077e032806301260dd400081df1572018c5db41df803234ec18e89328293024c02d8321158e1de43178091133e0092049c149050e0194303874f012600520e8c393104e1ea4862831f2c1606ca0a4c06503d605241ba849082bb2754b184149808201940f58375089a0c4c02d8001068e018c57380d5850e00648628cbb0366296c70640c5800234e2032c5f30029013e5498348808b0004c0a403b89ee0b1a00bc0c501e10056133800180b607ac000400b840a36346c58d830d2a2f32000c015009e07540e8804100160004263804500760bfc05a83470692075c353973b0162005c31783db08b6019425b878b0621013e01d80410016000426383470692005405a804f06a20a1c0cd815c809f000400a80450082002c01d804f06925cec1a380b500c6005c14e8075158e615200bc4c72e125ddc22683d9055d005602280410016000401d83492e760acc1a384c7009e106421880bd0176077c00a97092eee0b4c1ef82ae802b228c545819509b60b82000c28700760104005846906920acc18b8045009e000414680b104ca0354c958375002e005400240d583e601d200bd85f0b36251a00ac0170a560dd43be86130e26005425f8580802b63744a285cf0291000602084690076002c1a483470a560c5c0028375008a013c1328351002a5fa415089c901aa63744a3894500ea00040d082ad0d49005614d878d05720d2c38f85b5002a0f3a1a8d2a706210c5e01d800b00c60d1a01dc317008a00944cf802503d60c8456398dd0592251c13289450c2609048b5803b15ae109c8ce4045808a10d4020423ba3e60ec2109d0a7084a43b20dac02d12ae108c9a4413f84e209dc05e82668227405413840e780b6009201ad54f004b453487280e7004a452c8a780350386235c3ee88b7036a044c8558033000a1c3c0b485b10a65009601a81b5229e044c8558033228a009489f821322921d4c7c49142822745140128155227d039e012849f227d00d601284a1227d00968a683af01ce45248728025009600d4aa640e7a292109c8728ac9000a1c4c089813e806b0b5c0024025804a184c01f8266804b2884855913f21ca2b4c88a8035322e0014012889d2291009689f88b3116a20d43f0904928a20ccc004914e8033000c6bf80191b321314012401981ce08ec6c8813d1b1e00942da95f72d62365c3af83750032366a11dc4bf004b000c0738d9503fa00946cc98791841009600180e71b2a07f4c4c8d9b0ec6009472488991b1e1e9c07880c7194e0a1c6bf8d951b2e06fc3ae966e80f70d44670810519da16cc11d8ce117460414676989919e21d841a9884b117e523464a84c519d609449b599370c360fcc03d80c30bca179c0c7844486a708ec0828ced313233c43b088992d3a13146754351936a05f40828ced047633845d182a78b5e1d9c08788c511ba634a087c7ab0f8255f40e498c4820b043c082417388be010209dc6270081043e11d8ba319c201042318ce5027a12fc673410599d6041411d8ba32d3a22643d3957d0476031c1438c94820b1da43b1817d313233c203dc287183a2e8c676810500f61db4ab5966112da05f467883a919d10416082822119e213e4087961680f7072444c87a719da1db45d195f319da08ec28d80ed033a11cc03d410f91321e9c078823a820b08ec5d19899054e05f203dd7bf021e2e8c11d89ef13d633c4095812900da335427c9529112a527c5c2835102e633a412c97231d3501b627c9529112a232ca4f8893101e227c3b183872d7a416c0ba92510dc6521404b87190c7201b4082807b02750d4611d9015170a05ca03dc0c500f50d3613781bf085e4f9a06dc42701b5012605b8048839707ec0e541d3808209c200fc1d3003d06ae1be81aa816707d4059434b869a0ae21a1c7050ac50ce61598446865b08441b2418595120612083c339020d0cae19a8870853310c414c43258e1e45ba18bc00b00810c56317840084ff179c5ec422b8caa012a0f4c1d703d105fe1158270820b0e2c063810480e717ecbcf403984fe09c200bc039072a005a01fc03f00e5049601f817e81d700fc07540b9807e02e2003c007024907fe01f81fe833f00fc0cf42e1807e0b82188c00718fd075e01f81d6861b001c20d4221807e088217fc03f159d0bf6003897a844b00fc11242f9800e2ed217ac03f072d0ba601f841085b700fc6a442a9807e0aa216cc007157d0b4e00389c0850300fc14042d1807e2b12162c03f15d50b0e01f8a10857f00fc52242b9807e2c3a158c007134d0abe00388c8855b00fcaea42ab807e0daa068c03f01a105c601f817081bb001c06e42a5807e4ff214bc03f2f550a5601f8b32851b00fc7c1428b807e4a52142c03f1e5509d600385a484e300fc146426f807e11e2103c03f040d09ae01f8b0684c700fc48a4255807e2442129c03f1255091e01f8926847f00fc590423d807e2cc211dc03f164508e601f8b24846700fc5954231807e2bca117c03f15ed08b601f8b1c843b00fc57f4215807e2d02106c03f1615082e01f8b76840b00fc59e4201807e2d720f8c03f15f5) (q (ReplayFast.packedGroup 6 0x28cc06e81c0816705546af8175189a2f6c0e281c701f264ac09380b2827b2f6c7748da1031603e409e8d8a831712fc6d44155ac6e062c37d84e507ea36fc1b480f901aa092c12c8caf29861feca5288611172560c47f8da11dd20062003c497000d01660aa805883ab077c2da81d483bf2fac52980f3840207d40b18deb00d636343b789e501e5058e5298162827f10fc204813a8003000409f41138002044a01cc001007105fe000817e83bb00041a641d98002306a01fc001007d01ae000806a83af000423641d580020ff20e8c00107a50636000818c839f00040f1419f8002067a0e6c0012f7507060008224837f00043e641b5800234520d9c0010ccd015600080548363000433741a780021b2a0d1c0011549038600080e083370004bd94195800228520c3c0011e0d05ce000968a81df0004077416f800230ea0afc0012fa10526000828a828b00042e24141800209c209dc00104dd04c6000826a825f00046bc4123800232b208fc0011b3d04760008c0c820b00040f241018002068a07bc001189503d60008bae81bf000469a40d5800236ea068c0011a3103160008db4817f00046ae40b9800236ba05ac001020102860008e2e8127000471e408d800229d2045c00114f1021e0008bd8810b00046d340718002322a033c001037d01960008c0e80c700046de4057800238c2027c0011c2501160008e3e808300046a8403d8002390a016c70f02b1006e00d803d3132625c011c349136a009200dd899312e0d240168131003e1c94004989704ca010400d8023010e022c05684af030e55cc25580e91246323a020c02d0262007c39298972c7e0994c4c8041008a047c611992f1c6e081c08e404594760c6c012404184561c92016c0710102015c00097bd0449007e39280092cb61bb433e9637312e046c3bb989908960d244da805b21be276c11a8968803b080cb074015800209fc5ee400f84ea0c22000c1eb0082005400f801d005a003c22f9897008a5efc0008d4f0282149c14a88990f4e532c07b40018002039a00ac00101ce00540278045003d013e02d8001005a0074031804f00ca165c0424065801e117cad380f480c72bb4563801d133e00b403a84951da2131a027ca8b0676065201ac09330bd000600e8001068d0056c4b801e800300d400f800f0002013c1508063077a0efc00a87eb1345018e0078001155a10ea027c01d005a131cace8ac7005a0074263815f006a003c00089d1088100d6016801f003a00041438267098e1a9c0af981503360c544d482070bba023200fc01f006a0074016894a806b007c00e802d001e010422f859b1846003c020845f0b36007c03186270c5e07ac0008725009e0bec1838305062a019c01a843f00ca175cade98772ca2105a033c51700021364229404f8e4a003c020845f0b36007c03181eb003a00b4027931d0dee0c041818e532ef60192027c00f0082117c0008035009e10fa032c00f0832000430981c122fa250cc6e894700ea2214a284035805a0104007845f064e00740be810500ca0cdc01a98951461019600780011d0606e2027c001050e29bc13340359c72001200fc041003a0d0418d8034803b0004133801d03d61de4000804f04ee007c32b8066803f0074000801f009e07ac05080650b36016c05a89468143007400080a0816b007402d81eb000a0194027859b000202d43878713187206e425291a0816b016c002804f313200b405c833f05f60c4c05a86d1058102d668e8104809f007402d989903d604ec3bc800121be02e4027833f0e9202d40a240b9808a007200fc063302a0cfa00ec28700ca00740f5813b32121de400080b900ce1b1400f826705020d840f440b9817e00740f5813b3212019433986d1093e02e403182612d96276a05cc59b005a553c4ed82c9017102fe062801d03d61de433d80be818b00740f5813b32121b1419e81d70ef20004143826706c21d1a00ed89903d61de409d81cf21be1d3c3628065001e1304062833f1bb2007416c83bd2b2d03160f581cf018a01a4c2f82b330aa1aa400784190c262152062c1eb0da211ba05ac8170bba50ec14381e6803b0f8c4c7801d0c660d7400a40938e1e01a687c8c65234901960b9800e805b0734007c065000201a48ea849f005a00bc250800f00d207ac49880c4801f131405a80650ef20104313800100b601a448f800f08b6037c0ea802d03ba05bc04984a10d8a0c54368989904ce00140d89619021a188409780b981720412034c069098a00641748003005a0c4c0688349218a0744681837b3132383a068c019000600b418980d1067a431470684db03650346016801905d203440918003062600041a3989901aa1dc41978fde81ab350c4fa8e0e81a3000c0168313054a01a400c80d1067a431406a81d131320df470740d5937600b2068c02d062600640c7806901aa034441187bb00060c7c0a78559098233fa06ad899075501a606a802d068e0d2401781eb00ca00040318149034e16d40344149888600b41a38063016a0064001813d09b612fc70140d5805a006400181eb062605241ba80d48293076426d8dfa805b016c016802500320cd4001402d80ca052400081b5005a4d4a0b7c065001e4f9c05a414980b601040328001123e004c48980938002084c87b406580b6024c1908ac70292019431682f28293) (ReplayFast.packedGroup 6 0x2f5c0fa8d87316232ac066831319b628fc057c0750d3a004423a800b00b62b2c00c8067015e127ca4340cd8b66016c012810f109a23141f883f3310a0f141d78173233a1c3461c409182ae056c1888fd4810301bc215813680ff186c2f380e32c26313a01dc1fd007501d60058075020a031406a818702ba021a03ac00b05d2016c0df814500fe36dc07c8d8b17b65d7c3b68fe72bb209444ea8caf231e468c1e28127062623d403384c71e72077420c872500e901fe005807f01f6265c6c382a717ad01fe040807b0016057c174805b037e05142939831112e1cdc46a8979133e23d415f875b00fe463c1e2806713f63c02040c05b05660cc41a4802480ff002c0a2875b078a58c444b88492ef20ebc0488067083204ecbdf82b3037e64dcc1698bb018217d432a845b019a1c944b98692801f020407f400b898a007c0a281bf001636fc0078db100fe0064277805b233901fe0058d8b020603e400f8dbf0ec206fc0a2805b17b6463c0fa845d0cc2368200ac5e7049d002e02d800b037e0514081801f097e128c080919d234a1c348d1400b837e051486c80150676009487a8037234615b41a482b304321f7c41a800b00fe467200ac1bf028a040c00f8bcd231e468c00a801908ba2f4425f989f17a5004eb4181408017016c00f800b020616cc00981d92339004e08185b3002603cc1f98849117a212c46c806f08ba2384c4285fb0e1a2f4433c84c51b4103ce08185b3003e038c5ee83cf00de032422e8da28027040c00c806f002603cc2d983f3109a21243d588bd0c32040c00f80e301da10b4c4240f3803e002e25f84c5037e002a009c0190206007c8b48013191e467c8ce83130bce16cc0798bea82071314043810503a2007c03180d5032a06fc3af9429097e0212080cbdd01c657dc6d540ff80ee050207ac42d081903ae09d83fb00cd03a6173931d00f5035e0a1807a80eb051403a83330d4a45f438681d50e2245aa069c2e501d201ea066c13b0812019a04dc5b321e9025e16682ef00f5020e608801f181101ce07f8083012e040c04d9897041a0df4039950b032101ce2628072813701cc04d84c50321026e04b810301fe01ec1bc80832a1501ce09880ff0ede020c04b810300e6035c090809b00f60a5c1bc97990356083400f94b10321026e04d812101fe025c03980d7020606ac82b408380e6035c04b810309da13cc0c8801f041901ce09880cd041a1d8403981970bfa132404b810304aa098c075819101fe08841be905724420a24413881f0bca179c2f18861294a203c0018ee9043a034c13996290496020c3f69549045e1b7c0bc863d06ad03ae09880cd041a01cc0cb80970206598444c88bf0bbe07c2039c073041a033600f81910dde025c0818891024203fc1ff989700f501ce0399015045d01ce0f88097020601cc27d81310bce0ddc83788eb117e62140984073819a064400181f1098a03340c88ee9043a025c0818131024201cc462882920ae03fa066c0970206585407f4097819a03fc17480eb012e0832075c1f1019a06440988601313212ec0904097819a064404b830b00f5033600f820d012e01ec09880ff06f6131409082970cb23edc41188d51c7607c204bcacb012e026ec4b820c812f000c066819109ea04c42f380ff012e026c44a88cb052208bc0a1867b05da0a840dd816a819b007c10684c5013704c400185e702421d840a1809b012e5244066409b828604c400185e7056603fc3b08203325612fcb0780d7031208bc277868b06e20a4494582cb013623a4085842911e2235435840cd8262179c07f819105d2025c27a8161113e28241b888290caa08bc17682a1052a51ea04dc1310ec206f407f409782620644174889a80f701ec04b80cd098a026c0be84db01e90336066809b012e007c0fd80eb02fa068c4f68b1709b6075a075c4c5012d033604d81fb012e007c07589ed066a1dec07a876f02023ba422e89fd17662eac0e98b81019a1052080c0f501362e943308ba881d7025c262834901cd026e04b84c5052e08c403d817d020204cc6898238812f046c0a08097313201ec118809b025a08fa04dc097013640540758335032504b619a8097013601ecc4c97910479025e04b814082570a7c22d409782366264095809700f6026c86283352dc104ae80a807b025604b419a8940825b01ecc12809a8257431404d411b82fa01ec04d89ed3129025e04b811b013654a444f882900f61c5c83a8899117e1e9c44b884903fa18a407880ed0186046c26785b3310a09345d981cf07e6063c2f28444812f026c08d9529113e20a403d8717313227b2036d529112a527c0fe806d02561eba018c5e70bc61794a9488951196527c449887b10b260ac74d86e12fc656940188129012e536428e8637118e20e443287d30f023d8c24483d11da9046e03d80f513ce026e51f809a81a32b8cad240b3885657aa04dc05b19ea03442d9823301ce01ec0a0876f03f623bc42f8d0d0436121c00284933132252c1a2408998ba31544058b88801f03e406a81551abe04f46cc800f189a0f846df86ef0576003c6268155142601ec07c813d1b32026c0f780b3097e36a45ed814f025a06943e387bb02cd003e09e815501aa046c0448421041206042478203036e64acb2484d5008602ac1fc8785266e003c18d40dd8302080c0db992b0272)))) (q (q (ReplayFast.packedGroup 6 0x44fa01dc25902dd00c6005816f0362476461e4019869203fc09c8930802f00c401d801911ea131c00b830c807700c4005832900f62b2c18984bf00ce016c47a987903a6510c245948704520a8c188403180160ca403d8019062623d40489815061e24e43a881c08033002c19480d6802f08a40a0400b8016626403a400b80c2002c077803b00a65efc4b98523112e1eec00c80170172311c6d98a6514d200c40e48bd50196059c0b6887900f6049c0ce812906260c8c0368d3102a63562018d9370171005e03080ef0016014cbdf803b12e6148c44c87a70032005c03c801700c60184077800b00a65efc01d89730a46224c43d80f72b4a0fd400c88990f4e2254a4f88970f760234030808b0a4a02fc03a84c1010e02141c480f128ae3fc403d80c10626037c15097150255005e00c806101de002c02997bf007625cc2918899117e1e9c449887b112e2124a01801700620f1403e805d188232940688d8080fb1984064957d1799017607698850b660fcc2158bc100ba20b421c95a48063014c030803b12e600c402d91768063018400580532f7e0064b2080ef007625cc291889310b23b5400b9403112a527c03a86a9127636045288c4114aa32942438bcd0a1228f41c48030802f018400580532f7e005cb208162802f018403f8053189e03bc00597bf007625cc29188990f4e006400b88bf00fa19840b1407d878a2a040778da327ce0fd43fc84cb0dca1b9c2d585a30b660f5200cc0e3020a0184077800b00a65efc01d89730a46226445f807d0032179cc42820480fb014c088806101de002cbdf803b12e6148c449887b013a038cad283f5020a226445f807d040a177c11693e7078a590203ec07d029201d203ec41900760274029811100c203bc00597bf12e6148c449887b01c656941fa8105112a527c03a81d300de10f4a0d8095042a3a6cab882c306fe1c3c33d8ec1256501e6a65811e80a700ec03080ef0016014c03c801900ce0fbc037851f1126226443d87a7117e01f40828063017207f407680f1083e071cad1407db10a179c21580ed01c501e6029800b031e00ec030841900f2069c16d98c10b66225c44c993710921e9c45f80c307e603b4630988480f31064029818f00760184077851f112e226442487a7117e01e405c8db3013a16cc03e80ed326e0fcc061844480f30184154841900a6063c02e80bd00b642e202ec06101de147c44c87a7112e212402e810500c61b84a6580f1023e03040e380c70186281c09183f50c1e116c1e283f107da16b4222405d80c203bc28f8899117e224c43d80750b666214c1885fb00ba094c12380e3014601f43cb8839190e3c0c1fb847f098203f202ec5b3306217dc2fd851f113222fc2658897109264dc1f981c70186281cb1286c720b9014e005818f007601840778075040a01ac0e581630a8e3614c6086e11126500c42c8ca50102106405e8053027601e404785e300ba081443c806a80bb110c20c8099140e417442b879f00ba3e1a04cc1c7326d023e78084a1273901f62d585e50c3501e6102806b3182226445f80790aca15ac30d4079840a01ac37081cb031e01e443c405380de04dc029807982a201e403e8a068103361403582050032019c7538d812cde24ec557407f80c6038c6588b85318100ee03080ef011e07f401d8527112e226442487a7117e03b404a8081188203dc2d983f300fe0262040c08f00c203bc0fe852711321e9c076809501e2072444b87bb028202040628063010e27547f88e950626037c057807a8103002c00c80670102016c8c840c58016023c03080ef03fa149c44c87a701da0254062813b028d0316047806101de07f429388990f4e05040c080f10392030444b88730c1e56e412b847d078a5904258848d1b05023e03080ef01c605040058061020a08142d9808f0032179c27a9550811f081408282e929e260c41e280c480770184077800b031e0aac01d810501c60b14b308899117e023c00c82050b6653c42ef95a9078a08b4062c5fb033e564c10a408f81c604140c780612982044c15c403b80c203bc724800b0556149c01d889900321e9c07880c7011e018c6d18cb108124f9c0ef83c50b6653c2047c00b055601d403080ef0a4e22643d380f1018e03b444b88490076006404780c500de03342d983ed02460f140cf40cd827603bc15585271126203c0c78ca50c1e067cac784c11aa614240cc86e30505031604a809981320062047c06109f201d4077800b0556149c44c87a701da025407880c70076006472480c5011e04ec04c806e811f0aac29388990f4e03c40e480c1112e21cc01d801904ae0f14a78806b30621cdc25a808e818b17d4804811f0c1e048a04cc00b075e04fc220406180ea002c07d80c5019a063c1558d870b6662646dc80150ec2006433098b11b3a32ac06a80990812563c0cf97dd09820184132800505d610fa04cc0fb018a0aac6dc8761316232ac3308d9d0b6629c45368dad311605dc37080f309ae5f8c1fa93e7078a0fc442688490f5622f400b80ed310a238404c8f030bca178c2fc82930f1e120c3e740f38ec219842d9887f1102212443987a7117e0fc41f9801701e203b4c4288e1039217945e085f9105a1e0c64381e107ad0356b37959328360f146d683f507e2569443e8846819b002c0628075189262646dc876101f6) (q (ReplayFast.packedGroup 6 0xa34007826500f6004417680430306006cb0881b112b1012e008805b225e014c417916e806f016cc2f871501660172016d8510281008e1598022805300a403d402b8832004402d802b04ca02b405d803701a603a432a8009094a013415989db005a012caf5800f02820accb6c87d7282e004402d826900be47cc240894700a2251201bc02b04ca008c01b80590832016c00282b300221b447608061a25e45b488c890722dd00de015802308320acc00795eb028a00f405e801102820d1c01b805d0452029400d8508806f10d4037402b802200ac03080e911a600da030c07b00560094014c0030051009602d82410049011e194800a8057106402d82670056008c159803f2bd6011c030989903be013c02e805300120c92030c2b32bd600fc0a2805c808f099c01f802b00b6005c023989900ab65640ef4047802e099c011803f0056004402d814104b60974005803d0e2a0d1cace80470caa0b8c2bc805505fa06740488088808f005c008805b05da003402381df1a6e0be2011c07b0006008a015c2670832004402d800f313200ac01f814104b209ec00580050066005c00480e107ca0bb453e81270882018406e80eb033d018601d82b9070a1e32019c05b000a0acc354871530be00cca9387df0fb622bc03082e30f5a0152030c05b30be01a4006820f28b900ae007807b00221b4400186f68053004410f80090055008e008805b000a0b5415e90c68023004424f80230006008c03d810d0079008e008805900b6008c16e82df0022005c07f806900aa617c38a80f530a9008e00884a110da0042010c18d073500460148145002200a40308023005200440104061802200a403d86d900b62ff416b804a80471c0c0d940118052004415989af0db2003c0bd4011802200a40a298990016016c00280250ba20df415a951280230a84014814100b6051400598990022001450780248023051434e801108ea008c133403d80b60012014c03d005201ec0a0805b067e0becc1e82d514ce015408c831909aa0eb202ac05b00a900a601e8029068e0b7416f814112e240540674029807a0acc17d833d0052017201ec061000600f2030c03500c1018e340850880c30184159805b005a61144ed8c8f2db258448f987dd001e45f445b86a90d850186159805b005a5844760800f08322a1c1da806680bb016c6094055874e4362029c05b22d9013e02d9150809b000c04b8009007900860048020807b016c03d82cf03860b544ed4037801200d601682b30cf600a2016c05b00a500ae15b8aa68053003cb084027854208440ed8362804709dc1e540218006025a00bc1730942002404b401597862ef4b0a8b82801b00d4c1e4003802a128400b800301d6019c05e813b08a2010c103864a80070034026800d002e128403d81270946000c02182d1015a085c3aa4003888250dc392809f01b2013c707876d04a2000a006c0170942005403d89ff001a50dc00181270946595404f80d9009e383c3b68250801b010c0d681af016202ac00682172631005e00f8015098a346c03d800f002d005625187250282008c00a87b9040e05cc25084a300b601ec35581df32b209f401080fe8047050400a80270046010c03b402782820054251805b0046010c392802917f9008e251833900f50056250805b00f6128c00a81730d561c9400bc01300090056251805b00f600540a280e10282061408c8785299209641e583f904cd005602d84a300f637d431480248027077c1bd800a801f008c009805b001e007c0a0800b002a0cd40128347002e16cc0ea800506fa0dc4038826d025d005e02d80230016003c00a8335004a0d1c178801303ee007c0c6814104d20acc0a2885f234643d410d802b004e00f400b811480570cd40fb839b10461eecada81ed002e0282013d1a32b3a0b7c002870f2349005e0fb833510be238c05486310b0e549c1118226802b007c005818d00b6146c0a2805500e6020c08e81fb0cc230048c7845d000600542f38b93002e2c5a011c05b001e05142da8023234a009c01291a321ea0504005834704d200ac016800b00e6007c757806480570bc43b58025020e07dc46b8d250fae208c3f187fd0f76235435d816d0d6e44dc0a5868905f6089c8864027801e016c00f80268047016c007801f0046009e002800b002e5d141be8164804716d400982b300b6051401282e305be468c87a800521b244dc2b68037021208643ef87b3006e04d40d0919c8027016c011400f80b6004c00785b5028a5efc0058027132e3494411914b10920d2415990f5028a016c8c7806708323b041f940278056002a009c00f0b6a0514005815f002e016c17a88270f5200941a490f5002601cc0d480ec802705142da801700b600941a482b302b2468c005815f05ea208c46a81711fbe3de435b80370e6e236c0b4400f8282003c049800b032a4312007c02704d20514009805d0626003c072813b1235003e00583350652265c10d85b3028a5d7c44b88990fce1e9c45f800f310a01cc0768245297a4492009c027028a09dc009831312360c4c13b814508b1009e00581ff03f6082a009c14504ee09ec13c85b30016004c3b7839b218a009c58b8d7502b2208c413820b0bee0dc41b688490fce1ea41f9824901da10acacf405d8b6601d43b7839b218a13444118e230fce54dc07240539cb2) (ReplayFast.packedGroup 4 0x16cc01d8041036a02d4133929d012a100c3de401180f6001cc1e8141001e0d1c00b80630e4a004200bc2a104b20f3419640078012050403d831300ee016400b8001000e0cf4c4c91f331ba01ac0ef89bb00ce24cc2f392b0800f050403d807700b2001c00bc0090436002c1898285002e0cf48f998dd00d65fd441187e70035005e0078017039a1efa00cc265017a0394ac68a04800f050403b80b7015602c41a3802d00320ac417d8006803700241898242802f00241214011801206c487a4009802e002401282b30051002600d801700220024074401b80f6006c0108017094a00d2010c0170022034a00dc017002203a200bc05b004601ec00b86d10db2006c034985f30aa00841328059069e036c02e402180f61b6402d985530be1c5421680328037004436882ed31320cf401580ff007204e40218125055a1d3c146849905a6097ca638236802f008c007801b002e099402c804c802f003c02d8021002e002499087e512ea08643ee9437116e57ac025804e804300dc24f807b00220faa00dc145004601ec01f826700b2004402d801b0162012417680ab0162004401682b1000d006e01e802300f600fc13380590626004400d868100160d1c110817f004200c43418116809b0134004801100b65844030804e809b584402e401b8056))) (q (ReplayFast.packedGroup 3 0x247808016801b0024101801f21ce0acc00181b9003a24e402c90ef31ba3c0414c80a708a900060088019000e1314009800d307a00040334013b132004a00cc00900226264003801921ce0024005809b033500660089899000e0acc1308004802f019c877401192c2001e0178006801b00249444007801201ec189800b000e617c00880170da20cf4c4c800d00d2077c87a85b30082019405a929d029a4314c6587b7008a1cac40284c305ee015c147863906560bb41a183c50162128457340178022001c0a0807b001e005c00c9814802f007c02a4011801201ec003983d02820c4c00886d1067a626400681df21ea) (q (ReplayFast.packedGroup 1 0x40738335063a016c002800731321e3400a8003001100060b980008013009c03d4007856a01ea001c2590281000601780070032000400682b30006) (ReplayFast.packedGroup 0 0x6000402380e680070004001800f133e039a001c4c50016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36780 : (runProg 6 (evenMask 217) (s36780,get4 s36780 0) p36780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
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
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h4 h20 h40 h76 h82 h84 h86 h88 h94 h96 h100 h106 h108 h110 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36780 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R (R Z6507 u40 40) u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),Z4412,Z7035,(R u79 Z786 79)⟩,⟨Z1893,(R Z5034 u76 76),Z1893,Z1893⟩,⟨(R u63 Z2826 63),Z5804,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3738,(R Z6660 u110 110),(R u1 Z212 1)⟩,⟨Z1167,(R Z4549 u96 96),(R (R Z7231 u40 40) u82 82),Z1167⟩,⟨Z2096,Z5185,Z2096,Z2096⟩,⟨(R u106 Z3010 106),(R Z5998 u4 4),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u88 Z398 88),(R Z3898 u76 76),(R Z6769 u4 4),(R u88 Z398 88)⟩,⟨Z1375,(R Z4745 u76 76),(R (R Z7393 u110 110) u118 118),Z1375⟩,⟨(R Z2371 u42 42),Z5554,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3182,(R Z6125 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z648 79),Z4130,(R Z6857 u4 4),(R u79 Z648 79)⟩,⟨(R Z1525 u22 22),(R Z4907 u76 76),(R (R Z7730 u94 94) u118 118),(R Z1525 u22 22)⟩,⟨(R u49 Z2596 49),(R (R Z5709 u96 96) u100 100),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3317,Z6244,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R Z6543 u40 40),(R u65 Z27 65)⟩,⟨Z934,Z4452,(R Z7100 u40 40),Z934⟩,⟨Z1932,Z5106,Z1932,Z1932⟩,⟨(R (R Z2885 u24 24) u40 40),Z5832,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3765,Z6708,(R Z270 u22 22)⟩,⟨Z1262,Z4606,(R Z7266 u82 82),Z1262⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5443 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u127 Z3057 127),(R (R Z6024 u4 4) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3996,(R Z6787 u4 4),(R u65 Z450 65)⟩,⟨Z1401,Z4814,(R Z7587 u94 94),Z1401⟩,⟨(R (R Z2476 u40 40) u44 44),Z5585,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z6155 u110 110),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z690,Z4166,(R (R Z6880 u4 4) u110 110),Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4967 u76 76),Z7767,(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,(R Z5730 u96 96),Z2652,Z2652⟩,⟨Z3392,Z6283,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R Z6575 u40 40),(R u65 Z65 65)⟩,⟨(R u20 Z985 20),Z4496,Z7129,(R u20 Z985 20)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5138 u96 96) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u49 Z2930 49),Z5871,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,Z3830,(R (R Z6731 u4 4) u82 82),Z300⟩,⟨Z1295,Z4676,(R (R Z7290 u82 82) u118 118),Z1295⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5484,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3105 108),(R Z6060 u94 94),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u106 Z503 106),Z4034,(R Z6820 u4 4),(R u106 Z503 106)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z4851 u96 96),(R Z7650 u118 118),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2525 113),Z5619,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R Z6184 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4322,Z6972,(R u15 Z728 15)⟩,⟨(R u106 Z1758 106),(R Z4989 u76 76),Z7816,(R u106 Z1758 106)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z5753 u100 100),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3439,Z6402,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,(R Z6623 u118 118),(R u65 Z127 65)⟩,⟨(R u86 Z1058 86),(R Z4530 u96 96),(R Z7167 u110 110),(R u86 Z1058 86)⟩,⟨Z2060,Z5157,Z2060,Z2060⟩,⟨(R Z2989 u42 42),(R (R Z5964 u4 4) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,(R (R Z6749 u4 4) u82 82),(R u79 Z343 79)⟩,⟨Z1324,Z4720,(R Z7332 u94 94),Z1324⟩,⟨(R Z2343 u110 110),(R (R Z5532 u96 96) u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3127 63),(R Z6095 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4080 u76 76) u96 96),(R (R Z6838 u4 4) u94 94),(R Z562 u76 76)⟩,⟨Z1493,Z4870,(R (R Z7693 u94 94) u110 110),Z1493⟩,⟨(R u49 Z2542 49),(R Z5662 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),(R (R Z6208 u40 40) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4364,Z7001,(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R (R Z5013 u76 76) u100 100),(R Z7850 u110 110),(R Z1812 u100 100)⟩,⟨(R Z2750 u118 118),(R Z5779 u100 100),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3496,Z6456,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3577,(R (R Z6518 u94 94) u110 110),(R u1 Z8 1)⟩,⟨Z811,Z4416,(R (R Z7042 u82 82) u94 94),Z811⟩,⟨Z1899,(R Z5052 u76 76),Z1899,Z1899⟩,⟨(R u127 Z2841 127),Z5810,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3745,(R Z6667 u118 118),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),(R Z4558 u100 100),(R (R (R Z7241 u40 40) u82 82) u94 94),(R u88 Z1218 88)⟩,⟨(R Z2107 u42 42),Z5189,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3023 63),(R Z6006 u4 4),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3934 u100 100),(R Z6773 u4 4),(R u1 Z414 1)⟩,⟨Z1388,(R Z4749 u76 76),(R Z7427 u40 40),Z1388⟩,⟨Z2401,Z5558,Z2401,Z2401⟩,⟨Z3190,Z6131,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z659 79),Z4138,(R Z6862 u4 4),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4911 u76 76) u100 100),Z7745,(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z5714 u96 96) u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,Z6254,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R Z6554 u110 110),(R u65 Z31 65)⟩,⟨Z960,Z4460,Z7106,Z960⟩,⟨Z1942,Z5112,Z1942,Z1942⟩,⟨Z2902,Z5854,Z2902,Z2902⟩⟩,⟨⟨Z275,Z3774,(R Z6715 u4 4),Z275⟩,⟨Z1282,Z4618,(R Z7271 u82 82),Z1282⟩,⟨Z2189,(R Z5458 u96 96),Z2189,Z2189⟩,⟨Z3071,Z6030,Z3071,Z3071⟩⟩,⟨⟨Z460,(R Z4006 u96 96),(R Z6792 u4 4),Z460⟩,⟨(R u20 Z1405 20),Z4821,Z7596,(R u20 Z1405 20)⟩,⟨(R u108 Z2497 108),Z5597,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3232 63),Z6160,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z694,Z4174,(R Z6894 u40 40),Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4971 u76 76),(R Z7781 u40 40),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2658,(R Z5741 u96 96),Z2658,Z2658⟩,⟨Z3397,(R Z6288 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3654,(R Z6588 u110 110),(R Z87 u82 82)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u24 24),Z4504,(R Z7135 u118 118),(R (R u20 (R Z996 u4 4) 20) u24 24)⟩,⟨(R Z2001 u40 40),(R Z5144 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),Z5914,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3845,(R Z6736 u4 4),(R u15 Z309 15)⟩,⟨Z1299,Z4690,Z7297,Z1299⟩,⟨Z2295,Z5509,Z2295,Z2295⟩,⟨(R u108 Z3109 108),Z6068,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z513 15),Z4044,(R (R Z6825 u4 4) u110 110),(R u15 Z513 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z4856 u96 96),(R Z7665 u118 118),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2529 113),Z5627,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),(R (R Z6192 u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4334,(R Z6980 u118 118),(R u15 Z735 15)⟩,⟨Z1771,(R Z5000 u76 76),(R Z7822 u40 40),Z1771⟩,⟨Z2700,(R Z5758 u100 100),Z2700,Z2700⟩,⟨Z3456,Z6410,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z139,Z3701,(R Z6631 u40 40),Z139⟩,⟨Z1129,(R Z4535 u96 96),(R (R Z7181 u40 40) u82 82),Z1129⟩,⟨Z2070,Z5162,Z2070,Z2070⟩,⟨(R u106 Z2994 106),(R Z5978 u4 4),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z353,Z3876,(R (R Z6754 u4 4) u82 82),Z353⟩,⟨(R Z1337 u94 94),Z4728,(R Z7343 u94 94),(R Z1337 u94 94)⟩,⟨Z2350,(R Z5537 u96 96),Z2350,Z2350⟩,⟨(R u63 Z3140 63),(R Z6102 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4092 u76 76),(R (R Z6844 u4 4) u110 110),(R Z588 u44 44)⟩,⟨(R Z1497 u94 94),Z4875,(R (R Z7698 u40 40) u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2546 49),Z5676,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),(R (R Z6218 u82 82) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4374,Z7013,(R u79 Z757 79)⟩,⟨Z1817,(R (R Z5019 u76 76) u100 100),Z1817,Z1817⟩,⟨Z2774,(R Z5784 u100 100),Z2774,Z2774⟩,⟨Z3512,Z6471,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R (R Z6528 u94 94) u118 118),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4422,(R Z7047 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,(R Z5056 u76 76),Z1919,Z1919⟩,⟨Z2855,Z5814,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),Z3756,(R Z6691 u110 110),(R u65 Z238 65)⟩,⟨Z1236,(R Z4576 u100 100),(R Z7249 u82 82),Z1236⟩,⟨(R u106 Z2116 106),Z5418,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3035 63),(R (R Z6014 u4 4) u110 110),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3973 u76 76),(R Z6778 u4 4),(R u1 Z424 1)⟩,⟨Z1393,(R Z4757 u96 96),Z7452,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5575,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3196,Z6138,Z3196,Z3196⟩⟩,⟨⟨Z676,(R Z4146 u96 96),(R (R (R Z6867 u4 4) u40 40) u118 118),Z676⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4918 u76 76),(R Z7751 u40 40),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R Z5719 u96 96),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,Z6264,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,Z6559,(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z4468,Z7117,(R Z964 u84 84)⟩,⟨Z1954,Z5118,Z1954,Z1954⟩,⟨(R Z2906 u118 118),Z5861,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u86 Z287 86),Z3814,(R Z6722 u4 4),(R u86 Z287 86)⟩,⟨Z1287,Z4634,(R (R (R Z7276 u40 40) u82 82) u118 118),Z1287⟩,⟨(R Z2211 u44 44),(R Z5463 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3092 u44 44),(R Z6035 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4012 u100 100),(R Z6809 u4 4),(R Z482 u42 42)⟩,⟨(R u20 Z1409 20),Z4825,(R (R Z7636 u40 40) u94 94),(R u20 Z1409 20)⟩,⟨(R u49 Z2510 49),(R Z5603 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),Z6166,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z718 u94 94),Z4182,(R (R Z6910 u40 40) u82 82),(R Z718 u94 94)⟩,⟨Z1724,(R Z4977 u76 76),(R Z7800 u40 40),Z1724⟩,⟨(R u20 Z2665 20),(R Z5745 u96 96),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3417,Z6311,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,Z6600,(R u1 Z103 1)⟩,⟨(R Z1044 u22 22),(R (R Z4513 u96 96) u100 100),(R Z7150 u118 118),(R Z1044 u22 22)⟩,⟨Z2010,(R Z5148 u100 100),Z2010,Z2010⟩,⟨(R u113 Z2956 113),(R Z5956 u4 4),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3854,(R Z6740 u4 4),(R u15 Z318 15)⟩,⟨Z1303,Z4700,(R Z7305 u118 118),Z1303⟩,⟨Z2313,Z5519,Z2313,Z2313⟩,⟨(R u108 Z3113 108),Z6078,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4062 u76 76),(R (R Z6829 u4 4) u94 94),(R u15 Z525 15)⟩,⟨Z1455,(R Z4860 u100 100),(R Z7672 u40 40),Z1455⟩,⟨(R u113 Z2533 113),Z5651,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R Z6198 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4346,(R Z6989 u94 94),(R u79 Z742 79)⟩,⟨Z1785,(R (R Z5004 u76 76) u96 96),(R (R Z7830 u40 40) u118 118),Z1785⟩,⟨(R u49 Z2712 49),(R Z5763 u100 100),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3464,(R Z6434 u110 110),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3716,(R Z6642 u40 40),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1151 u24 24),(R Z4539 u96 96),(R Z7196 u82 82),(R Z1151 u24 24)⟩,⟨(R Z2077 u100 100),Z5167,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3002,(R (R Z5985 u4 4) u94 94),Z3002,Z3002⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z3880,(R (R Z6758 u4 4) u82 82),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1341,(R Z4736 u76 76),(R Z7350 u94 94),Z1341⟩,⟨Z2357,(R Z5541 u96 96),Z2357,Z2357⟩,⟨(R u127 Z3154 127),Z6107,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,(R Z4106 u76 76),(R Z6848 u4 4),Z618⟩,⟨Z1504,Z4893,(R (R Z7712 u40 40) u94 94),Z1504⟩,⟨(R u49 Z2550 49),Z5683,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),(R Z6224 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4380 u96 96),(R Z7019 u40 40),(R u15 Z761 15)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),(R Z5024 u76 76),(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R Z2778 u22 22),(R Z5788 u100 100),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3524,Z6484,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,Z6536,(R u65 Z23 65)⟩,⟨(R Z889 u22 22),Z4434,(R Z7061 u40 40),(R Z889 u22 22)⟩,⟨Z1924,Z5102,Z1924,Z1924⟩,⟨(R Z2880 u40 40),Z5825,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z258,Z3761,(R Z6702 u118 118),Z258⟩,⟨Z1256,(R Z4588 u100 100),(R (R Z7255 u82 82) u118 118),Z1256⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5427,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3049 127),(R Z6019 u4 4),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3978,(R Z6783 u4 4),(R u65 Z440 65)⟩,⟨Z1397,Z4764,(R Z7571 u40 40),Z1397⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5581,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,(R Z6144 u40 40),Z3200,Z3200⟩⟩,⟨⟨Z685,Z4154,(R (R Z6872 u4 4) u118 118),Z685⟩,⟨(R Z1630 u24 24),(R Z4957 u76 76),Z7758,(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),(R Z5723 u96 96),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,Z6272,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z6564 u118 118),(R u1 Z44 1)⟩,⟨Z969,Z4478,(R Z7122 u94 94),Z969⟩,⟨(R Z1972 u110 110),Z5134,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u49 Z2921 49),Z5867,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z291,Z3826,(R (R Z6727 u4 4) u110 110),Z291⟩,⟨Z1291,Z4644,(R Z7282 u82 82),Z1291⟩,⟨(R u108 Z2223 108),Z5473,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3097 u44 44),Z6050,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z491,Z4020,(R (R Z6816 u4 4) u118 118),Z491⟩,⟨Z1413,(R Z4839 u100 100),(R Z7642 u94 94),Z1413⟩,⟨(R u49 Z2518 49),(R Z5607 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3242 63),(R Z6172 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4314,Z6922,(R (R Z722 u94 94) u110 110)⟩,⟨(R Z1736 u42 42),(R Z4982 u76 76),Z7807,(R Z1736 u42 42)⟩,⟨Z2678,(R Z5749 u96 96),Z2678,Z2678⟩,⟨Z3433,Z6338,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R Z6615 u110 110),(R u65 Z116 65)⟩,⟨(R u86 Z1051 86),(R Z4518 u96 96),(R Z7155 u40 40),(R u86 Z1051 86)⟩,⟨Z2028,(R Z5153 u100 100),Z2028,Z2028⟩,⟨Z2978,(R Z5960 u4 4),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z334 79),Z3862,(R Z6745 u4 4),(R u79 Z334 79)⟩,⟨Z1307,Z4710,Z7324,Z1307⟩,⟨Z2338,Z5523,Z2338,Z2338⟩,⟨(R u108 Z3117 108),(R Z6088 u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4072 u76 76),(R (R Z6833 u4 4) u94 94),(R u79 Z551 79)⟩,⟨Z1471,(R Z4865 u100 100),Z7686,Z1471⟩,⟨(R u113 Z2537 113),(R Z5658 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),(R Z6203 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4356,(R Z6997 u110 110),(R u79 Z746 79)⟩,⟨Z1808,(R (R Z5009 u76 76) u96 96),(R (R Z7838 u110 110) u118 118),Z1808⟩,⟨(R u113 Z2739 113),(R Z5774 u100 100),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3489,Z6448,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3724,(R (R Z6648 u40 40) u118 118),(R u1 Z199 1)⟩,⟨(R u88 Z1158 88),(R Z4543 u96 96),(R (R Z7220 u40 40) u82 82),(R u88 Z1158 88)⟩,⟨(R Z2081 u100 100),Z5180,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3006,(R Z5991 u4 4),Z3006,Z3006⟩⟩,⟨⟨(R u88 Z391 88),Z3884,(R (R Z6763 u4 4) u82 82),(R u88 Z391 88)⟩,⟨Z1366,(R (R Z4740 u76 76) u96 96),(R Z7375 u118 118),Z1366⟩,⟨Z2364,(R Z5549 u100 100),Z2364,Z2364⟩,⟨(R u127 Z3165 127),Z6118,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4114 u76 76),(R Z6853 u4 4),(R u15 Z634 15)⟩,⟨Z1512,Z4900,(R (R Z7717 u40 40) u94 94),Z1512⟩,⟨(R u113 Z2575 113),Z5705,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),(R Z6230 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4400,Z7024,(R u15 Z765 15)⟩,⟨Z1879,(R Z5028 u76 76),Z1879,Z1879⟩,⟨(R u63 Z2811 63),Z5793,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3540,(R Z6494 u94 94),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R Z6510 u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4413,(R Z7036 u118 118),(R u79 Z788 79)⟩,⟨Z1894,(R Z5047 u76 76),Z1894,Z1894⟩,⟨(R u127 Z2834 127),Z5805,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3739,Z6662,(R u1 Z213 1)⟩,⟨Z1181,(R Z4550 u96 96),(R Z7235 u82 82),Z1181⟩,⟨Z2102,Z5186,Z2102,Z2102⟩,⟨(R u106 Z3011 106),(R Z6000 u4 4),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u88 Z399 88),Z3903,(R Z6770 u4 4),(R u88 Z399 88)⟩,⟨Z1376,(R Z4746 u76 76),(R Z7394 u110 110),Z1376⟩,⟨Z2372,Z5555,Z2372,Z2372⟩,⟨Z3183,(R Z6126 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z656 79),Z4132,(R (R Z6859 u4 4) u110 110),(R u79 Z656 79)⟩,⟨(R Z1526 u22 22),(R Z4908 u76 76),Z7733,(R Z1526 u22 22)⟩,⟨(R u49 Z2597 49),(R (R Z5711 u96 96) u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,Z6246,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,Z6546,(R u65 Z28 65)⟩,⟨Z935,Z4454,(R Z7103 u110 110),Z935⟩,⟨Z1933,Z5107,Z1933,Z1933⟩,⟨Z2891,Z5833,Z2891,Z2891⟩⟩,⟨⟨(R Z271 u22 22),Z3769,(R Z6712 u118 118),(R Z271 u22 22)⟩,⟨Z1264,Z4608,(R (R Z7268 u82 82) u110 110),Z1264⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5446,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3061 127),(R Z6026 u4 4),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4000,(R (R Z6789 u4 4) u110 110),(R u65 Z452 65)⟩,⟨(R u20 Z1402 20),(R Z4815 u96 96),Z7589,(R u20 Z1402 20)⟩,⟨(R Z2477 u44 44),Z5586,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R Z6156 u110 110),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z691,Z4168,(R (R Z6881 u4 4) u118 118),Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4968 u76 76) u96 96),(R Z7768 u118 118),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2654 20),(R Z5731 u96 96),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3393,Z6284,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R Z6576 u40 40),(R u65 Z66 65)⟩,⟨(R (R u20 (R Z991 u4 4) 20) u24 24),Z4498,(R Z7130 u40 40),(R (R u20 (R Z991 u4 4) 20) u24 24)⟩,⟨Z1977,(R Z5139 u96 96),Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z5872,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3831,(R Z6732 u4 4),(R u15 Z302 15)⟩,⟨Z1296,Z4680,(R (R Z7292 u82 82) u118 118),Z1296⟩,⟨(R u108 Z2274 108),Z5487,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3106,Z6062,Z3106,Z3106⟩⟩,⟨⟨(R u106 Z504 106),Z4036,(R Z6821 u4 4),(R u106 Z504 106)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z4853 u96 96),(R Z7653 u40 40),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2526 113),Z5621,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R Z6186 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4326 u96 96),Z6974,(R u15 Z730 15)⟩,⟨(R Z1761 u100 100),(R Z4990 u76 76),(R Z7817 u118 118),(R Z1761 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z5755 u100 100),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3451,Z6404,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R Z6624 u118 118),(R u65 Z128 65)⟩,⟨Z1075,(R Z4532 u96 96),(R (R Z7168 u110 110) u118 118),Z1075⟩,⟨Z2064,Z5159,Z2064,Z2064⟩,⟨(R Z2990 u42 42),(R Z5967 u4 4),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z3873,(R (R Z6751 u4 4) u82 82),(R u79 Z344 79)⟩,⟨Z1330,Z4722,(R Z7336 u40 40),Z1330⟩,⟨(R Z2344 u110 110),(R Z5533 u96 96),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3128 63),(R Z6096 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z568,(R (R Z4084 u76 76) u100 100),(R Z6839 u4 4),Z568⟩,⟨(R Z1494 u94 94),Z4872,(R Z7694 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),(R Z5669 u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),(R Z6210 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4366,(R Z7002 u40 40),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R (R Z5016 u76 76) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2755,(R Z5780 u100 100),Z2755,Z2755⟩,⟨Z3498,Z6460,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R (R Z6519 u94 94) u110 110),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4418,(R Z7043 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1906,(R Z5053 u76 76),Z1906,Z1906⟩,⟨(R u127 Z2846 127),Z5811,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3746,(R Z6668 u118 118),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4560 u100 100),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2108 u42 42),Z5190,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6007 u4 4),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3939,(R (R Z6775 u4 4) u110 110),(R u1 Z415 1)⟩,⟨Z1389,(R Z4750 u76 76),(R Z7441 u94 94),Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5561,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3191,Z6132,Z3191,Z3191⟩⟩,⟨⟨(R u79 Z660 79),Z4140,(R (R Z6863 u4 4) u40 40),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4912 u76 76),(R Z7746 u118 118),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z5715 u96 96) u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,Z6255,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R Z6555 u110 110),(R u65 Z32 65)⟩,⟨Z961,Z4462,(R Z7107 u94 94),Z961⟩,⟨Z1943,Z5113,Z1943,Z1943⟩,⟨(R u88 Z2903 88),Z5856,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u86 Z281 86),Z3794,(R Z6719 u4 4),(R u86 Z281 86)⟩,⟨Z1283,Z4620,(R (R Z7272 u40 40) u82 82),Z1283⟩,⟨Z2203,(R Z5460 u96 96),Z2203,Z2203⟩,⟨Z3073,Z6031,Z3073,Z3073⟩⟩,⟨⟨Z470,(R Z4007 u96 96),(R Z6806 u4 4),Z470⟩,⟨Z1406,Z4822,Z7609,Z1406⟩,⟨(R u108 Z2498 108),(R (R Z5598 u96 96) u100 100),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u63 Z3233 63),(R Z6162 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,Z4176,Z6898,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4974 u76 76),(R Z7791 u110 110),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2660 20),(R Z5742 u96 96),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3399,Z6290,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z88,Z3656,Z6592,Z88⟩,⟨Z1023,Z4506,(R Z7138 u40 40),Z1023⟩,⟨(R Z2002 u40 40),(R Z5145 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),Z5942,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3847,(R (R Z6737 u4 4) u94 94),(R u15 Z314 15)⟩,⟨Z1300,Z4692,Z7299,Z1300⟩,⟨Z2300,(R Z5510 u96 96),Z2300,Z2300⟩,⟨Z3110,Z6070,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z517 15),Z4046,(R Z6826 u4 4),(R u15 Z517 15)⟩,⟨Z1447,(R Z4857 u96 96),(R (R Z7669 u40 40) u110 110),Z1447⟩,⟨(R u113 Z2530 113),Z5630,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z6194 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4336,(R Z6982 u94 94),(R u15 Z737 15)⟩,⟨Z1773,(R Z5001 u76 76),(R (R Z7827 u40 40) u110 110),Z1773⟩,⟨(R u49 Z2701 49),(R Z5759 u100 100),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3458,Z6412,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3703,(R Z6632 u40 40),(R (R Z188 u76 76) u84 84)⟩,⟨Z1142,(R Z4536 u96 96),(R (R Z7184 u82 82) u110 110),Z1142⟩,⟨Z2071,Z5163,Z2071,Z2071⟩,⟨Z2995,(R Z5980 u4 4),Z2995,Z2995⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3877,(R (R Z6755 u4 4) u82 82),(R (R Z374 u4 4) u24 24)⟩,⟨(R Z1338 u82 82),Z4730,(R Z7345 u94 94),(R Z1338 u82 82)⟩,⟨Z2351,(R Z5538 u96 96),Z2351,Z2351⟩,⟨(R u127 Z3151 127),(R Z6103 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4098 u76 76),(R Z6845 u4 4),(R (R Z589 u4 4) u44 44)⟩,⟨Z1499,Z4877,(R (R Z7708 u94 94) u110 110),Z1499⟩,⟨(R u49 Z2547 49),Z5677,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),(R (R Z6219 u82 82) u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z758,(R Z4377 u96 96),(R Z7014 u118 118),Z758⟩,⟨Z1821,(R (R Z5020 u76 76) u100 100),Z1821,Z1821⟩,⟨(R Z2775 u22 22),(R Z5785 u100 100),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3517,Z6472,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z6530 u94 94),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4426 u96 96),(R (R Z7049 u82 82) u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,Z5088,Z1920,Z1920⟩,⟨Z2859,Z5815,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z3758,(R Z6692 u110 110),(R u65 Z239 65)⟩,⟨Z1239,(R Z4578 u100 100),(R (R Z7250 u40 40) u82 82),Z1239⟩,⟨Z2135,Z5419,Z2135,Z2135⟩,⟨(R u63 Z3036 63),(R (R Z6015 u4 4) u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3974 u76 76),(R Z6780 u4 4),(R u1 Z426 1)⟩,⟨Z1394,(R Z4758 u100 100),(R Z7461 u40 40),Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5577,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3197,Z6139,Z3197,Z3197⟩⟩,⟨⟨Z678,(R Z4148 u96 96),(R (R Z6868 u4 4) u40 40),Z678⟩,⟨(R Z1627 u24 24),(R Z4919 u76 76),(R (R Z7752 u40 40) u118 118),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),(R Z5720 u96 96),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3342,(R Z6268 u40 40),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,Z6560,(R u1 Z41 1)⟩,⟨(R Z965 u84 84),(R Z4470 u96 96),(R Z7119 u94 94),(R Z965 u84 84)⟩,⟨Z1957,(R Z5127 u96 96),Z1957,Z1957⟩,⟨Z2912,Z5863,Z2912,Z2912⟩⟩,⟨⟨Z288,Z3816,(R Z6723 u4 4),Z288⟩,⟨Z1288,Z4636,(R (R Z7277 u40 40) u82 82),Z1288⟩,⟨(R Z2212 u44 44),(R Z5464 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3094 u44 44),(R Z6036 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z483 u42 42),Z4014,(R (R Z6811 u4 4) u40 40),(R Z483 u42 42)⟩,⟨Z1410,(R Z4827 u96 96),(R (R Z7639 u94 94) u110 110),Z1410⟩,⟨(R u49 Z2511 49),(R Z5604 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),Z6168,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z719 u110 110),Z4184,(R Z6914 u82 82),(R Z719 u110 110)⟩,⟨(R Z1733 u42 42),(R Z4978 u76 76),(R (R Z7801 u40 40) u118 118),(R Z1733 u42 42)⟩,⟨(R u20 Z2666 20),(R Z5746 u96 96),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3418,Z6312,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R Z6604 u40 40),(R u1 Z104 1)⟩,⟨(R Z1045 u22 22),(R (R Z4514 u96 96) u100 100),Z7151,(R Z1045 u22 22)⟩,⟨Z2024,(R Z5149 u100 100),Z2024,Z2024⟩,⟨(R u113 Z2958 113),(R Z5957 u4 4),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3858,(R (R Z6741 u4 4) u40 40),(R u15 Z320 15)⟩,⟨Z1304,Z4704,Z7320,Z1304⟩,⟨Z2316,Z5520,Z2316,Z2316⟩,⟨(R u108 Z3114 108),Z6079,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4064 u76 76),(R (R Z6830 u4 4) u94 94),(R u15 Z530 15)⟩,⟨Z1464,(R Z4862 u100 100),(R (R Z7683 u110 110) u118 118),Z1464⟩,⟨(R u113 Z2534 113),(R (R Z5653 u96 96) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),(R Z6199 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4348,(R (R Z6990 u94 94) u118 118),(R u79 Z743 79)⟩,⟨Z1786,(R (R Z5006 u76 76) u96 96),(R Z7831 u40 40),Z1786⟩,⟨(R u49 Z2717 49),(R Z5764 u100 100),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3465,(R Z6436 u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3719,(R Z6643 u40 40),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1153 u24 24),(R Z4540 u96 96),(R Z7215 u82 82),(R Z1153 u24 24)⟩,⟨(R Z2078 u100 100),Z5168,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u106 Z3003 106),(R (R Z5986 u4 4) u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z3881,(R (R (R Z6760 u4 4) u82 82) u110 110),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1343,(R Z4737 u76 76),(R (R Z7351 u94 94) u118 118),Z1343⟩,⟨Z2358,(R Z5542 u100 100),Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z6108,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4108 u76 76),(R (R Z6849 u4 4) u40 40),(R u15 Z620 15)⟩,⟨Z1506,Z4894,(R (R (R Z7714 u40 40) u94 94) u110 110),Z1506⟩,⟨(R u49 Z2551 49),Z5702,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),(R (R Z6226 u82 82) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4384 u100 100),(R (R Z7020 u40 40) u118 118),(R u15 Z762 15)⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),(R Z5025 u76 76),(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨(R Z2779 u22 22),Z5790,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3525,(R Z6488 u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3604,Z6538,(R u65 Z24 65)⟩,⟨Z917,Z4436,(R Z7064 u110 110),Z917⟩,⟨Z1929,Z5103,Z1929,Z1929⟩,⟨(R (R Z2882 u24 24) u40 40),Z5827,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3762,(R Z6703 u118 118),Z262⟩,⟨Z1257,Z4592,(R Z7256 u82 82),Z1257⟩,⟨(R u106 Z2170 106),Z5429,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3050 127),(R Z6020 u4 4),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3980,(R Z6784 u4 4),(R u65 Z441 65)⟩,⟨Z1398,Z4767,Z7575,Z1398⟩,⟨Z2454,Z5582,Z2454,Z2454⟩,⟨Z3201,Z6147,Z3201,Z3201⟩⟩,⟨⟨Z686,Z4156,(R Z6873 u4 4),Z686⟩,⟨(R Z1631 u24 24),(R Z4964 u76 76),(R Z7763 u110 110),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),(R Z5724 u96 96),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,(R Z6278 u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,Z6566,(R u1 Z45 1)⟩,⟨(R u20 Z972 20),Z4482,(R (R Z7124 u94 94) u110 110),(R u20 Z972 20)⟩,⟨(R Z1973 u118 118),Z5135,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u49 Z2926 49),Z5868,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3827,(R Z6728 u4 4),(R u86 Z292 86)⟩,⟨Z1292,Z4646,(R (R Z7287 u82 82) u110 110),Z1292⟩,⟨(R u108 Z2224 108),Z5477,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3099,Z6054,Z3099,Z3099⟩⟩,⟨⟨(R u106 Z492 106),Z4028,(R Z6817 u4 4),(R u106 Z492 106)⟩,⟨(R u20 Z1414 20),Z4848,Z7644,(R u20 Z1414 20)⟩,⟨(R u49 Z2520 49),(R Z5608 u100 100),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3244 63),(R Z6174 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4316,(R Z6935 u94 94),(R (R Z723 u94 94) u110 110)⟩,⟨(R Z1737 u42 42),(R Z4983 u76 76),(R Z7812 u110 110),(R Z1737 u42 42)⟩,⟨Z2684,(R Z5750 u96 96),Z2684,Z2684⟩,⟨Z3434,Z6340,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R Z6616 u110 110),(R u65 Z117 65)⟩,⟨(R u86 Z1052 86),(R Z4520 u96 96),(R Z7157 u40 40),(R u86 Z1052 86)⟩,⟨Z2029,(R Z5154 u100 100),Z2029,Z2029⟩,⟨(R Z2986 u42 42),(R (R Z5961 u4 4) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,(R (R Z6746 u4 4) u118 118),(R u79 Z335 79)⟩,⟨Z1308,Z4712,(R Z7325 u40 40),Z1308⟩,⟨Z2339,Z5528,Z2339,Z2339⟩,⟨Z3119,Z6090,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z555 79),(R Z4074 u76 76),(R (R (R Z6835 u4 4) u94 94) u110 110),(R u79 Z555 79)⟩,⟨Z1490,(R Z4866 u100 100),(R Z7687 u118 118),Z1490⟩,⟨(R u113 Z2538 113),(R Z5659 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3262 127),(R Z6204 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4358,Z6998,(R u79 Z747 79)⟩,⟨Z1809,(R (R Z5010 u76 76) u96 96),(R Z7839 u110 110),Z1809⟩,⟨(R u113 Z2743 113),(R Z5775 u100 100),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3491,(R Z6450 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3733,(R Z6651 u40 40),(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),(R Z4544 u96 96),(R (R Z7225 u82 82) u118 118),(R u88 Z1159 88)⟩,⟨(R Z2082 u100 100),Z5182,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u106 Z3007 106),(R Z5992 u4 4),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z392,Z3885,(R Z6764 u4 4),Z392⟩,⟨Z1369,(R (R Z4741 u76 76) u100 100),(R Z7380 u40 40),Z1369⟩,⟨Z2368,(R Z5550 u100 100),Z2368,Z2368⟩,⟨(R u127 Z3166 127),Z6120,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4116 u76 76),(R (R Z6854 u4 4) u118 118),(R u79 Z645 79)⟩,⟨Z1513,Z4902,(R Z7722 u94 94),Z1513⟩,⟨(R (R Z2593 u82 82) u118 118),Z5706,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨(R u127 Z3296 127),(R Z6232 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4402,(R Z7031 u110 110),(R u15 Z766 15)⟩,⟨Z1880,(R Z5030 u76 76),Z1880,Z1880⟩,⟨(R u63 Z2814 63),Z5794,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3542,(R Z6495 u94 94),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R Z6511 u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z793 79),Z4414,(R Z7040 u82 82),(R u79 Z793 79)⟩,⟨Z1896,(R Z5050 u76 76),Z1896,Z1896⟩,⟨(R u127 Z2837 127),Z5806,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,Z6663,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4552 u96 96),(R Z7237 u82 82),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2104 u42 42),Z5187,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3013,(R (R Z6002 u4 4) u40 40),Z3013,Z3013⟩⟩,⟨⟨Z401,(R Z3930 u96 96),(R Z6771 u4 4),Z401⟩,⟨Z1381,(R Z4747 u76 76),(R Z7412 u94 94),Z1381⟩,⟨(R Z2373 u42 42),Z5556,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3188,(R Z6128 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z657 79),Z4134,(R Z6860 u4 4),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4909 u76 76),(R Z7741 u40 40),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z5712 u96 96) u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,Z6248,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,Z6547,(R u65 Z29 65)⟩,⟨Z936,Z4456,Z7104,Z936⟩,⟨Z1934,Z5110,Z1934,Z1934⟩,⟨(R u88 Z2892 88),Z5834,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z272 u22 22),Z3771,(R Z6713 u4 4),(R Z272 u22 22)⟩,⟨Z1268,Z4612,(R Z7269 u82 82),Z1268⟩,⟨(R u106 Z2182 106),(R (R Z5454 u96 96) u100 100),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3062 127),(R Z6027 u4 4),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4002,(R Z6790 u4 4),Z455⟩,⟨(R u20 Z1403 20),(R Z4816 u100 100),Z7594,(R u20 Z1403 20)⟩,⟨(R Z2478 u40 40),(R Z5587 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),Z6158,(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z692,Z4170,(R Z6882 u4 4),Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4969 u76 76) u100 100),(R Z7772 u110 110),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2656 20),(R Z5739 u96 96),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3394,(R Z6286 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,Z6579,(R u65 Z68 65)⟩,⟨(R (R u20 (R Z993 u4 4) 20) u24 24),Z4500,(R Z7133 u110 110),(R (R u20 (R Z993 u4 4) 20) u24 24)⟩,⟨Z1989,(R Z5140 u96 96),Z1989,Z1989⟩,⟨(R u113 Z2940 113),Z5882,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3832,(R Z6733 u4 4),(R u15 Z305 15)⟩,⟨Z1297,Z4684,Z7295,Z1297⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5504,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3107 108),Z6063,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z506 u76 76),Z4038,(R (R Z6822 u4 4) u40 40),(R Z506 u76 76)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4854 u96 96),(R Z7660 u40 40),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2527 113),Z5622,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),(R Z6188 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4328 u96 96),(R Z6975 u40 40),(R u15 Z731 15)⟩,⟨Z1765,(R (R Z4991 u76 76) u96 96),(R (R Z7819 u40 40) u110 110),Z1765⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z5756 u100 100),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3452,(R Z6406 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,Z6628,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4533 u96 96),(R Z7172 u118 118),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2065,Z5160,Z2065,Z2065⟩,⟨(R Z2991 u42 42),(R Z5968 u4 4),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z3874,(R (R Z6752 u4 4) u82 82),(R u79 Z346 79)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4724,(R Z7339 u110 110),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2345 u110 110),(R Z5534 u96 96),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3136 63),Z6098,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4086 u76 76),(R Z6840 u4 4),(R Z586 u4 4)⟩,⟨(R Z1495 u94 94),Z4873,(R (R Z7695 u94 94) u118 118),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),(R Z5670 u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),(R Z6211 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4368,(R Z7009 u40 40),(R u79 Z753 79)⟩,⟨(R Z1814 u100 100),(R (R Z5017 u76 76) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,(R Z5782 u100 100),Z2764,Z2764⟩,⟨Z3500,(R Z6466 u40 40),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R Z6522 u94 94),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4419,(R Z7045 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5054 u76 76),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z5812,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3747,Z6670,(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4568 u100 100),(R (R Z7245 u82 82) u94 94),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2110 106),Z5191,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),(R Z6008 u4 4),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3942,(R Z6776 u4 4),(R u1 Z421 1)⟩,⟨Z1390,Z4754,(R Z7443 u94 94),Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5562,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3194,Z6135,Z3194,Z3194⟩⟩,⟨⟨Z669,Z4142,(R (R (R Z6865 u4 4) u40 40) u110 110),Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4916 u76 76),Z7747,(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),(R (R Z5716 u96 96) u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,Z6256,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R Z6556 u110 110),(R u65 Z34 65)⟩,⟨Z962,Z4464,(R Z7111 u40 40),Z962⟩,⟨Z1944,Z5114,Z1944,Z1944⟩,⟨(R u88 Z2904 88),Z5857,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨(R u86 Z283 86),Z3810,(R (R Z6720 u4 4) u94 94),(R u86 Z283 86)⟩,⟨Z1285,Z4628,(R (R (R Z7274 u40 40) u82 82) u110 110),Z1285⟩,⟨Z2204,(R Z5461 u96 96),Z2204,Z2204⟩,⟨Z3082,Z6032,Z3082,Z3082⟩⟩,⟨⟨Z471,(R Z4008 u96 96),(R (R Z6807 u4 4) u94 94),Z471⟩,⟨Z1407,Z4823,(R Z7617 u40 40),Z1407⟩,⟨(R Z2504 u110 110),(R Z5599 u96 96),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u63 Z3234 63),(R Z6163 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,Z4178,(R Z6907 u82 82),Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4975 u76 76),(R (R Z7792 u110 110) u118 118),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u20 Z2663 20),(R Z5743 u96 96),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3412,Z6292,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3660,(R Z6595 u118 118),(R u1 Z100 1)⟩,⟨Z1037,Z4508,(R Z7148 u110 110),Z1037⟩,⟨Z2004,(R Z5146 u96 96),Z2004,Z2004⟩,⟨(R u113 Z2953 113),(R Z5954 u4 4),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3848,(R Z6738 u4 4),(R u15 Z315 15)⟩,⟨Z1301,Z4694,(R Z7300 u40 40),Z1301⟩,⟨Z2303,Z5512,Z2303,Z2303⟩,⟨(R u108 Z3111 108),Z6072,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4048,(R (R Z6827 u4 4) u118 118),(R u15 Z518 15)⟩,⟨Z1452,(R Z4858 u96 96),(R Z7670 u40 40),Z1452⟩,⟨(R u113 Z2531 113),Z5647,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z6195 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4338,(R Z6984 u94 94),(R u15 Z739 15)⟩,⟨Z1774,(R (R (R Z5002 u76 76) u96 96) u100 100),(R (R (R Z7828 u40 40) u110 110) u118 118),Z1774⟩,⟨(R u49 Z2706 49),(R Z5760 u100 100),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,Z6416,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3704,(R (R Z6639 u40 40) u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨Z1145,(R Z4537 u96 96),(R (R Z7191 u82 82) u94 94),Z1145⟩,⟨Z2072,Z5164,Z2072,Z2072⟩,⟨(R u106 Z2997 106),(R Z5982 u4 4),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z3878,(R (R Z6756 u4 4) u82 82),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4732,(R (R Z7346 u40 40) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2352,(R Z5539 u96 96),Z2352,Z2352⟩,⟨(R u127 Z3152 127),(R Z6104 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4100 u76 76),(R (R Z6846 u4 4) u118 118),(R (R Z590 u4 4) u44 44)⟩,⟨Z1501,Z4891,(R Z7709 u94 94),Z1501⟩,⟨(R u49 Z2548 49),Z5678,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),(R (R Z6220 u82 82) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4378 u96 96),Z7015,(R u15 Z759 15)⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),(R Z5021 u76 76),(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨(R Z2776 u22 22),(R Z5786 u100 100),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3521,(R Z6478 u110 110),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z6532 u94 94),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4428 u96 96),(R (R Z7051 u82 82) u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,(R Z5091 u96 96),Z1922,Z1922⟩,⟨Z2860,Z5823,Z2860,Z2860⟩⟩,⟨⟨Z247,Z3759,(R (R Z6695 u110 110) u118 118),Z247⟩,⟨Z1242,(R Z4580 u100 100),(R (R Z7253 u82 82) u110 110),Z1242⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5420 u96 96),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3037 63),(R (R Z6016 u4 4) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3975 u76 76),(R Z6781 u4 4),(R u65 Z434 65)⟩,⟨Z1395,Z4759,(R Z7471 u40 40),Z1395⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5579,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,Z6140,Z3198,Z3198⟩⟩,⟨⟨Z682,(R Z4150 u100 100),(R (R Z6870 u4 4) u110 110),Z682⟩,⟨(R Z1628 u24 24),(R Z4920 u76 76),(R Z7753 u40 40),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),(R Z5721 u96 96),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3345,Z6270,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z6562 u118 118),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z4472 u96 96),(R Z7120 u94 94),(R Z966 u84 84)⟩,⟨Z1963,(R Z5128 u100 100),Z1963,Z1963⟩,⟨(R u49 Z2917 49),Z5864,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3817,(R (R Z6724 u4 4) u40 40),(R u86 Z289 86)⟩,⟨Z1289,Z4638,(R (R Z7279 u82 82) u110 110),Z1289⟩,⟨(R Z2214 u44 44),(R Z5469 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3095 u44 44),Z6040,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z484 u42 42),Z4016,(R (R Z6814 u4 4) u110 110),(R Z484 u42 42)⟩,⟨(R u20 Z1411 20),Z4836,(R Z7640 u94 94),(R u20 Z1411 20)⟩,⟨(R u49 Z2514 49),(R Z5605 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3239 63),(R Z6170 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4186,(R (R Z6915 u82 82) u118 118),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1734 u42 42),(R (R Z4980 u76 76) u96 96),(R Z7804 u110 110),(R Z1734 u42 42)⟩,⟨(R u20 Z2667 20),(R Z5747 u96 96),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3420,Z6316,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3668,Z6607,(R Z113 u4 4)⟩,⟨(R Z1046 u22 22),(R (R Z4515 u96 96) u100 100),(R Z7152 u40 40),(R Z1046 u22 22)⟩,⟨Z2025,(R Z5151 u100 100),Z2025,Z2025⟩,⟨Z2965,(R Z5958 u4 4),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),Z3860,(R Z6742 u4 4),(R u79 Z328 79)⟩,⟨Z1305,Z4706,(R Z7321 u94 94),Z1305⟩,⟨Z2318,(R Z5521 u96 96),Z2318,Z2318⟩,⟨Z3115,Z6080,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z531 15),(R Z4068 u76 76),(R (R Z6831 u4 4) u94 94),(R u15 Z531 15)⟩,⟨Z1465,(R Z4863 u100 100),(R Z7684 u110 110),Z1465⟩,⟨(R u113 Z2535 113),(R Z5654 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),(R Z6200 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4350,Z6993,(R u79 Z744 79)⟩,⟨Z1788,(R (R Z5007 u76 76) u96 96),(R (R Z7832 u40 40) u118 118),Z1788⟩,⟨(R u49 Z2719 49),(R Z5765 u100 100),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3467,Z6440,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3721,(R Z6644 u40 40),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1154 u24 24),(R Z4541 u96 96),(R (R Z7216 u82 82) u94 94),(R Z1154 u24 24)⟩,⟨(R Z2079 u100 100),Z5171,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3004,(R (R Z5988 u4 4) u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u88 Z385 88),Z3882,(R (R Z6761 u4 4) u82 82),(R u88 Z385 88)⟩,⟨Z1362,(R Z4738 u76 76),(R Z7352 u94 94),Z1362⟩,⟨Z2362,(R Z5547 u100 100),Z2362,Z2362⟩,⟨(R u127 Z3163 127),Z6110,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4110 u76 76),(R Z6850 u4 4),(R u15 Z621 15)⟩,⟨Z1507,Z4897,(R (R Z7715 u40 40) u94 94),Z1507⟩,⟨(R u113 Z2569 113),Z5703,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3292 127),(R (R Z6227 u82 82) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4388,(R Z7021 u40 40),(R u15 Z763 15)⟩,⟨Z1871,(R Z5026 u76 76),Z1871,Z1871⟩,⟨Z2806,Z5791,Z2806,Z2806⟩,⟨Z3536,Z6490,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z6539,(R u65 Z25 65)⟩,⟨(R u20 Z922 20),Z4440,Z7095,(R u20 Z922 20)⟩,⟨Z1930,(R Z5104 u96 96),Z1930,Z1930⟩,⟨(R (R Z2883 u24 24) u40 40),Z5828,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3763,(R Z6704 u118 118),(R Z268 u22 22)⟩,⟨Z1259,Z4600,(R (R Z7258 u40 40) u82 82),Z1259⟩,⟨(R u106 Z2171 106),Z5430,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3051 127),(R (R Z6022 u4 4) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3990,(R Z6785 u4 4),(R u65 Z446 65)⟩,⟨(R u20 Z1399 20),(R Z4802 u96 96),Z7577,(R u20 Z1399 20)⟩,⟨Z2470,Z5583,Z2470,Z2470⟩,⟨(R (R Z3224 u110 110) u118 118),Z6148,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z688,Z4158,(R (R Z6878 u4 4) u110 110),Z688⟩,⟨Z1659,(R Z4965 u76 76),(R (R Z7764 u110 110) u118 118),Z1659⟩,⟨Z2645,(R Z5728 u96 96),Z2645,Z2645⟩,⟨Z3378,(R Z6279 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,Z6568,(R u65 Z62 65)⟩,⟨(R u20 Z974 20),Z4490,(R Z7125 u94 94),(R u20 Z974 20)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5136,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u49 Z2927 49),Z5869,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3828,(R (R Z6729 u4 4) u118 118),(R u86 Z293 86)⟩,⟨Z1293,Z4648,(R (R (R Z7288 u82 82) u110 110) u118 118),Z1293⟩,⟨Z2241,Z5478,Z2241,Z2241⟩,⟨(R u108 Z3100 108),Z6056,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u106 Z495 106),Z4030,(R (R Z6818 u4 4) u94 94),(R u106 Z495 106)⟩,⟨Z1424,(R (R Z4849 u96 96) u100 100),(R Z7645 u40 40),Z1424⟩,⟨(R u49 Z2522 49),(R Z5613 u100 100),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3247 63),(R Z6176 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4318,(R Z6960 u94 94),(R u15 Z726 15)⟩,⟨(R u106 Z1755 106),(R Z4987 u76 76),(R (R Z7813 u110 110) u118 118),(R u106 Z1755 106)⟩,⟨(R Z2694 u100 100),(R Z5751 u96 96),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3436,Z6346,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,Z6618,(R u65 Z118 65)⟩,⟨(R u86 Z1053 86),(R Z4522 u96 96),(R Z7159 u110 110),(R u86 Z1053 86)⟩,⟨Z2058,(R Z5155 u100 100),Z2058,Z2058⟩,⟨Z2987,(R (R Z5962 u4 4) u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z340 79),Z3864,(R Z6747 u4 4),(R u79 Z340 79)⟩,⟨Z1317,Z4716,(R Z7328 u110 110),Z1317⟩,⟨Z2341,Z5530,Z2341,Z2341⟩,⟨Z3124,Z6092,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),(R Z4076 u76 76),(R (R Z6836 u4 4) u94 94),(R u79 Z556 79)⟩,⟨Z1491,(R Z4867 u100 100),(R Z7689 u94 94),Z1491⟩,⟨(R u113 Z2540 113),(R Z5660 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3263 127),(R (R Z6206 u40 40) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4360,(R Z6999 u118 118),(R u79 Z748 79)⟩,⟨Z1810,(R (R Z5011 u76 76) u96 96),Z7841,Z1810⟩,⟨(R u113 Z2744 113),(R Z5776 u100 100),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3493,(R Z6452 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3735,(R Z6658 u110 110),(R u1 Z201 1)⟩,⟨(R u88 Z1161 88),(R Z4546 u96 96),(R Z7226 u82 82),(R u88 Z1161 88)⟩,⟨Z2083,Z5183,Z2083,Z2083⟩,⟨(R u106 Z3008 106),(R Z5994 u4 4),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u88 Z395 88),Z3886,(R Z6767 u4 4),(R u88 Z395 88)⟩,⟨Z1370,(R Z4742 u76 76),(R (R Z7381 u40 40) u118 118),Z1370⟩,⟨(R Z2369 u42 42),Z5551,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3175,Z6122,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R Z4118 u76 76),(R Z6855 u4 4),(R u79 Z646 79)⟩,⟨Z1516,Z4903,(R (R Z7727 u94 94) u110 110),Z1516⟩,⟨Z2594,Z5707,Z2594,Z2594⟩,⟨(R u127 Z3298 127),Z6236,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4404,(R (R Z7032 u110 110) u118 118),(R u15 Z767 15)⟩,⟨Z1885,(R Z5031 u76 76),Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z5802,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3553,(R Z6496 u94 94),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R Z6512 u94 94),(R u1 Z7 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4415,(R Z7041 u82 82),(R (R Z810 u76 76) u96 96)⟩,⟨Z1897,(R Z5051 u76 76),Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z5807,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3742,Z6664,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4556 u100 100),(R (R Z7240 u82 82) u94 94),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2105 u42 42),Z5188,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3018,(R (R Z6004 u4 4) u40 40),Z3018,Z3018⟩⟩,⟨⟨Z406,(R Z3931 u96 96),(R (R Z6772 u4 4) u40 40),Z406⟩,⟨Z1382,(R Z4748 u76 76),(R Z7423 u94 94),Z1382⟩,⟨(R Z2374 u42 42),Z5557,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3189,Z6130,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z658 79),Z4136,(R (R Z6861 u4 4) u118 118),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4910 u76 76) u96 96),(R Z7744 u110 110),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2607 49),(R (R Z5713 u96 96) u100 100),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3321,(R Z6250 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,Z6548,(R u65 Z30 65)⟩,⟨Z943,Z4458,(R Z7105 u118 118),Z943⟩,⟨Z1941,Z5111,Z1941,Z1941⟩,⟨(R u88 Z2895 88),Z5853,(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨(R Z273 u22 22),Z3773,(R (R Z6714 u4 4) u82 82),(R Z273 u22 22)⟩,⟨Z1273,Z4616,(R (R Z7270 u82 82) u118 118),Z1273⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5455 u96 96),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3063 127),(R Z6028 u4 4),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R Z4005 u96 96),(R (R Z6791 u4 4) u118 118),Z459⟩,⟨Z1404,Z4817,(R Z7595 u118 118),Z1404⟩,⟨(R (R Z2479 u40 40) u44 44),Z5589,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),Z6159,(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z693,Z4172,(R (R Z6883 u4 4) u118 118),Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4970 u76 76),(R Z7774 u118 118),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2657 20),(R Z5740 u96 96),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3395,(R Z6287 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R Z6587 u110 110),(R u65 Z70 65)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z4502,Z7134,(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z1990,(R Z5143 u96 96),Z1990,Z1990⟩,⟨(R u113 Z2943 113),Z5890,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3842,(R Z6735 u4 4),(R u15 Z308 15)⟩,⟨Z1298,Z4688,(R Z7296 u94 94),Z1298⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5505,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3108,Z6064,Z3108,Z3108⟩⟩,⟨⟨Z512,Z4040,(R Z6823 u4 4),Z512⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z4855 u96 96),(R Z7663 u110 110),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2528 113),Z5623,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),(R (R Z6190 u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4332 u100 100),(R Z6978 u110 110),(R u15 Z732 15)⟩,⟨Z1770,(R Z4993 u76 76),(R (R Z7821 u40 40) u118 118),Z1770⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z5757 u100 100),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3454,(R Z6408 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3699,(R Z6630 u40 40),(R u65 Z130 65)⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R Z4534 u96 96),(R (R Z7177 u82 82) u94 94),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨Z2066,Z5161,Z2066,Z2066⟩,⟨Z2992,(R Z5972 u4 4),Z2992,Z2992⟩⟩,⟨⟨Z349,Z3875,(R (R (R Z6753 u4 4) u82 82) u94 94),Z349⟩,⟨(R (R Z1336 u82 82) u94 94),Z4726,Z7342,(R (R Z1336 u82 82) u94 94)⟩,⟨Z2347,(R Z5536 u96 96),Z2347,Z2347⟩,⟨(R u63 Z3138 63),Z6100,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4088 u76 76),(R (R Z6841 u4 4) u40 40),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1496 u94 94),Z4874,(R Z7696 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2545 49),(R Z5671 u100 100),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),(R Z6212 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4370,(R Z7012 u110 110),(R u79 Z754 79)⟩,⟨(R Z1815 u100 100),(R (R Z5018 u76 76) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2767,(R Z5783 u100 100),Z2767,Z2767⟩,⟨Z3510,Z6470,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z6524 u94 94),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4420,(R (R Z7046 u40 40) u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,(R Z5055 u76 76),Z1918,Z1918⟩,⟨(R u127 Z2852 127),Z5813,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3749,Z6672,(R u65 Z237 65)⟩,⟨Z1235,(R Z4572 u100 100),(R (R Z7247 u82 82) u94 94),Z1235⟩,⟨(R u106 Z2115 106),Z5192,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3030 63),(R (R Z6013 u4 4) u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3958,(R (R Z6777 u4 4) u118 118),(R u1 Z423 1)⟩,⟨Z1392,Z4756,Z7450,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5564,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3195,Z6136,Z3195,Z3195⟩⟩,⟨⟨Z671,Z4144,(R (R Z6866 u4 4) u40 40),Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4917 u76 76),(R (R Z7750 u40 40) u110 110),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),(R Z5717 u96 96),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,Z6260,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z6558,Z35⟩,⟨Z963,Z4466,Z7115,Z963⟩,⟨Z1951,Z5115,Z1951,Z1951⟩,⟨(R u88 Z2905 88),Z5860,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨Z284,Z3813,(R Z6721 u4 4),Z284⟩,⟨Z1286,Z4632,(R (R Z7275 u40 40) u82 82),Z1286⟩,⟨(R Z2210 u44 44),(R Z5462 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3086,(R Z6034 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z481 u42 42),(R Z4010 u100 100),(R Z6808 u4 4),(R Z481 u42 42)⟩,⟨(R u20 Z1408 20),Z4824,(R Z7632 u118 118),(R u20 Z1408 20)⟩,⟨(R u49 Z2509 49),(R Z5600 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),(R Z6164 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z708,Z4180,(R Z6909 u82 82),Z708⟩,⟨Z1712,(R Z4976 u76 76),(R (R Z7799 u40 40) u110 110),Z1712⟩,⟨Z2664,(R Z5744 u96 96),Z2664,Z2664⟩,⟨Z3415,Z6310,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R Z6596 u118 118),(R u1 Z101 1)⟩,⟨Z1038,Z4510,Z7149,Z1038⟩,⟨Z2006,(R Z5147 u96 96),Z2006,Z2006⟩,⟨(R u113 Z2955 113),(R Z5955 u4 4),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3849,(R Z6739 u4 4),(R u15 Z317 15)⟩,⟨Z1302,Z4696,(R Z7303 u110 110),Z1302⟩,⟨Z2312,Z5518,Z2312,Z2312⟩,⟨Z3112,(R Z6075 u40 40),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z519 15),(R Z4052 u76 76),(R Z6828 u4 4),(R u15 Z519 15)⟩,⟨Z1453,(R Z4859 u100 100),(R (R Z7671 u40 40) u118 118),Z1453⟩,⟨(R u113 Z2532 113),Z5648,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R Z6196 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4340,(R (R Z6985 u40 40) u94 94),(R u15 Z741 15)⟩,⟨Z1783,(R (R Z5003 u76 76) u96 96),(R (R Z7829 u40 40) u110 110),Z1783⟩,⟨(R u49 Z2707 49),(R Z5762 u100 100),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,Z6426,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3706,(R (R Z6640 u40 40) u110 110),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1150 u24 24),(R Z4538 u96 96),(R (R Z7195 u40 40) u82 82),(R Z1150 u24 24)⟩,⟨Z2076,Z5166,Z2076,Z2076⟩,⟨(R u106 Z3001 106),(R Z5984 u4 4),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3879,(R (R (R Z6757 u4 4) u40 40) u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4733 u76 76),(R (R Z7349 u94 94) u110 110),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2356,(R Z5540 u96 96),Z2356,Z2356⟩,⟨(R u127 Z3153 127),Z6106,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4104 u76 76),(R Z6847 u4 4),(R (R Z591 u4 4) u44 44)⟩,⟨Z1503,Z4892,(R (R Z7710 u94 94) u118 118),Z1503⟩,⟨(R u49 Z2549 49),Z5679,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),(R Z6222 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4379 u96 96),(R (R Z7018 u40 40) u110 110),(R u15 Z760 15)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5023 u76 76),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R Z2777 u22 22),(R Z5787 u100 100),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3522,Z6482,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,Z6535,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4432 u100 100),(R Z7052 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,Z5094,Z1923,Z1923⟩,⟨Z2870,Z5824,Z2870,Z2870⟩⟩,⟨⟨Z249,Z3760,(R Z6700 u110 110),Z249⟩,⟨Z1248,(R Z4584 u100 100),(R Z7254 u82 82),Z1248⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5422,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3045 127),(R Z6018 u4 4),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3976 u76 76),(R (R Z6782 u4 4) u94 94),(R u65 Z437 65)⟩,⟨(R u20 Z1396 20),Z4763,(R Z7567 u94 94),(R u20 Z1396 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5580,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3199,(R Z6143 u40 40),Z3199,Z3199⟩⟩,⟨⟨Z684,(R Z4152 u100 100),(R Z6871 u4 4),Z684⟩,⟨Z1629,(R (R Z4955 u76 76) u96 96),Z7756,Z1629⟩,⟨(R u113 Z2634 113),(R Z5722 u96 96),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3372,Z6271,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R Z6563 u118 118),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z4476 u100 100),(R (R Z7121 u40 40) u94 94),(R Z967 u84 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5129,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u49 Z2920 49),Z5865,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3823,(R Z6725 u4 4),(R u86 Z290 86)⟩,⟨Z1290,Z4640,(R Z7280 u82 82),Z1290⟩,⟨(R u108 Z2217 108),(R Z5470 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3096 u44 44),Z6042,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z485 u42 42),Z4018,(R Z6815 u4 4),(R Z485 u42 42)⟩,⟨(R u20 Z1412 20),(R Z4838 u96 96),(R (R Z7641 u94 94) u118 118),(R u20 Z1412 20)⟩,⟨(R u49 Z2515 49),(R Z5606 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R Z6171 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4188,(R Z6921 u94 94),(R (R Z721 u94 94) u110 110)⟩,⟨Z1735,(R (R Z4981 u76 76) u100 100),Z7805,Z1735⟩,⟨Z2668,(R Z5748 u96 96),Z2668,Z2668⟩,⟨Z3432,(R Z6334 u110 110),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,Z6608,(R u65 Z115 65)⟩,⟨(R Z1048 u22 22),(R (R Z4516 u96 96) u100 100),(R (R Z7154 u40 40) u110 110),(R Z1048 u22 22)⟩,⟨Z2027,(R Z5152 u100 100),Z2027,Z2027⟩,⟨Z2966,(R Z5959 u4 4),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),Z3861,(R (R Z6744 u4 4) u110 110),(R u79 Z331 79)⟩,⟨Z1306,Z4708,Z7322,Z1306⟩,⟨Z2319,(R Z5522 u100 100),Z2319,Z2319⟩,⟨(R u108 Z3116 108),(R Z6087 u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4070 u76 76),(R (R (R Z6832 u4 4) u40 40) u94 94),(R u79 Z550 79)⟩,⟨Z1470,(R Z4864 u100 100),(R Z7685 u118 118),Z1470⟩,⟨(R u113 Z2536 113),(R Z5655 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),(R Z6202 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4354,(R Z6994 u40 40),(R u79 Z745 79)⟩,⟨Z1791,(R (R Z5008 u76 76) u96 96),(R Z7837 u110 110),Z1791⟩,⟨(R u113 Z2738 113),(R Z5766 u100 100),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3488,Z6446,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z194,Z3722,(R (R Z6647 u40 40) u118 118),Z194⟩,⟨(R u88 Z1156 88),(R Z4542 u96 96),(R Z7219 u82 82),(R u88 Z1156 88)⟩,⟨Z2080,Z5178,Z2080,Z2080⟩,⟨(R u106 Z3005 106),(R Z5990 u4 4),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u88 Z389 88),Z3883,(R (R (R Z6762 u4 4) u82 82) u118 118),(R u88 Z389 88)⟩,⟨Z1364,(R Z4739 u76 76),(R Z7373 u110 110),Z1364⟩,⟨Z2363,(R Z5548 u100 100),Z2363,Z2363⟩,⟨(R u127 Z3164 127),Z6112,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4112 u76 76),(R (R Z6852 u4 4) u110 110),(R u15 Z622 15)⟩,⟨Z1510,Z4899,(R (R (R Z7716 u40 40) u94 94) u118 118),Z1510⟩,⟨(R u113 Z2570 113),Z5704,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3293 127),(R (R Z6228 u82 82) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4392,(R Z7023 u110 110),(R u15 Z764 15)⟩,⟨Z1873,(R Z5027 u76 76),Z1873,Z1873⟩,⟨(R u63 Z2808 63),Z5792,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3539,Z6492,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,Z6540,(R u65 Z26 65)⟩,⟨(R u20 Z926 20),Z4450,(R Z7096 u94 94),(R u20 Z926 20)⟩,⟨Z1931,(R Z5105 u100 100),Z1931,Z1931⟩,⟨(R (R Z2884 u24 24) u40 40),Z5831,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z269,Z3764,Z6706,Z269⟩,⟨Z1260,Z4604,(R (R Z7265 u40 40) u82 82),Z1260⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5432 u96 96),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3056 127),(R (R Z6023 u4 4) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3992,(R (R Z6786 u4 4) u40 40),(R u65 Z449 65)⟩,⟨Z1400,(R Z4803 u100 100),(R (R Z7581 u40 40) u94 94),Z1400⟩,⟨(R (R Z2475 u40 40) u44 44),Z5584,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6154 u110 110),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z689,Z4160,(R (R (R Z6879 u4 4) u110 110) u118 118),Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4966 u76 76),(R Z7766 u118 118),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,(R Z5729 u96 96),Z2647,Z2647⟩,⟨Z3380,(R Z6280 u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,Z6572,(R u65 Z63 65)⟩,⟨(R u20 Z979 20),Z4494,(R Z7127 u94 94),(R u20 Z979 20)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5137,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u49 Z2929 49),Z5870,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z295,Z3829,(R Z6730 u4 4),Z295⟩,⟨Z1294,Z4674,(R (R Z7289 u82 82) u110 110),Z1294⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5479,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3101,(R Z6058 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z502,Z4032,(R Z6819 u4 4),Z502⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z4850 u96 96),(R Z7648 u110 110),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2524 49),(R Z5614 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R Z6182 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4320,Z6961,(R u15 Z727 15)⟩,⟨(R u106 Z1756 106),(R Z4988 u76 76),(R Z7815 u118 118),(R u106 Z1756 106)⟩,⟨(R Z2695 u84 84),(R Z5752 u96 96),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3437,Z6348,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,Z6620,(R u65 Z126 65)⟩,⟨(R u86 Z1057 86),(R Z4524 u96 96),Z7160,(R u86 Z1057 86)⟩,⟨Z2059,(R Z5156 u100 100),Z2059,Z2059⟩,⟨(R Z2988 u42 42),(R (R Z5963 u4 4) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R (R Z6748 u4 4) u82 82),(R u79 Z341 79)⟩,⟨Z1318,Z4718,(R Z7330 u118 118),Z1318⟩,⟨(R Z2342 u110 110),Z5531,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3125 63),(R Z6094 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4078 u76 76) u96 96),(R (R (R Z6837 u4 4) u94 94) u118 118),(R u79 Z557 79)⟩,⟨Z1492,Z4868,(R (R Z7690 u40 40) u94 94),Z1492⟩,⟨Z2541,(R Z5661 u96 96),Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R (R Z6207 u40 40) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4362,Z7000,(R u79 Z749 79)⟩,⟨Z1811,(R (R Z5012 u76 76) u100 100),(R (R Z7849 u110 110) u118 118),Z1811⟩,⟨(R u113 Z2745 113),(R Z5778 u100 100),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3495,Z6454,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3737,(R Z6659 u110 110),(R u1 Z206 1)⟩,⟨(R u88 Z1162 88),(R Z4548 u96 96),(R (R Z7227 u82 82) u94 94),(R u88 Z1162 88)⟩,⟨Z2095,Z5184,Z2095,Z2095⟩,⟨Z3009,(R Z5996 u4 4),Z3009,Z3009⟩⟩,⟨⟨(R u88 Z396 88),Z3895,(R (R Z6768 u4 4) u94 94),(R u88 Z396 88)⟩,⟨Z1371,(R Z4743 u76 76),(R Z7386 u118 118),Z1371⟩,⟨(R Z2370 u42 42),Z5553,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3177,Z6124,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R Z4120 u76 76),(R (R Z6856 u4 4) u40 40),(R u79 Z647 79)⟩,⟨Z1519,(R Z4906 u76 76),(R (R (R Z7728 u94 94) u110 110) u118 118),Z1519⟩,⟨(R u49 Z2595 49),(R (R Z5708 u96 96) u100 100),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R Z3316 u96 96),Z6242,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z768 15),Z4408,(R Z7034 u118 118),(R u15 Z768 15)⟩,⟨Z1892,(R Z5032 u76 76),Z1892,Z1892⟩,⟨(R u63 Z2824 63),Z5803,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3557,(R (R Z6506 u40 40) u94 94),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36780 ok36780)
