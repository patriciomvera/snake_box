import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s23902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135007172595253302) (lf 57349) (lf 57349)) (node (lf 3557072901) (lf 8855419039062914973748) (lf 3557072901) (lf 3557072901)) (node (lf 14094467220) (lf 666609713080860684) (lf 14094467220) (lf 14094467220)) (lf 974959)) (node (node (lf 13624254603) (lf 927827290380009488) (lf 13624254603) (lf 13624254603)) (node (lf 103915996995733) (lf 9298140910026889052236) (lf 103915996995733) (lf 103915996995733)) (node (lf 106994141370981130044981282) (lf 801722104780570644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244315)) (node (node (lf 29139004497941) (lf 7379508360984463310872) (lf 29139004497941) (lf 29139004497941)) (node (lf 680003) (lf 122606955348004) (lf 680003) (lf 680003)) (node (lf 8389501005) (lf 884772) (lf 8389501005) (lf 8389501005)) (lf 3490127)) (node (node (lf 8043618171440365453450) (lf 8855337961075482624028) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1679437) (lf 16375513183) (lf 1679437) (lf 1679437)) (node (lf 16712130803) (lf 1098986073835339844) (lf 16712130803) (lf 16712130803)) (lf 3383707))) (node (node (node (lf 1204359) (lf 1008916274136809539) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 8265105215404137693238) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1108007568553951382) (lf 76973062012940) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1958111)) (node (node (lf 112710479093899) (lf 1116991671687872528) (lf 112710479093899) (lf 112710479093899)) (node (lf 1107989974220161174) (lf 9150593980134220103758) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315726437) (lf 9932963860) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 10537312389) (lf 8855337958876459368472) (lf 10537312389) (lf 10537312389)) (node (lf 8412634141899923931268) (lf 1826854) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911023) (lf 13288128550) (lf 16040911023) (lf 16040911023)) (lf 3293533)) (node (node (lf 846763051944411276) (lf 9298140883638609985564) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13758931085) (lf 801722100888010760) (lf 13758931085) (lf 13758931085)) (node (lf 1693423836756607080) (lf 909834883042984004) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 119857706909712))) (node (node (node (lf 2483200005) (lf 1080976071694614604) (lf 2483200005) (lf 2483200005)) (node (lf 11745452175) (lf 7896134315027861192776) (lf 11745452175) (lf 11745452175)) (node (lf 53332555817037) (lf 103363489103884) (lf 53332555817037) (lf 53332555817037)) (lf 17249050849)) (node (node (lf 13892706439) (lf 927853678659469328) (lf 13892706439) (lf 13892706439)) (node (lf 103916399648923) (lf 107758515421192) (lf 103916399648923) (lf 103916399648923)) (node (lf 6912794663) (lf 882798990016725028) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 14429642899) (lf 8043744270026546003992) (lf 14429642899) (lf 14429642899)) (node (lf 8486466157489772093634) (lf 122609104027722) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846332147) (lf 882798992701292586) (lf 16846332147) (lf 16846332147)) (lf 3178857)) (node (node (lf 1826977) (lf 8265060175009817395246) (lf 1826977) (lf 1826977)) (node (lf 15101190349) (lf 134148203511816) (lf 15101190349) (lf 15101190349)) (node (lf 16980598971) (lf 108858899660870) (lf 16980598971) (lf 16980598971)) (lf 918823944382414872))) (node (node (node (lf 13745036271623) (lf 702645106632753168) (lf 13745036271623) (lf 13745036271623)) (node (lf 6863008549520194945170) (lf 9150666034429723279432) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 778331) (lf 76972794019852) (lf 778331) (lf 778331)) (lf 3293449)) (node (node (lf 5570256915) (lf 1080983764853276688) (lf 5570256915) (lf 5570256915)) (node (lf 103916332548252) (lf 9396019212) (lf 103916332548252) (lf 103916332548252)) (node (lf 7181262891) (lf 891820483057057828) (lf 7181262891) (lf 7181262891)) (lf 3342661)) (node (node (lf 1269787) (lf 8264925057125391384604) (lf 1269787) (lf 1269787)) (node (lf 99739700883462732043010058) (lf 108858027245638) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980549875) (lf 108863597101106) (lf 16980549875) (lf 16980549875)) (lf 3309941)) (node (node (lf 270361) (lf 9298059832039456702516) (lf 270361) (lf 270361)) (node (lf 63228026183699) (lf 1540104) (lf 63228026183699) (lf 63228026183699)) (lf 14020102025498824900700) (lf 1080953531236483100)))) (node (node (node (node (lf 548869) (lf 1008908582051905594) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 9150593965840568942644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16376168596) (lf 882782497342259212) (lf 16376168596) (lf 16376168596)) (lf 2105595)) (node (node (lf 13624369291) (lf 900815587817930768) (lf 13624369291) (lf 13624369291)) (node (lf 16443220149) (lf 9150666036628746534988) (lf 16443220149) (lf 16443220149)) (node (lf 1876163) (lf 103364026007572) (lf 1876163) (lf 1876163)) (lf 3522845)) (node (node (lf 10182836929063844724740) (lf 9150395792063801491480) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1728707) (lf 122608700391460) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 7248609316) (lf 7584211047) (lf 7584211047)) (lf 3227987)) (node (node (lf 10478164982626875818004) (lf 7896125283639350624284) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 59929625469003) (lf 666609712007053320) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880279) (lf 115461338234962) (lf 16577880279) (lf 16577880279)) (lf 123156241842243))) (node (node (node (lf 1597579) (lf 1080973869248479299) (lf 1597579) (lf 1597579)) (node (lf 7315218445) (lf 8265042167208377647162) (lf 7315218445) (lf 7315218445)) (node (lf 67626206978123) (lf 93467883945996) (lf 67626206978123) (lf 67626206978123)) (lf 8658067577)) (node (node (lf 112159649513604) (lf 1135007169977434128) (lf 112159649513604) (lf 112159649513604)) (node (lf 2039991) (lf 8265123247394833252438) (lf 2039991) (lf 2039991)) (node (lf 7852630117) (lf 81371109064724) (lf 7852630117) (lf 7852630117)) (lf 3457325)) (node (node (lf 1237015) (lf 7896125281440327368728) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768226848834) (lf 12819185706) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 70926084186217) (lf 134148204101670) (lf 70926084186217) (lf 70926084186217)) (lf 3408225)) (node (node (lf 270351) (lf 7379508373079091216430) (lf 270351) (lf 270351)) (node (lf 43435743043599) (lf 81370839941128) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056315) (lf 13154189380) (lf 2056315) (lf 2056315)) (lf 131948911812624))) (node (node (node (lf 13221601413) (lf 1008919577168183374) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 9150512912042392404040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398229021) (lf 882782498953134092) (lf 51133398229021) (lf 51133398229021)) (lf 3162371)) (node (node (lf 18143082815497) (lf 1080976068271767568) (lf 18143082815497) (lf 18143082815497)) (node (lf 102816351084699) (lf 1826824) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642343) (lf 93464662720548) (lf 66528037642343) (lf 66528037642343)) (lf 3375425)) (node (node (lf 7896026202252887867526) (lf 9298122867041077215256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8486466157489704943750) (lf 12617244764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880243) (lf 11409358890) (lf 16577880243) (lf 16577880243)) (lf 3342697)) (node (node (lf 1826971) (lf 9298167915131978907694) (lf 1826971) (lf 1826971)) (node (lf 16175079631) (lf 882798990016725000) (lf 16175079631) (lf 16175079631)) (node (lf 16846250171) (lf 13556875338) (lf 16846250171) (lf 16846250171)) (lf 927825091357073432))) (node (node (node (lf 9740205138888510980100) (lf 918817891967762448) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8929061901273685835922) (lf 8043708269816829296716) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 1098955282677825548) (lf 1827035) (lf 1827035)) (lf 3375377)) (node (node (lf 10403094675) (lf 1117015860944044048) (lf 10403094675) (lf 10403094675)) (node (lf 138551150149788) (lf 81370236092436) (lf 138551150149788) (lf 138551150149788)) (node (lf 16846250155) (lf 107759119400996) (lf 16846250155) (lf 16846250155)) (lf 3260743)) (node (node (lf 6107127827) (lf 8043591149838238384156) (lf 6107127827) (lf 6107127827)) (node (lf 120410416455883) (lf 122609103372362) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712114357) (lf 11946229810) (lf 16712114357) (lf 16712114357)) (lf 3424633)) (node (node (lf 794657) (lf 8855355988668131672116) (lf 794657) (lf 794657)) (node (lf 12470512453668770955282) (lf 107759119400968) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1153060609606975676) (lf 918829992434565166)))) (node (node (node (node (lf 155659) (lf 927851485340483656) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 9298276004821570879540) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 76971988254732) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2105535)) (node (node (lf 1140957195) (lf 1135002771930857488) (lf 1140957195) (lf 1140957195)) (node (lf 30239992635415) (lf 8265105228598277226574) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892515) (lf 882786896999645204) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 10268876947) (lf 7379535382582227583000) (lf 10268876947) (lf 10268876947)) (node (lf 97926681079912863791333380) (lf 1564708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449731119) (lf 93465736462374) (lf 7449731119) (lf 7449731119)) (lf 3424599)) (node (node (lf 103914386186381) (lf 9150503880653881835548) (lf 103914386186381) (lf 103914386186381)) (node (lf 51132458639373) (lf 103363488350216) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577650871) (lf 16376103028) (lf 16577650871) (lf 16577650871)) (lf 95668450738192))) (node (node (node (lf 1089541) (lf 1135017068199903304) (lf 1089541) (lf 1089541)) (node (lf 1351139264657915916) (lf 9150593969139103825978) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 104576584825608357357895706) (lf 846774595876175884) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658034801)) (node (node (lf 1140973579) (lf 1135009369000722448) (lf 1140973579) (lf 1140973579)) (node (lf 2039961) (lf 9298167939321234718810) (lf 2039961) (lf 2039961)) (node (lf 7852564517) (lf 97859890626596) (lf 7852564517) (lf 7852564517)) (lf 3506479)) (node (node (lf 5838675991) (lf 9150503878454858579992) (lf 5838675991) (lf 5838675991)) (node (lf 98531217821735768159698950) (lf 1004410480989077554) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657395039200706664) (lf 12617859114) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3514795)) (node (node (lf 188431) (lf 7527172397661583638574) (lf 188431) (lf 188431)) (node (lf 100949364644899552838074382) (lf 97859890610184) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389615675) (lf 107759388033092) (lf 8389615675) (lf 8389615675)) (lf 138546786885648))) (node (node (node (lf 2617319431) (lf 1008926174237950042) (lf 2617319431) (lf 2617319431)) (node (lf 32439284441139) (lf 8855401035659521736776) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057693) (lf 111060070252556) (lf 68725987057693) (lf 68725987057693)) (lf 3227907)) (node (node (lf 1224996691971784716) (lf 981897974504865808) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9224227824150620029098) (lf 122604942032908) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642313) (lf 97863514603556) (lf 66528037642313) (lf 66528037642313)) (lf 3506497)) (node (node (lf 10330320810210796666888) (lf 9298140881439586730008) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 57729259986953) (lf 1004418178778546244) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007157) (lf 93465736970282) (lf 2007157) (lf 2007157)) (lf 3408241)) (node (node (lf 1826959) (lf 9150422829054728552500) (lf 1826959) (lf 1826959)) (node (lf 16175079625) (lf 93465736462344) (lf 16175079625) (lf 16175079625)) (node (lf 68727732084845) (lf 884840) (lf 68727732084845) (lf 68727732084845)) (lf 1080953530968047640))) (node (node (node (lf 2885787659) (lf 1008889885857349648) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412501) (lf 8043744298613848326220) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450695200) (lf 909808493555646484) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522833)) (node (node (lf 14161207443) (lf 1135043453861691408) (lf 14161207443) (lf 14161207443)) (node (lf 2621472) (lf 1004413777510744084) (lf 2621472) (lf 2621472)) (node (lf 62129722712141) (lf 108858899480612) (lf 62129722712141) (lf 62129722712141)) (lf 3162443)) (node (node (lf 10537361555) (lf 7379517370382741323804) (lf 10537361555) (lf 10537361555)) (node (lf 129207314800843) (lf 122609640243282) (lf 129207314800843) (lf 129207314800843)) (node (lf 9298276040563618513076) (lf 97863783481394) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3187075)) (node (node (lf 123156108116120) (lf 8043708256622689763380) (lf 123156108116120) (lf 123156108116120)) (node (lf 16309248211) (lf 108858899480584) (lf 16309248211) (lf 16309248211)) (lf 140754468896956) (lf 900818886352986164)))) (node (node (node (node (lf 1138821) (lf 981894675969933379) (lf 1138821) (lf 1138821)) (node (lf 129205167055019) (lf 9298059833138968330294) (lf 129205167055019) (lf 129205167055019)) (node (lf 135804116164759) (lf 765688905285812236) (lf 135804116164759) (lf 135804116164759)) (lf 2056383)) (node (node (lf 42333143965709) (lf 963869282075574288) (lf 42333143965709) (lf 42333143965709)) (node (lf 1396180759362191382) (lf 8855419053356566134862) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1990851) (lf 111060607123476) (lf 1990851) (lf 1990851)) (lf 3326245)) (node (node (lf 99516339658901) (lf 7527172385566955733016) (lf 99516339658901) (lf 99516339658901)) (node (lf 15369576645) (lf 14966030372) (lf 15369576645) (lf 15369576645)) (node (lf 16175194287) (lf 12617351206) (lf 16175194287) (lf 16175194287)) (lf 3490139)) (node (node (lf 103914386137229) (lf 8043744272225569259548) (lf 103914386137229) (lf 103914386137229)) (node (lf 12249124504285601153036) (lf 76973061799944) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13872528070710259515496) (lf 108864805060676) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 109955995164688))) (node (node (node (lf 4630585349) (lf 927853678659469379) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 8265060189303468556360) (lf 61026049810471) (lf 61026049810471)) (node (lf 999919527894007962) (lf 882808890453426188) (lf 999919527894007962) (lf 999919527894007962)) (lf 1056881)) (node (node (lf 5301985295) (lf 1008916274136809488) (lf 5301985295) (lf 5301985295)) (node (lf 1414197357163462698) (lf 9298276029010826690656) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1892455) (lf 7248068644) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 10268893319) (lf 8265069170114444247064) (lf 10268893319) (lf 10268893319)) (node (lf 118210990497927) (lf 14966734898) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852679219) (lf 1098981674580869162) (lf 7852679219) (lf 7852679219)) (lf 3228003)) (node (node (lf 1319067) (lf 8855337970971087274030) (lf 1319067) (lf 1319067)) (node (lf 13893165199) (lf 294920) (lf 13893165199) (lf 13893165199)) (node (lf 8255135803) (lf 13288407110) (lf 8255135803) (lf 8255135803)) (lf 900803493189935128))) (node (node (node (lf 4765048839) (lf 1117015863829921888) (lf 4765048839) (lf 4765048839)) (node (lf 32439284424723) (lf 9298140907827865796680) (lf 32439284424723) (lf 32439284424723)) (node (lf 12839492372788972978204) (lf 9395994636) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3326211)) (node (node (lf 1543675923) (lf 981902372551442448) (lf 1543675923) (lf 1543675923)) (node (lf 103916399665309) (lf 1004410478438940684) (lf 103916399665309) (lf 103916399665309)) (node (lf 13282196226605860028488) (lf 1540132) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3195205)) (node (node (lf 1261025489527668744) (lf 9150666008041444212760) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 13490503876) (lf 107759388057668) (lf 13490503876) (lf 13490503876)) (node (lf 13724936101522781798452) (lf 7305793456577180106802) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3506545)) (node (node (lf 2214830097) (lf 8043681235024925491252) (lf 2214830097) (lf 2214830097)) (node (lf 131956429406408) (lf 11945787400) (lf 131956429406408) (lf 131956429406408)) (node (lf 14020102025499227619436) (lf 134148204101736) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 918823944650850332))) (node (node (node (lf 5033517067) (lf 783712100156669968) (lf 5033517067) (lf 5033517067)) (node (lf 1387172460461588500) (lf 9298122895628379537484) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 843877) (lf 9932423188) (lf 843877) (lf 843877)) (lf 3293461)) (node (node (lf 7748434236364146507923) (lf 7379481339386699038744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 21475885088) (lf 81371108990996) (lf 21475885088) (lf 21475885088)) (node (lf 68727060930637) (lf 14093533220) (lf 68727060930637) (lf 68727060930637)) (lf 3293515)) (node (node (lf 12550627475) (lf 7600959364060951412764) (lf 12550627475) (lf 12550627475)) (node (lf 8043708269824413548682) (lf 1826920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147447) (lf 13154877508) (lf 8121147447) (lf 8121147447)) (lf 3473789)) (node (node (lf 352291) (lf 9298086853637220974644) (lf 352291) (lf 352291)) (node (lf 14161584277) (lf 6980075528) (lf 14161584277) (lf 14161584277)) (lf 1056863) (lf 1135006073083625524))))) (node (node (node (node (node (lf 90117) (lf 900822190994817082) (lf 90117) (lf 90117)) (node (lf 6778429477) (lf 9150566944242804670516) (lf 6778429477) (lf 6778429477)) (node (lf 16376283284) (lf 81373255860236) (lf 16376283284) (lf 16376283284)) (lf 974943)) (node (node (lf 11476787339) (lf 1008892084880637968) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460787) (lf 8855446073854818779212) (lf 134702859460787) (lf 134702859460787)) (node (lf 1892581) (lf 882808890990297108) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 29138736029701) (lf 7600869289869380583448) (lf 29138736029701) (lf 29138736029701)) (node (lf 1614019) (lf 122607492284452) (lf 1614019) (lf 1614019)) (node (lf 110016824881924623630630988) (lf 16375513124) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3539279)) (node (node (lf 1286173) (lf 9150485866255372320796) (lf 1286173) (lf 1286173)) (node (lf 51132458688581) (lf 16376389748) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130791) (lf 111063291625546) (lf 16712130791) (lf 16712130791)) (lf 3506559))) (node (node (node (lf 1335431) (lf 1008916280780783688) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 8265123229802647207990) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1108007568553853078) (lf 7231889365801174908940) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1958079)) (node (node (lf 112710479093893) (lf 1135006070465789968) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499317) (lf 9298167932724164952142) (lf 1499317) (lf 1499317)) (node (lf 7852597349) (lf 9932996628) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 12147990677) (lf 9150485864056349065240) (lf 12147990677) (lf 12147990677)) (node (lf 1630279) (lf 103365502296106) (lf 1630279) (lf 1630279)) (node (lf 16040714415) (lf 108858899480614) (lf 16040714415) (lf 16040714415)) (lf 3342685)) (node (node (lf 846764701413179532) (lf 9150593952646429409308) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 112713499443340) (lf 882786895388639240) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712130805) (lf 909834884116725828) (lf 16712130805) (lf 16712130805)) (lf 123151745048592))) (node (node (node (lf 4630683653) (lf 1117004868713644108) (lf 4630683653) (lf 4630683653)) (node (lf 16040452267) (lf 8043708267617806041160) (lf 16040452267) (lf 16040452267)) (node (lf 68725987057755) (lf 103363489136652) (lf 68725987057755) (lf 68725987057755)) (lf 17249018097)) (node (node (lf 13892968591) (lf 963882476215304208) (lf 13892968591) (lf 13892968591)) (node (lf 138001394393267) (lf 108858027065352) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040911047) (lf 891806189405683748) (lf 16040911047) (lf 16040911047)) (lf 3391803)) (node (node (lf 12282159239) (lf 8265105198911463276568) (lf 12282159239) (lf 12282159239)) (node (lf 7896134315035445444742) (lf 115461338161234) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443662547) (lf 891806191687614506) (lf 16443662547) (lf 16443662547)) (lf 3211625)) (node (node (lf 1269911) (lf 8265069182209072152622) (lf 1269911) (lf 1269911)) (node (lf 16174932173) (lf 97859890626568) (lf 16174932173) (lf 16174932173)) (node (lf 16846315739) (lf 108858899759174) (lf 16846315739) (lf 16846315739)) (lf 918841536568459288))) (node (node (node (lf 13745036271621) (lf 810731499300257808) (lf 13745036271621) (lf 13745036271621)) (node (lf 8929061901273753084066) (lf 9298239987019668127816) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778327) (lf 76973062455308) (lf 778327) (lf 778327)) (lf 3326217)) (node (node (lf 5570453523) (lf 1117012562409111568) (lf 5570453523) (lf 5570453523)) (node (lf 138551150198964) (lf 14966423564) (lf 138551150198964) (lf 138551150198964)) (node (lf 16040943819) (lf 909834881834975268) (lf 16040943819) (lf 16040943819)) (lf 3162439)) (node (node (lf 3959660571) (lf 7379508363183486566428) (lf 3959660571) (lf 3959660571)) (node (lf 99740291179273090748661770) (lf 13556768842) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104933028069) (lf 891810589734125618) (lf 139104933028069) (lf 139104933028069)) (lf 3342709)) (node (node (lf 6509830169) (lf 7600977391653600460852) (lf 6509830169) (lf 6509830169)) (node (lf 12470512453668972421186) (lf 12617351176) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 139105067245757) (lf 1134996726765027356)))) (node (node (node (node (lf 90119) (lf 1080966176089964602) (lf 90119) (lf 90119)) (node (lf 10847144912193109418018) (lf 9298167918430513791028) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1761367) (lf 891789696731217932) (lf 1761367) (lf 1761367)) (lf 2105591)) (node (node (lf 13624500363) (lf 918829986595848208) (lf 13624500363) (lf 13624500363)) (node (lf 16443154581) (lf 9298239989218691383372) (lf 16443154581) (lf 16443154581)) (node (lf 1876131) (lf 7305793440084505690132) (lf 1876131) (lf 1876131)) (lf 3359007)) (node (node (lf 10182836931262867980292) (lf 7379517368183718068248) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1613893) (lf 111057050353700) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 134148204068900) (lf 7584211023) (lf 7584211023)) (lf 3277139)) (node (node (lf 10478164982626875817996) (lf 8043699236229295472668) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 51132458688525) (lf 76968229961736) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880247) (lf 1540188) (lf 16577880247) (lf 16577880247)) (lf 138549404860483))) (node (node (node (lf 1335443) (lf 1080973874818842696) (lf 1335443) (lf 1335443)) (node (lf 7315169293) (lf 8855337977568157040698) (lf 7315169293) (lf 7315169293)) (node (lf 51133398212635) (lf 765688908641288204) (lf 51133398212635) (lf 51133398212635)) (lf 8658067569)) (node (node (lf 112160656171146) (lf 900822184887795728) (lf 112160656171146) (lf 112160656171146)) (node (lf 1482905) (lf 8855446079352376918102) (lf 1482905) (lf 1482905)) (node (lf 7315693637) (lf 1098959680724336660) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 1677910035) (lf 8043699234030272217112) (lf 1677910035) (lf 1677910035)) (node (lf 98530627489893313900199942) (lf 14966669354) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657386792662171752) (lf 846774597889441834) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3440993)) (node (node (lf 778273) (lf 8264952088618760306734) (lf 778273) (lf 778273)) (node (lf 12322848423038629232654) (lf 81371108376584) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8389615731) (lf 13154222148) (lf 8389615731) (lf 8389615731)) (lf 131952334995472))) (node (node (node (lf 13221666949) (lf 1080977171206242382) (lf 13221666949) (lf 13221666949)) (node (lf 1974447) (lf 9298086864632337252424) (lf 1974447) (lf 1974447)) (node (lf 68725718605853) (lf 882782500026875916) (lf 68725718605853) (lf 68725718605853)) (lf 3187075)) (node (node (lf 10035172900632860393480) (lf 1117004865827602448) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001260109995) (lf 6376095752) (lf 138001260109995) (lf 138001260109995)) (node (lf 66527500755017) (lf 93465468026916) (lf 66527500755017) (lf 66527500755017)) (lf 3408193)) (node (node (lf 1253401) (lf 8265123213309972791320) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 12617318495) (lf 1646665) (lf 1646665)) (node (lf 16846315731) (lf 11409391658) (lf 16846315731) (lf 16846315731)) (lf 3244397)) (node (node (lf 1237135) (lf 8264961099116549947444) (lf 1237135) (lf 1237135)) (node (lf 15101173961) (lf 891806189405683720) (lf 15101173961) (lf 15101173961)) (node (lf 16846119099) (lf 111057922916426) (lf 16846119099) (lf 16846119099)) (lf 963853888912646168))) (node (node (node (lf 9740205143286557491204) (lf 927825091356721168) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482805) (lf 8265069198701746569292) (lf 1482805) (lf 1482805)) (node (lf 1827031) (lf 1098955282677858316) (lf 1827031) (lf 1827031)) (lf 3440913)) (node (node (lf 12013707411) (lf 1135030259721961488) (lf 12013707411) (lf 12013707411)) (node (lf 1564859) (lf 122605478903828) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 107759387836452) (lf 15772246187) (lf 15772246187)) (lf 3293511)) (node (node (lf 3959644171) (lf 8264952078723155656732) (lf 3959644171) (lf 3959644171)) (node (lf 113813212455051) (lf 14093639762) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980549861) (lf 11946262578) (lf 16980549861) (lf 16980549861)) (lf 3449251)) (node (node (lf 10805813401) (lf 9150503893848021368884) (lf 10805813401) (lf 10805813401)) (node (lf 14698602707) (lf 107759387836424) (lf 14698602707) (lf 14698602707)) (lf 1153060609606975676) (lf 1008901984982138926)))) (node (node (node (node (lf 286739) (lf 927851487487967304) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 7527172402059630149686) (lf 3959808043) (lf 3959808043)) (node (lf 103367511432038389123694614) (lf 76972793561100) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2056439)) (node (node (lf 15944059559941) (lf 900818886352863248) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633159703) (lf 8855401038958056620110) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990891) (lf 882786897804951572) (lf 1990891) (lf 1990891)) (lf 3195173)) (node (node (lf 10537312403) (lf 7600896311467144855576) (lf 10537312403) (lf 10537312403)) (node (lf 11953940559313576148996) (lf 778276) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175194347) (lf 11945787430) (lf 16175194347) (lf 16175194347)) (lf 3490135)) (node (node (lf 88521223348365) (lf 9298077833243826683932) (lf 88521223348365) (lf 88521223348365)) (node (lf 59928551661581) (lf 882782497342062600) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150697582724241866934) (lf 12617351260) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 102265520603152))) (node (node (node (lf 872488965) (lf 1135017065582231619) (lf 872488965) (lf 872488965)) (node (lf 164933992267788) (lf 7600977402648716738632) (lf 164933992267788) (lf 164933992267788)) (node (lf 104576584825607806998102042) (lf 97865930522636) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 8658034785)) (node (node (lf 1140973575) (lf 918844280247222288) (lf 1140973575) (lf 1140973575)) (node (lf 136351657132184) (lf 9298276025712291807322) (lf 136351657132184) (lf 136351657132184)) (node (lf 6778560549) (lf 12616777764) (lf 6778560549) (lf 6778560549)) (lf 3162419)) (node (node (lf 3691175955) (lf 9298077831044803428376) (lf 3691175955) (lf 3691175955)) (node (lf 118211393167559) (lf 1004413779524010034) (lf 118211393167559) (lf 118211393167559)) (node (lf 1974511) (lf 103365502271530) (lf 1974511) (lf 1974511)) (lf 3539297)) (node (node (lf 778263) (lf 7600959373956556062766) (lf 778263) (lf 778263)) (node (lf 13893198023) (lf 12616761352) (lf 13893198023) (lf 13893198023)) (node (lf 8255332443) (lf 107759388131396) (lf 8255332443) (lf 8255332443)) (lf 138549404860432))) (node (node (node (lf 4764803079) (lf 1080983768276009050) (lf 4764803079) (lf 4764803079)) (node (lf 30240126951443) (lf 9298122893429356281928) (lf 30240126951443) (lf 30240126951443)) (node (lf 68725718491165) (lf 909804096717406220) (lf 68725718491165) (lf 68725718491165)) (lf 3285391)) (node (node (lf 1224996691971784712) (lf 1008919572671741968) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9224227824150620029082) (lf 1004396184787566604) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13282160193960349040712) (lf 97863783039012) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3522881)) (node (node (lf 1261025489527685140) (lf 8855446045267516456984) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 57729259970569) (lf 13154115652) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727597867123) (lf 1098971775352274986) (lf 68727597867123) (lf 68727597867123)) (lf 3441009)) (node (node (lf 8191210140627507527822) (lf 7527172400960118521908) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 123159128408264) (lf 882803388063301640) (lf 123159128408264) (lf 123159128408264)) (node (lf 68727732084829) (lf 16375513192) (lf 68727732084829) (lf 68727732084829)) (lf 1134996726496591896))) (node (node (node (lf 5033271307) (lf 1080947480969019408) (lf 5033271307) (lf 5033271307)) (node (lf 64324987297813) (lf 8265105227498765598796) (lf 64324987297813) (lf 64324987297813)) (node (lf 12987084341976450695200) (lf 9932406804) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391763)) (node (node (lf 12013756563) (lf 7526974227183351070744) (lf 12013756563) (lf 12013756563)) (node (lf 2621568) (lf 1004418175557320724) (lf 2621568) (lf 2621568)) (node (lf 7584194667) (lf 13556596772) (lf 7584194667) (lf 7584194667)) (lf 3195211)) (node (node (lf 10537361547) (lf 7527091322972686172188) (lf 10537361547) (lf 10537361547)) (node (lf 120410416439435) (lf 778332) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023543) (lf 1098976173398753330) (lf 2023543) (lf 2023543)) (lf 3219847)) (node (node (lf 1335331) (lf 8265069185507607035956) (lf 1335331) (lf 1335331)) (node (lf 133605092909203) (lf 851976) (lf 133605092909203) (lf 133605092909203)) (lf 1056891) (lf 900827139937992756)))) (node (node (node (node (lf 1204357) (lf 981894683016511560) (lf 1204357) (lf 1204357)) (node (lf 837765199679471754) (lf 8265060179407863906358) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804116066455) (lf 103363488563212) (lf 135804116066455) (lf 135804116066455)) (lf 2023663)) (node (node (lf 5167521805) (lf 981883680853491728) (lf 5167521805) (lf 5167521805)) (node (lf 12282388631) (lf 9150566958536455831630) (lf 12282388631) (lf 12282388631)) (node (lf 1990819) (lf 909808494763917332) (lf 1990819) (lf 1990819)) (lf 3162407)) (node (node (lf 10537345173) (lf 7896107267041817853976) (lf 10537345173) (lf 10537345173)) (node (lf 13490495621) (lf 14966161444) (lf 13490495621) (lf 13490495621)) (node (lf 16040943823) (lf 134153036005414) (lf 16040943823) (lf 16040943823)) (lf 3178845)) (node (node (lf 6936696433977169445004) (lf 8265105201110486532124) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12249124504285601103884) (lf 1098955282677071880) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1693423836756623476) (lf 891820484533469252) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 109964249595920))) (node (node (node (lf 1409392645) (lf 963882481382768716) (lf 1409392645) (lf 1409392645)) (node (lf 1360112928808026126) (lf 8855355999663247949896) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1126021967331868826) (lf 909830488217698316) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1056865)) (node (node (lf 11745222795) (lf 1080973869248479248) (lf 11745222795) (lf 11745222795)) (node (lf 1414197357163462682) (lf 9298276037806919712880) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7047274567) (lf 134148203528228) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 12282175639) (lf 8855364980474223640600) (lf 12282175639) (lf 12282175639)) (node (lf 127008023109831) (lf 1099000916571226162) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255332403) (lf 7305793452179133595690) (lf 8255332403) (lf 8255332403)) (lf 3260771)) (node (node (lf 1319063) (lf 9150485876150976970798) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 6174310408) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980599027) (lf 13288439878) (lf 16980599027) (lf 16980599027)) (lf 900809545872900120))) (node (node (node (lf 13355835527) (lf 1135030262339436640) (lf 13355835527) (lf 13355835527)) (node (lf 63225878437907) (lf 8855446071655795523656) (lf 63225878437907) (lf 63225878437907)) (node (lf 12839492374438441746460) (lf 9396092940) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3350935)) (node (node (lf 1812111379) (lf 1008923970718318608) (lf 1812111379) (lf 1812111379)) (node (lf 139100906021045) (lf 1004413776973873164) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925227) (lf 12617220132) (lf 1925227) (lf 1925227)) (lf 3227973)) (node (node (lf 10268893333) (lf 9298239960631389061144) (lf 10268893333) (lf 10268893333)) (node (lf 1663051) (lf 122608700719172) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250566708) (lf 107764085456946) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3539313)) (node (node (lf 270365) (lf 8265042163909842763828) (lf 270365) (lf 270365)) (node (lf 131956429390024) (lf 97863514603528) (lf 131956429390024) (lf 131956429390024)) (lf 14020102025499227619420) (lf 918820090991370268))) (node (node (node (lf 9597722763) (lf 810733698323546128) (lf 9597722763) (lf 9597722763)) (node (lf 12685058227) (lf 8265123241897275113548) (lf 12685058227) (lf 12685058227)) (node (lf 942181) (lf 81371108524052) (lf 942181) (lf 942181)) (lf 3326229)) (node (node (lf 1220629) (lf 7527055291976643887128) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 122605479493652) (lf 565315) (lf 565315)) (node (lf 8389533805) (lf 115455969345572) (lf 8389533805) (lf 8389533805)) (lf 3391821)) (node (node (lf 14698111123) (lf 7896107269240841109532) (lf 14698111123) (lf 14698111123)) (node (lf 8634004080183119200394) (lf 1564780) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896983) (lf 107764756742212) (lf 7986896983) (lf 7986896983)) (lf 3506557)) (node (node (lf 417827) (lf 8855401024664405458996) (lf 417827) (lf 417827)) (node (lf 16443400341) (lf 7248510984) (lf 16443400341) (lf 16443400341)) (lf 1007735) (lf 900827140072210486))))) (node (node (node (node (node (lf 155653) (lf 900827140340645946) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 9298140896832749518900) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 134154513055892) (lf 666609716838957068) (lf 134154513055892) (lf 134154513055892)) (lf 909407)) (node (node (lf 13624270987) (lf 1116978477548142608) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573461) (lf 9150593979034708475980) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925349) (lf 12617678868) (lf 1925349) (lf 1925349)) (lf 3473693)) (node (node (lf 83417800140907063963435012) (lf 8264952076524132401176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1630403) (lf 14966816804) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 6980075556) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 51129237020685) (lf 9298059818845317169180) (lf 51129237020685) (lf 51129237020685)) (node (lf 59928551710789) (lf 7248535644) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712130775) (lf 111063291723850) (lf 16712130775) (lf 16712130775)) (lf 3539327))) (node (node (node (lf 1204363) (lf 1080973869248479267) (lf 1204363) (lf 1204363)) (node (lf 2885984269) (lf 9298167919530025418806) (lf 2885984269) (lf 2885984269)) (node (lf 9076798001593970114710) (lf 7305676342096147333132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445859000902036996286)) (node (node (lf 85771370446980) (lf 1008906378532012048) (lf 85771370446980) (lf 85771370446980)) (node (lf 12282405017) (lf 9150666037728258162766) (lf 12282405017) (lf 12282405017)) (node (lf 7047258181) (lf 134150351650836) (lf 7047258181) (lf 7047258181)) (lf 3326251)) (node (node (lf 12147925125) (lf 9298059816646293913624) (lf 12147925125) (lf 12147925125)) (node (lf 47834058006599) (lf 1004413778987139114) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974385) (lf 884774) (lf 1974385) (lf 1974385)) (lf 3318163)) (node (node (lf 270363) (lf 9298167905236374257692) (lf 270363) (lf 270363)) (node (lf 1695823) (lf 891794094777597960) (lf 1695823) (lf 1695823)) (node (lf 17249018101) (lf 115461874925636) (lf 17249018101) (lf 17249018101)) (lf 123156241842192))) (node (node (node (lf 4630814725) (lf 1135019267223158860) (lf 4630814725) (lf 4630814725)) (node (lf 16040452239) (lf 8265069196502723313736) (lf 16040452239) (lf 16040452239)) (node (lf 53332555816989) (lf 7453367388276404027404) (lf 53332555816989) (lf 53332555816989)) (lf 17249018081)) (node (node (lf 927837190347636870) (lf 981896874993221648) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103916399583387) (lf 115455096930312) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577781959) (lf 909820588183601188) (lf 16577781959) (lf 16577781959)) (lf 3473723)) (node (node (lf 14429642887) (lf 8855401009271242670104) (lf 14429642887) (lf 14429642887)) (node (lf 8486430125394151096454) (lf 122609640898642) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443662515) (lf 891806191956049962) (lf 16443662515) (lf 16443662515)) (lf 3228009)) (node (node (lf 1269903) (lf 8265123225404600696878) (lf 1269903) (lf 1269903)) (node (lf 15101190345) (lf 7248068616) (lf 15101190345) (lf 15101190345)) (node (lf 16846315707) (lf 13556744266) (lf 16846315707) (lf 16846315707)) (lf 927825091356811288))) (node (node (node (lf 40133315338245) (lf 837753097467133968) (lf 40133315338245) (lf 40133315338245)) (node (lf 8929043885775664726162) (lf 9298276015816687157320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778319) (lf 1098955282677727244) (lf 778319) (lf 778319)) (lf 3293453)) (node (node (lf 82814444134824463330082835) (lf 1135026961187029008) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1135011022429913244) (lf 122604942622732) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040943787) (lf 13153894436) (lf 16040943787) (lf 16040943787)) (lf 3211591)) (node (node (lf 6107144219) (lf 7527082315773431414812) (lf 6107144219) (lf 6107144219)) (node (lf 99740291233316286277107722) (lf 14966931530) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980582645) (lf 111062620389426) (lf 16980582645) (lf 16980582645)) (lf 3252619)) (node (node (lf 270353) (lf 8043699249423435006004) (lf 270353) (lf 270353)) (node (lf 12470404365078690807826) (lf 13153894408) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 141304224719037) (lf 900815593925050414)))) (node (node (node (node (lf 155655) (lf 1135009371618508858) (lf 155655) (lf 155655)) (node (lf 10847144907794593103878) (lf 9150666023434607001652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12617996332616565440534) (lf 909804095509135372) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2105583)) (node (node (lf 1155085) (lf 981880382318559248) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574676) (lf 9298276018015710412876) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1925351) (lf 7453367392674450538516) (lf 1925351) (lf 1925351)) (lf 3440927)) (node (node (lf 10182836931263069331460) (lf 7600878297068635340824) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11953940561512800755778) (lf 122609103093796) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7584210991) (lf 134148204101668) (lf 7584210991) (lf 7584210991)) (lf 3342675)) (node (node (lf 86322065875085) (lf 8265060165114212745244) (lf 86322065875085) (lf 86322065875085)) (node (lf 59928551710733) (lf 765688905285599240) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781975) (lf 1540200) (lf 16577781975) (lf 16577781975)) (lf 89620398407696))) (node (node (node (lf 1597587) (lf 1117002671837872200) (lf 1597587) (lf 1597587)) (node (lf 164929563033612) (lf 8265060181606887161914) (lf 164929563033612) (lf 164929563033612)) (node (lf 67626072694811) (lf 765688909446594572) (lf 67626072694811) (lf 67626072694811)) (lf 8658067553)) (node (node (lf 112160656171140) (lf 981886979388424208) (lf 112160656171140) (lf 112160656171140)) (node (lf 2039989) (lf 9150666042126304673878) (lf 2039989) (lf 2039989)) (node (lf 7315693605) (lf 1098959680724369428) (lf 7315693605) (lf 7315693605)) (lf 3408175)) (node (node (lf 1677910023) (lf 8265060162915189489688) (lf 1677910023) (lf 1677910023)) (node (lf 98531217785703672605851654) (lf 93464864456746) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1657395039200723052) (lf 882808892466692138) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3473761)) (node (node (lf 221207) (lf 8855247898978539700270) (lf 221207) (lf 221207)) (node (lf 12322920488879339945998) (lf 1098959680723648520) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8389615723) (lf 134153572876356) (lf 8389615723) (lf 8389615723)) (lf 131948912074768))) (node (node (node (lf 107762072780933) (lf 1135020366734786638) (lf 107762072780933) (lf 107762072780933)) (node (lf 1966254) (lf 8043744296414825070664) (lf 1966254) (lf 1966254)) (node (lf 68725987057741) (lf 108861046964236) (lf 68725987057741) (lf 68725987057741)) (lf 3195139)) (node (node (lf 10035172900632860393480) (lf 1135019264605519888) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 138001260109979) (lf 6980100104) (lf 138001260109979) (lf 138001260109979)) (node (lf 66528037642341) (lf 1098971775351734308) (lf 66528037642341) (lf 66528037642341)) (lf 3440961)) (node (node (lf 13745439023113) (lf 8855419023669752184856) (lf 13745439023113) (lf 13745439023113)) (node (lf 57729259987013) (lf 909834883244310596) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846315699) (lf 93465468436522) (lf 16846315699) (lf 16846315699)) (lf 3285391)) (node (node (lf 1564823) (lf 8855256909476329340980) (lf 1564823) (lf 1564823)) (node (lf 16174915785) (lf 11408850952) (lf 16174915785) (lf 16174915785)) (node (lf 9298289549712696230074) (lf 14093746258) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 1008889885857439768))) (node (node (node (lf 1138699) (lf 963853888912556048) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 9150512914241415659596) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 81366410887188) (lf 1827023) (lf 1827023)) (lf 3457297)) (node (node (lf 14161191059) (lf 1117024657037197328) (lf 14161191059) (lf 14161191059)) (node (lf 1564855) (lf 1004400583371014164) (lf 1564855) (lf 1564855)) (node (lf 1126030764498567338) (lf 13288128548) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3342663)) (node (node (lf 6107389979) (lf 8855247889082935050268) (lf 6107389979) (lf 6107389979)) (node (lf 129207314784459) (lf 14966997074) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980549813) (lf 134152364916786) (lf 16980549813) (lf 16980549813)) (lf 3506553)) (node (node (lf 15100813469) (lf 9298077846437966217268) (lf 15100813469) (lf 15100813469)) (node (lf 16309215443) (lf 13288128520) (lf 16309215443) (lf 16309215443)) (lf 140754468946108) (lf 900818886352863267)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963880284506996808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 8265042165009354391606) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135804116164807) (lf 76973061996556) (lf 135804116164807) (lf 135804116164807)) (lf 2056431)) (node (node (lf 1140957189) (lf 918833285130780688) (lf 1140957189) (lf 1140957189)) (node (lf 1396146124410372118) (lf 9150548944137946316878) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1925315) (lf 882786898073387028) (lf 1925315) (lf 1925315)) (lf 3260709)) (node (node (lf 12147925139) (lf 8264979098121896673304) (lf 12147925139) (lf 12147925139)) (node (lf 11953940561512599404548) (lf 1826852) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175194343) (lf 97863783039014) (lf 16175194343) (lf 16175194343)) (lf 3359067)) (node (node (lf 103914654638229) (lf 7896134290838605381660) (lf 103914654638229) (lf 103914654638229)) (node (lf 59929625468941) (lf 9395339272) (lf 59929625468941) (lf 59929625468941)) (node (lf 2039929) (lf 12617351272) (lf 2039929) (lf 2039929)) (lf 109955994902544))) (node (node (node (lf 1409359877) (lf 927853678659469347) (lf 1409359877) (lf 1409359877)) (node (lf 164933992218636) (lf 7896125307828606435400) (lf 164933992218636) (lf 164933992218636)) (node (lf 138003407855819) (lf 801717705660317708) (lf 138003407855819) (lf 138003407855819)) (lf 1056889)) (node (node (lf 3154255887) (lf 927851479636181008) (lf 3154255887) (lf 3154255887)) (node (lf 1531963) (lf 9150666047623862812768) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 311332) (lf 16443547845) (lf 16443547845)) (lf 3326259)) (node (node (lf 5838921751) (lf 7896134288639582126104) (lf 5838921751) (lf 5838921751)) (node (lf 127007486189767) (lf 1004418177570586674) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105585) (lf 103365502369834) (lf 2105585) (lf 2105585)) (lf 3162467)) (node (node (lf 778255) (lf 8043681231726390607918) (lf 778255) (lf 778255)) (node (lf 13893197967) (lf 107756703219720) (lf 13893197967) (lf 13893197967)) (node (lf 8255332411) (lf 1098986069003403332) (lf 8255332411) (lf 8255332411)) (lf 138546787147792))) (node (node (node (lf 2617368583) (lf 1135026963804553306) (lf 2617368583) (lf 2617368583)) (node (lf 63225610018867) (lf 8265123239698251857992) (lf 63225610018867) (lf 63225610018867)) (node (lf 12839492374438441861196) (lf 909804097791148044) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3293443)) (node (node (lf 1224996691971768328) (lf 1117005965339246608) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9224227824150619963546) (lf 1004400582834143244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282196222757368004680) (lf 107764756545572) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3547567)) (node (node (lf 1261021641035644936) (lf 9150593950447406153752) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1477220814650114056) (lf 14966882372) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 68727597867061) (lf 12617924658) (lf 68727597867061) (lf 68727597867061)) (lf 3457393)) (node (node (lf 1318945) (lf 7600959377255090946100) (lf 1318945) (lf 1318945)) (node (lf 131955221430472) (lf 891810587452260360) (lf 131955221430472) (lf 131955221430472)) (node (lf 70926889492573) (lf 16375513196) (lf 70926889492573) (lf 70926889492573)) (lf 783715955829489692))) (node (node (node (lf 2885902347) (lf 1116976278524854288) (lf 2885902347) (lf 2885902347)) (node (lf 1387172460461703204) (lf 8855401037858544992332) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1585337444088922144) (lf 81370840072212) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3178773)) (node (node (lf 14161240211) (lf 8043483061248158040088) (lf 14161240211) (lf 14161240211)) (node (lf 21475885088) (lf 9932890132) (lf 21475885088) (lf 21475885088)) (node (lf 8389501035) (lf 111056849027108) (lf 8389501035) (lf 8389501035)) (lf 3244363)) (node (node (lf 12550643867) (lf 7527109337371195686940) (lf 12550643867) (lf 12550643867)) (node (lf 129207314768011) (lf 1826908) (lf 129207314768011) (lf 129207314768011)) (node (lf 8121147507) (lf 1098976173398786098) (lf 8121147507) (lf 8121147507)) (lf 3391869)) (node (node (lf 303139) (lf 8855364995867386429492) (lf 303139) (lf 303139)) (node (lf 8929206034056095482002) (lf 884744) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1056887) (lf 927840484519739427)))) (node (node (node (node (lf 1335429) (lf 1008916274136809507) (lf 1335429) (lf 1335429)) (node (lf 1053944579064422562) (lf 8855355989767643299894) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1108007568553951430) (lf 9395552268) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023647)) (node (node (lf 5167620109) (lf 1008905279020367888) (lf 5167620109) (lf 5167620109)) (node (lf 16577388723) (lf 9298140911126400680014) (lf 16577388723) (lf 16577388723)) (node (lf 8929278100447367282850) (lf 909808495837659156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559)) (node (node (lf 10268876933) (lf 8043681219631762702360) (lf 10268876933) (lf 10268876933)) (node (lf 15369609413) (lf 134155384815652) (lf 15369609413) (lf 15369609413)) (node (lf 16040943791) (lf 13153894438) (lf 16040943791) (lf 16040943791)) (lf 3244381)) (node (node (lf 720662262378037388) (lf 8265123215508996046876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13758980293) (lf 81366276538376) (lf 13758980293) (lf 13758980293)) (node (lf 1693419988264583272) (lf 891820485607211076) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 112161125400592))) (node (node (node (lf 2483134469) (lf 981896879892283468) (lf 2483134469) (lf 2483134469)) (node (lf 1360147563759878158) (lf 9150503904843137646664) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1126021967331803290) (lf 12617613324) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 17249050873)) (node (node (lf 13892706443) (lf 1117002666804314128) (lf 13892706443) (lf 13892706443)) (node (lf 1414197357163397146) (lf 81370235961352) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 7047274535) (lf 801734195516096548) (lf 7047274535) (lf 7047274535)) (lf 3473719)) (node (node (lf 14429659287) (lf 9150512885654113337368) (lf 14429659287) (lf 14429659287)) (node (lf 118211393151111) (lf 107764756766788) (lf 118211393151111) (lf 118211393151111)) (node (lf 7718199347) (lf 107763548586026) (lf 7718199347) (lf 7718199347)) (lf 3309923)) (node (node (lf 1319055) (lf 9298059828740921819182) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 6979616776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599019) (lf 134153707094086) (lf 16980599019) (lf 16980599019)) (lf 900803493190197272))) (node (node (node (lf 13355901063) (lf 1117024659922944112) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319405306755432466) (lf 9150593976835685220424) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1826911) (lf 9396125708) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 3422724115) (lf 1117010363385823248) (lf 3422724115) (lf 3422724115)) (node (lf 139100906021021) (lf 1004418175020449804) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315742795) (lf 12617318436) (lf 7315742795) (lf 7315742795)) (lf 3260741)) (node (node (lf 10805780629) (lf 9298275989428408090648) (lf 10805780629) (lf 10805780629)) (node (lf 50033081294923) (lf 1099000917779185732) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104933028083) (lf 882803390479368242) (lf 139104933028083) (lf 139104933028083)) (lf 3178869)) (node (node (lf 6509830173) (lf 8855337974269622157364) (lf 6509830173) (lf 6509830173)) (node (lf 1728595) (lf 97863783038984) (lf 1728595) (lf 1728595)) (lf 14020102025499227553884) (lf 927831143905607708))) (node (node (node (lf 10403029131) (lf 900805692213133328) (lf 10403029131) (lf 10403029131)) (node (lf 12148170901) (lf 8855419052257054507084) (lf 12148170901) (lf 12148170901)) (node (lf 942183) (lf 97866467393556) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 15944596496403) (lf 7600842268271616311320) (lf 15944596496403) (lf 15944596496403)) (node (lf 581699) (lf 1099000914557960212) (lf 581699) (lf 581699)) (node (lf 7584194637) (lf 753700) (lf 7584194637) (lf 7584194637)) (lf 3490125)) (node (node (lf 14698111115) (lf 8043681221830785957916) (lf 14698111115) (lf 14698111115)) (node (lf 8634058123378647646346) (lf 884831) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986896951) (lf 107764756840516) (lf 7986896951) (lf 7986896951)) (lf 3539325)) (node (node (lf 1400995) (lf 9150548929844295155764) (lf 1400995) (lf 1400995)) (node (lf 16443285653) (lf 7248609288) (lf 16443285653) (lf 16443285653)) (lf 1007727) (lf 918834390481076278))))) (node (node (node (node (node (lf 286725) (lf 918836589504331834) (lf 286725) (lf 286725)) (node (lf 30239724199943) (lf 8855446060660679245876) (lf 30239724199943) (lf 30239724199943)) (node (lf 134154513055892) (lf 76968364376076) (lf 134154513055892) (lf 134154513055892)) (lf 14093889000144529899614)) (node (node (lf 11476885643) (lf 1134992876326060048) (lf 11476885643) (lf 11476885643)) (node (lf 12685058197) (lf 9298167931624653324364) (lf 12685058197) (lf 12685058197)) (node (lf 1990885) (lf 103364025974804) (lf 1990885) (lf 1990885)) (lf 3490077)) (node (node (lf 10182836931263069331474) (lf 8855247886883911794712) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1663171) (lf 107758515421220) (lf 1663171) (lf 1663171)) (node (lf 7584211051) (lf 7248511012) (lf 7584211051) (lf 7584211051)) (lf 3195219)) (node (node (lf 10477894764999764770828) (lf 7600977378459460927516) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 42336231399437) (lf 134155384815724) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130743) (lf 111063291756618) (lf 16712130743) (lf 16712130743)) (lf 109962102112323))) (node (node (node (lf 1335435) (lf 1080973872671359048) (lf 1335435) (lf 1335435)) (node (lf 7315218469) (lf 7527172404258653405242) (lf 7315218469) (lf 7315218469)) (node (lf 51133398278219) (lf 7453250294686092181516) (lf 51133398278219) (lf 51133398278219)) (lf 2105473)) (node (node (lf 918820095354028164) (lf 1080963973643681808) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1499289) (lf 9298276019115222040654) (lf 1499289) (lf 1499289)) (node (lf 7047258149) (lf 81371108966420) (lf 7047258149) (lf 7047258149)) (lf 3391789)) (node (node (lf 6641530511650192507012) (lf 7600977376260437671960) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 56630687948871) (lf 1004418177033715754) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856946281) (lf 7248511014) (lf 62129856946281) (lf 62129856946281)) (lf 3375457)) (node (node (lf 270359) (lf 9298275991627431346204) (lf 270359) (lf 270359)) (node (lf 61028197556295) (lf 9932275720) (lf 61028197556295) (lf 61028197556295)) (node (lf 140754200477940) (lf 13154091076) (lf 140754200477940) (lf 140754200477940)) (lf 123151745310736))) (node (node (node (lf 10000375941) (lf 981897979403911246) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 8855365006862502707272) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718605901) (lf 107761535320076) (lf 68725718605901) (lf 68725718605901)) (lf 17248952545)) (node (node (lf 9346855575561) (lf 1008918473160097808) (lf 9346855575561) (lf 9346855575561)) (node (lf 138001394393259) (lf 778248) (lf 138001394393259) (lf 138001394393259)) (node (lf 135255904018630) (lf 11408850980) (lf 135255904018630) (lf 135255904018630)) (lf 3350935)) (node (node (lf 14429905047) (lf 9150548914451132366872) (lf 14429905047) (lf 14429905047)) (node (lf 8486466154191170060422) (lf 1827004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577880275) (lf 11409260586) (lf 16577880275) (lf 16577880275)) (lf 3309929)) (node (node (lf 1564827) (lf 9150593962542034059310) (lf 1564827) (lf 1564827)) (node (lf 16174932169) (lf 103365501861896) (lf 16174932169) (lf 16174932169)) (node (lf 16846250203) (lf 13556842570) (lf 16846250203) (lf 16846250203)) (lf 927831143637172248))) (node (node (node (lf 40133852274697) (lf 900803493189845008) (lf 40133852274697) (lf 40133852274697)) (node (lf 8929061900174174208146) (lf 7896134317226884448332) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1843423) (lf 76973062553612) (lf 1843423) (lf 1843423)) (lf 3326221)) (node (node (lf 10134659219) (lf 1080987063388209168) (lf 10134659219) (lf 10134659219)) (node (lf 138551150198940) (lf 1099000914021089292) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250187) (lf 107758314094628) (lf 16846250187) (lf 16846250187)) (lf 3227975)) (node (node (lf 3959644179) (lf 7600869292068403839004) (lf 3959644179) (lf 3959644179)) (node (lf 99740291233317385788735498) (lf 111057050501194) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712114405) (lf 11946131506) (lf 16712114405) (lf 16712114405)) (lf 3375481)) (node (node (lf 6509830161) (lf 8265060178308352278580) (lf 6509830161) (lf 6509830161)) (node (lf 12470512451469747699730) (lf 107758314094600) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 140754468946164) (lf 900827139535339566)))) (node (node (node (node (lf 548871) (lf 918844286085726280) (lf 548871) (lf 548871)) (node (lf 10847144912192639614982) (lf 9298239976024551850036) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12618104422856248672278) (lf 9395535884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105567)) (node (node (lf 15944059559947) (lf 1008901980485435408) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499191) (lf 8043744299713359953998) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 107762072190996) (lf 1990887) (lf 1990887)) (lf 3490079)) (node (node (lf 86321931657363) (lf 8855256894083166552088) (lf 86321931657363) (lf 86321931657363)) (node (lf 11953832472922519257092) (lf 122609640030244) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7449960527) (lf 103365501861926) (lf 7449960527) (lf 7449960527)) (lf 3359063)) (node (node (lf 103914386186389) (lf 8855355975473992138780) (lf 103914386186389) (lf 103914386186389)) (node (lf 59929625468997) (lf 801717702841434120) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577781943) (lf 1540204) (lf 16577781943) (lf 16577781943)) (lf 89620666875920))) (node (node (node (lf 7158066364012550996100) (lf 1135017065582231587) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 164933992267812) (lf 8265069188806141919290) (lf 164933992267812) (lf 164933992267812)) (node (lf 104576584825608357357961242) (lf 9002776796880513089548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056893)) (node (node (lf 1171471) (lf 1008908577555300368) (lf 1171471) (lf 1171471)) (node (lf 16711590041) (lf 9150593986731289870426) (lf 16711590041) (lf 16711590041)) (node (lf 7852564549) (lf 93461307244580) (lf 7852564549) (lf 7852564549)) (lf 3457327)) (node (node (lf 3691192343) (lf 8855355973274968883224) (lf 3691192343) (lf 3691192343)) (node (lf 98531217821732469624815622) (lf 122606955888682) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657395039200723048) (lf 891816091721449514) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3490145)) (node (node (lf 221199) (lf 9150395804158429397038) (lf 221199) (lf 221199)) (node (lf 12322920488879339913230) (lf 93461307228168) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389615707) (lf 107759119597636) (lf 8389615707) (lf 8389615707)) (lf 136350381572112))) (node (node (node (lf 1105927) (lf 1008923975214694486) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 8265105225299742343240) (lf 1466419) (lf 1466419)) (node (lf 53332555702301) (lf 891789699281633292) (lf 53332555702301) (lf 53332555702301)) (lf 3219847)) (node (node (lf 1224988445433233416) (lf 963883575726948368) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7010609527555859234970) (lf 1004384090159480844) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66527500738633) (lf 11945787428) (lf 66527500738633) (lf 66527500738633)) (lf 3473729)) (node (node (lf 10330320810210796666888) (lf 9150566928849641881624) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 40136939708425) (lf 1004413780731969604) (lf 40136939708425) (lf 40136939708425)) (node (lf 16309182643) (lf 93465736871978) (lf 16309182643) (lf 16309182643)) (lf 3375473)) (node (node (lf 1826967) (lf 7379535397975390371892) (lf 1826967) (lf 1826967)) (node (lf 16175079629) (lf 93465468026888) (lf 16175079629) (lf 16175079629)) (node (lf 2072701) (lf 884828) (lf 2072701) (lf 2072701)) (lf 1008889885857701912))) (node (node (node (lf 1812045835) (lf 981868287690473488) (lf 1812045835) (lf 1812045835)) (node (lf 64324987412517) (lf 9298086866831360507980) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843297) (lf 882786895388770324) (lf 1843297) (lf 1843297)) (lf 3490065)) (node (node (lf 12013723795) (lf 1135039055815114768) (lf 12013723795) (lf 12013723795)) (node (lf 1564847) (lf 909808494965243924) (lf 1564847) (lf 1564847)) (node (lf 68727060930667) (lf 108858631045156) (lf 68727060930667) (lf 68727060930667)) (lf 3424585)) (node (node (lf 85232590957988797898440714) (lf 9150395794262824747036) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 120410282221707) (lf 115455097012306) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443547829) (lf 97863783383090) (lf 16443547829) (lf 16443547829)) (lf 3539321)) (node (node (lf 15100813465) (lf 7896134304032744914996) (lf 15100813465) (lf 15100813465)) (node (lf 14430134419) (lf 108857825738760) (lf 14430134419) (lf 14430134419)) (lf 139105000128700) (lf 900818892459933748)))) (node (node (node (node (lf 1106053) (lf 981894675969933347) (lf 1106053) (lf 1106053)) (node (lf 102816082649227) (lf 8855337975369133785142) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211661586583) (lf 1098955282677268492) (lf 118211661586583) (lf 118211661586583)) (lf 2056415)) (node (node (lf 1946296333) (lf 927840484519739408) (lf 1946296333) (lf 1946296333)) (node (lf 1396180759362289686) (lf 8265123242996786741326) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1925283) (lf 891794097059708948) (lf 1925283) (lf 1925283)) (lf 3309861)) (node (node (lf 86321931657349) (lf 8855274908481676066840) (lf 86321931657349) (lf 86321931657349)) (node (lf 13758963909) (lf 6376095780) (lf 13758963909) (lf 13758963909)) (node (lf 16175194319) (lf 1540134) (lf 16175194319) (lf 16175194319)) (lf 3391835)) (node (node (lf 103914654638221) (lf 8265069172313467502620) (lf 103914654638221) (lf 103914654638221)) (node (lf 12249124496039062568972) (lf 76971988058120) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 70926621122665) (lf 134153036005484) (lf 70926621122665) (lf 70926621122665)) (lf 109962102112272))) (node (node (node (lf 2483101701) (lf 927853684363739212) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 8043699260418551283784) (lf 1433647) (lf 1433647)) (node (lf 1126021967331868874) (lf 801717706465624076) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 8657969249)) (node (node (lf 5301739535) (lf 981894675969933328) (lf 5301739535) (lf 5301739535)) (node (lf 67623924883483) (lf 9298240000213807661152) (lf 67623924883483) (lf 67623924883483)) (node (lf 16376438980) (lf 6174326820) (lf 16376438980) (lf 16376438980)) (lf 3424565)) (node (node (lf 10268893331) (lf 8043708241229526974488) (lf 10268893331) (lf 10268893331)) (node (lf 127008023060679) (lf 11946156082) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679251) (lf 103365502402602) (lf 7852679251) (lf 7852679251)) (lf 3195235)) (node (node (lf 10551960966120767406094) (lf 8265042160611307880494) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 16040714439) (lf 108856349065224) (lf 16040714439) (lf 16040714439)) (node (lf 8255266875) (lf 909835983628353606) (lf 8255266875) (lf 8255266875)) (lf 783715955561054232))) (node (node (node (lf 2617434119) (lf 1080987066810892384) (lf 2617434119) (lf 2617434119)) (node (lf 32439150206995) (lf 8855419050058031251528) (lf 32439150206995) (lf 32439150206995)) (node (lf 12839366271999406604316) (lf 115458116829196) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3318163)) (node (node (lf 1204243) (lf 1135020364117164048) (lf 1204243) (lf 1204243)) (node (lf 9224227823600260169882) (lf 882782499154460684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044872) (lf 111063291478052) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3178821)) (node (node (lf 1261025489527685128) (lf 9298167903037351002136) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 13490512069) (lf 107758515617860) (lf 13490512069) (lf 13490512069)) (node (lf 13724918087124272316468) (lf 103366039240754) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3482023)) (node (node (lf 2214830105) (lf 7896107282434980642868) (lf 2214830105) (lf 2214830105)) (node (lf 131956429406412) (lf 909824986230177800) (lf 131956429406412) (lf 131956429406412)) (node (lf 68727329366109) (lf 7248609372) (lf 68727329366109) (lf 68727329366109)) (lf 918820090991108124))) (node (node (node (lf 5033385995) (lf 1134990677302771728) (lf 5033385995) (lf 5033385995)) (node (lf 1387172460461703188) (lf 9150548943038434689100) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 140752589668512) (lf 81371108507668) (lf 140752589668512) (lf 140752589668512)) (lf 3277077)) (node (node (lf 14161436819) (lf 8855139800492854706200) (lf 14161436819) (lf 14161436819)) (node (lf 21475885088) (lf 14966489108) (lf 21475885088) (lf 21475885088)) (node (lf 68727060930661) (lf 111057922768932) (lf 68727060930661) (lf 68727060930661)) (lf 3260747)) (node (node (lf 14698127515) (lf 7527172387765978988572) (lf 14698127515) (lf 14698127515)) (node (lf 8634058124478226456770) (lf 852063) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121147479) (lf 909834889485434948) (lf 8121147479) (lf 8121147479)) (lf 3416479)) (node (node (lf 319523) (lf 9150512901047276126260) (lf 319523) (lf 319523)) (node (lf 16443400389) (lf 16375513096) (lf 16443400389) (lf 16443400389)) (lf 1056879) (lf 1008905283517022260)))) (node (node (node (node (lf 1138823) (lf 1008916278633300040) (lf 1138823) (lf 1138823)) (node (lf 1053937981793255562) (lf 8265069186607118663734) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 999917328870719638) (lf 76971988271116) (lf 999917328870719638) (lf 999917328870719638)) (lf 2023615)) (node (node (lf 81000833945388945089052676) (lf 1080962874132037648) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16577388695) (lf 8855446074954330406990) (lf 16577388695) (lf 16577388695)) (node (lf 1876069) (lf 9932865556) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 12147957909) (lf 8265042148516679974936) (lf 12147957909) (lf 12147957909)) (node (lf 13758931077) (lf 778278) (lf 13758931077) (lf 13758931077)) (node (lf 16040911055) (lf 107759387836454) (lf 16040911055) (lf 16040911055)) (lf 3277149)) (node (node (lf 846764701413228692) (lf 9150566931048665137180) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13758980237) (lf 81366410756104) (lf 13758980237) (lf 13758980237)) (node (lf 1693423836756623464) (lf 111063828348996) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 113260637044752))) (node (node (node (lf 4630618117) (lf 1008918477656555596) (lf 4630618117) (lf 4630618117)) (node (lf 1360147563759845390) (lf 9298077857433082495048) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 9224371956382669815962) (lf 103363489005580) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050865)) (node (node (lf 11745222791) (lf 1135017065582231568) (lf 11745222791) (lf 11745222791)) (node (lf 103916399648939) (lf 93464864047112) (lf 103916399648939) (lf 103916399648939)) (node (lf 7986798631) (lf 103365501861924) (lf 7986798631) (lf 7986798631)) (lf 3506487)) (node (node (lf 12282159251) (lf 9298086838244058185752) (lf 12282159251) (lf 12282159251)) (node (lf 127008023044231) (lf 122608701374532) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577896691) (lf 882798992432857130) (lf 16577896691) (lf 16577896691)) (lf 3342691)) (node (node (lf 1564833) (lf 7600977388355065577518) (lf 1564833) (lf 1564833)) (node (lf 13893214409) (lf 7248052232) (lf 13893214409) (lf 13893214409)) (node (lf 16980599003) (lf 108858631225414) (lf 16980599003) (lf 16980599003)) (lf 900827138058944536))) (node (node (node (lf 108861718642823) (lf 1135039058432458864) (lf 108861718642823) (lf 108861718642823)) (node (lf 102816619585683) (lf 9298167929425630068808) (lf 102816619585683) (lf 102816619585683)) (node (lf 794719) (lf 134149814779916) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 5570207763) (lf 1008926169741606928) (lf 5570207763) (lf 5570207763)) (node (lf 139100905971869) (lf 12818939916) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315742763) (lf 12617351204) (lf 7315742763) (lf 7315742763)) (lf 3293509)) (node (node (lf 87971199107220) (lf 7527055294175667142684) (lf 87971199107220) (lf 87971199107220)) (node (lf 99740291233317385855918146) (lf 13288333382) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712114419) (lf 882803390747803698) (lf 16712114419) (lf 16712114419)) (lf 3277173)) (node (node (lf 2214797329) (lf 9150485879449511854132) (lf 2214797329) (lf 2214797329)) (node (lf 63227757748243) (lf 1098976173398310920) (lf 63227757748243) (lf 63227757748243)) (lf 14020088513050675347548) (lf 1008895937198424092))) (node (node (node (lf 11476770955) (lf 918820090991050768) (lf 11476770955) (lf 11476770955)) (node (lf 16443154611) (lf 9150566957436944203852) (lf 16443154611) (lf 16443154611)) (node (lf 942115) (lf 801722104512135188) (lf 942115) (lf 942115)) (lf 3490073)) (node (node (lf 29138736029715) (lf 8264925054926368129048) (lf 29138736029715) (lf 29138736029715)) (node (lf 614467) (lf 93464864047140) (lf 614467) (lf 614467)) (node (lf 8389501029) (lf 852004) (lf 8389501029) (lf 8389501029)) (lf 3359055)) (node (node (lf 14698373275) (lf 8265042150715703230492) (lf 14698373275) (lf 14698373275)) (node (lf 8634058124478159274122) (lf 1826924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 107764756873284) (lf 7986667575) (lf 7986667575)) (lf 3359103)) (node (node (lf 1466531) (lf 8265123228703135580212) (lf 1466531) (lf 1466531)) (node (lf 16376283332) (lf 134148204101640) (lf 16376283332) (lf 16376283332)) (lf 1007711) (lf 1008906383028650038))))))
set_option maxRecDepth 524288 in
private def p23902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e0439b46598f02196238ac7810e291c3e3c0870e8dff1e0437f46c18f021b0235cc7810d711cee3a6875e8e3f1d3438f416f8eca05ba38ec7650e391bd63b286f48d1b1dc434646498ee21922382c7710e09181e3c286068e731e0c30347378efe181a240c73b09011cd639c84808d1f1cdc240468d8e6a1202345c73f09011a0639e8480836f1a3c0db46738d1a06da32cc68b036d05be340816e81cb19cc07240158cb2005232ac6550029194632880148c9b193400a46498c920052219c461086510be230842e881f118c207441388c6104a206c463081910462318410875711941d543b188ca0ec21d7c465075d0d8617f836086cb0bfc1b2435f85fe0d7a1f4c30107d111c622f84709cc70bac73146a188d21a8223bc46708ed39062358e409cab0bac72a4e7183ce11ca6edc63b1bb538861838e209c470c1c7114e2b8a9e38aa70bc3071c2d39be0f68e0e9c3b0c1c70e4e0585fa3812705c3031c1531c61818c709c2b11a470a424985de09221dec46d0779086e0fe821a843f07f410f421d83fa0872190c303064110de234843686ff0c1c1bf4379860e0de21bbc30706ed0a8617682a085af0bac16b42d185d60b42167c2eb059d08860fe822084c307fc130426583fe09921fac30907e90d1e1828346884b11ac212442388d6108a210c46b084109a60ff826884c707fc131426783fe099a111c1fd04450d261828348868b0c141a24341860a0d021a1c30506850dee183837a86fb0c1c1be441d88d6107220fc46b083d10fe234843e887711a421d443988d210e221ec469087939260fe8e4899af11ac66b41a383fe068a33ec76b0cf939b608d815e9cd7010c189475d891e15c22abc75d0aad1c4e39887128d771dac35d47618cf21d8205dc0bf017600ba189c2fb062539a622f863b08e1399e09e8e5a8d131b543444e6583d2384a731c5c105a111d622f84749cc31454289849c9cbf1cac3b4c76b0ed1397630586130bcd396e235858d066e108a72cc35907660d22709c45f0c7611c470982f69caf011c34e42d385d60b4a23bc1ef08ed1a9636386a49cab17041694e118c7e3842729c4bb00a61354728c06b1c9f1d1c330c7250cc1393605a823e85ab0bac16a4e4b85d6170416a4e4989d6022c1104e478c5215542ed4e45894a13526f0c5210a3a12726dcc8b3012e25da624cc491b520d446cc4c539bc20d62624c353069e36e2622cc4518a631241c28c6298a7311462983831895390e1a984a50625314e1c48c4598aa314c1c78c449c8304f42104e3f85d615042a282d69b630e2c1c38db0862b00fc18a4e3d8372070c0af4e3b8a86100218ac4ab06291b7e39286de8cf31c9433c467b8d8e19ea71cc38f07222e6271bc50d016a08f271ac62b0b5e13e422385dd0a5a1d463ba87770ea138ce3168dda9c63143427d852c9c5f18bc17a447388be18dc239464b8a7203742ac864b04b91ace3b886b29c5b13ec27e8a869c5703dc1fa4e298cbe1b62713c03906213896182805b01860d22711c08106f138860bb817306f1387e36486ab8f021aaa341c7290eee1a0a700c52f1c021bfa056c5bd0b761272055c0ab003202b270ec08106f5386e0d780d09c3316fc2f64e1781020df270ac5c307e210ea709c6d10e5f1cc439745c985d61724708c5130c49383e23384769c1b11a417585cb0c49382e02583208347153c07b8264834306840dc81a29c1309c406e810a9c0f129c1024e0589820164197477380d21a4c32fc7730cbd37f62e086249bf318fc2f34df3800e1b5a186c2fb061937c617d83149bbf02940c6819303a51d2e3b2874a8ca7194c3af85588de31bc43b886d699af16440a38420998b042c33bc6950e9a19da638c04906411bce33f87310ed91a862df843a8d3b01fc052464f860e193a34dc69b02ba049a34dc00303a6056c093464f89d6022c1bd40e9824e0094052400381d2039c0e940018002000c3278037074200d401880ad18ee066466f464f807200dc675464b8d661dc43ae45f189aa01966fe869a800700dc0198c14800302d40328063016e37cc2f8864b00060e8401b8035006202a403f8081198a31c40008c6c800717c43258037074200c405680a9033202041fe85ef0d3a0d5c3278cd70d42000a372c46d0a460ef2327c6f30c9e1b946fc8cec8d43335c1c48cda8d3b046c48c85011249192e01c803719c917c601b803518ea192c01b8031074202b40cc8cdc8bdf17bc30485f08c9700e401b8ce8801307fc1428dde800700240018df0800312840048003097a000434d869d0c96193c3a086f309a613f41b1465b8cb61a82701c69f0dd71c943754e018f021d3a6ffc69d0ee61bca371c7710de1001e32586e28003001c00084bd041937f63b88740998b137c26e8cc48d471dc43514dfb9bea1bca385c6530e1537e600480011bef12ec19647438c9e1d0a6fac64f0dc937ce01b8033181d37c626e83629bdf1bd43b287088df31dcc34e46578cae1be26f6c7710d3537ae06a8de98e5a19b63ab866c9bcf05040a2802e8287050c09f802e9bcb04e409b802e9bc702d40694de1868e0efc1a44ddf81d615141324c01872635da5f6c34d06a62fb2187c2fb061d2e266ef8b89006600dc6004b899bbe2e7401e8b889bbf00d401d8041171537766ee8c5d0722373a6eec393071e31626edc1e905e9) (q (ReplayFast.packedGroup 6 0x1354784c7430db13c1e33e86cd05f13c1626283469d5f087c10d84eb1d5d3c0e388872a9e031c5c3944eff8d8e10c277ec2f71dc7062c766c6870da1284605b80d093ef3b3c18949eb8a1602dc703496f82e205cc0174909825e055a450c8a112de3b3448483cf079227ac4fb81e5016e026c06886690dfe3bcc5088ee30bee3b6276dc1ed13a1283630084109213283476d89eb09fa24246c74efb8e9e14b2725c1751c953be60f384748d53079c35446f18de20c4a77bc3fd07453bd630586130bd93bce3178ed89de3190477746a98c761aa2776c5890c4939661ae8e338a220eb22a4c5490c4936c6288823c8d531aa47194a0989aa280e3a18692935f0fac21d8613084125be450896f1b6227ac5048e590a6a0f244fb8a03049626ba501c1d9013202dc068866d0d9e19a437f89090a220eb41ae8a031c5e38645084e59941a2824450896f1b623bb472c8a109ddf17042f64eed93d6283427c88a112de02644848eeb8156310a745c16303152826450896f1b6227ac0ec8e8b14113ba605a80d09b6336c44b74ed78c360922316c4510c5a11c26d8c8a11dae0f3c50681d90c7236c276bc8a103b2282431d8ed7049626bc04b8eba9daf22845068a090c76076476b4ee782c616c415e4ee58c5e3b7a484c8a112123b3276fc2f70bba386e39e86ca921307944848e1b079e0f244f589f7016e3b7c2fb862f1422026c06886690dfe3b8e1d6835b06ba280c770c5bf1d413b7e48483cf13d60f244fb8edd816e3b660f2809b1d6d3b367428a08822f045c087802e93fb084c15e49d18c82383a484c8a11db627ac5068e1b12120b744e8863903ca13f404d8e891d9a3adc36589af015e02dc35389f70466148c4efc2110491242676d89eb1c363b640f68467141a284431584f903ca3a2436686d10d961b3c388866f0e7a1cfc296852b0c0217f4285850d0bba17644fb89af088e154406182ef140605dc0e989fd12123b7403383c513bd3b760f28a0d1d121b443378edb13d6026c06a49fd82523a5c08d813d011a100c4fe83c501aa0f744ef835108253b6e76c8a0d114218e40f28db19b623a2275fc06701a536c6367873f0da21c0433783c11d7e36c276cca0d141218dc0f48ed78d523a2276ac5bf1d3305dc74c4ed3814604840ce4e1b9daa2834450824b135e02d44b781db05d20b8404b8e1b14123aec06885f70cd21bfc1e789eb1da60f244fb4ed38b823b4a76ac8a112de0ba470d8a091cb3190472c4e1b92de077470d8a0d049622844d780970c763aea70dc8a112de18dc1748e8d13d6077476a8445140616fc04b8e1a9dab1a0c4b74eb58c723ad274fc5bf1d3d3b4e1d6835b06ba3abc5014ed18cfa19aa758c1af1d6d386e1708eb71d62386a767c6990dc13b3605a821301a238dc765c6ab0cd13b2617a8e7302ad3b1e05c83ae9cb33a3c367873f0da21c04337863903b6396475f89eb01323adc05b89f7078a277c033847712113b1627d8e069c27076c2288e12887f172c21f468383ba025c73886830e5a06bc33680d09d870c94760c57f026a104273ec50b1cf93afe1e583c113be27dc2858ebd816e0ebc1a8852e9d7702d475b4eb9808e029a75bc2f71d0e034275ace8f1d6739d42964eb186d23abe0bf843c8d131a243be4ead82da16e415e4c29985208ac6a54eab83161a1634280d09d5315842f34ea7837a072c0af4ea59d0e0bda751c13102ad3a860bb843c9d3f0fac21b4e9d8a160eb274dc6c10f053a661b4843c8d0707743414e9783d6046c0ce4e958d5608f2749c3691d2305fc2e5843c8a63186c211452b8a6217dc2954e8f83b63a22746c1dd1d17113c7094e898c720bda743c66f0da13a160f48e838c763a0617b86a98da21cbc23a423585ee08d435486ce9cff18ec17b46839ce21a0c0c54e7d816e0eb273dc73f0a5d39e62df843c9cef142c19283ae9ceb1b4c3ad4e738cfe1b4272cc0d301aa02dc04c89f7078227aa729c4711c871cbc3ac46718ce2034a11fc511047d1a1633686849c631c2c36e45578e0a155a713c5af085d1d463a885dc9c3702dc4fb4deb83ce026c6f584709c2319543404e099c36062a39cc1b70e71381e068852d0ce319c43ad4df783d639b26f1c0a1005d377e19984229b6327dc3c2c0b701a51e0e10882bc8f0303dc2a782668eff176c25485dc8eef011c6ef4775860e39623b8c3511ca5192e0fd864a8ed718ac7184765871a36c218ac39306291d7e01c8e428eaf16f4708475585f6389a3a6c2fd1bed1cc60fa8e068e4b010c70447198b06169a10ac1f904290d9e17f83668dab07946f1432985fa0ca2197c2fd065d083e0fb820e841707dc105420d83ee0832104c1f704110d8e17f8362840b07d4102425d83f60972188c2fb06210f9e18083e686570bf4195432d85fa0cb2198c2fd06610f8e18083e287cb0c041f2443188c210c21d6c46507591b4e36a86d28ce31b5433841b78e6206da343c7310d0d1bf639886fc8e031cc438046c78e621c62337c7310cdd19fe398867e802b1b1c00a46998d8e1a62333c6c70ccd198e36386628d6b1b1c35a46558e4a1952390c7250e41199639286648e7f1d5c3aa46af8eae1aba354c7570d511ade3b586b68e231dac38846ef8ed61bba072c77701c91cf63bb87748e2f1ddc38b46fb8eee1bea361c7770d851a9e3bb86a68e6f) (ReplayFast.packedGroup 6 0x32ae25e820c98ff32ac6b9827318fd32ae137826d1955416e2a482669b0707840a94d7b83b607940f088609aef35dc1c783851b0535de6bd83891aed3af628580b70da21b3c33787010e7e3af406950598a36127282bc4fb0c5614b282ac0b720a7142c1d7505180fe0882827c60d0c2a179a826c63d0b4d3bfe2208e708ef7111c2d78f1b1e7a1dec0d28efe8d0b076c04b80b70d0a3a2a825c6331b4141261398271160539ae1a68e6a9657406c595822916fd411e13f8264a08b11ac23490438a860fd2281c4dd0a0541062a28570998b01046628204a07f1c3c3b3503d930e0c5c4bc503b87ee169a81cc0250036029281bc0fb0801280e5018204a06b15941745033897a2c82818cded0cb940be02884d500ca0832816c07f043d2dc60cc900e965f01fc0544ad395a6406c56d4b1b9e0e054a580cb69084e2dc2009cb1b165e004c80d8229160140ae7848e4496372c6c597c01320362cba814c025024d409e124824c965f08ac1128b2ea03b0d4c3aa500f850e0ba25b6c64907c21a32009c01315ed2c664c884451509004e5ba8b19201e2d941fc8b791706128c5b6853716f22c8425e801309ba2dfa7d4c31714a9004e21382ff1f521bdc32b870b0d02004c1f4500fa01e2d52214c42b08521ce2807cb1916ea2de4252803f201e1b8434c8b83162a1cc4137901d16712c6658c8afba04e2bea7dfc4271f7d409e1158aea850b1514075828504cd2c661fd83fd16fe2d54813822b1631409e17d83150dae1b8c5b284dd1f5208ac587502580b2130419650239cbe167a810c4dd0712109c1af501f93ce259422289e4a03b40541ff501b88d211b41bfc08b09d60dfa80cc54504cd405e00f80a49edf0afc17141059ede041280ac46b08d238aa809c3570801404615f82e0a01f0e446f845eb8ada17aa3b0c7610ab14036091819ea01702e46d850098c2e183c803c56d0bcd40162358469088611444cc4f2d81721444796500381be14dc70850018c72142c0f28fff9cf60be27fece430a5d3fee31c82f29cf739ec3674ff99c36176a56ac26d15a938ae1848e2a9dfb0a3c1594eb188a602640ec862b1d623bf27fbc577026218d417c86cd0cfa1c443b4815708220d442cf42d58b9605fc16a4ff58c5e3b7e2d78ede9bfb18fc6fe4ff3861a3fc678484d2977706145dd4fef80b208327d4c07307163ea25e8c22517a12e865d0826f04e22e725d0cba104e62ec27f6cbc104562ffa7f5c49304413fa615f8e489fcf3e2c1f14fe58b7e10da7f1c4eb06f93f1e7e3825c9fc312f4028820c9fab01cc26e8fd49fbf12ec1a8805306593f7626e83629fb70d446dd4f23897a3c8a7ecc4bb06a213527ebc6f90c993f561c683629fa70e4c1884dcb8b22372a7e8c48509060ecc1a28fcf803e0dea7e6c03d006e2e4a7e5ce311be13f26259804504093f1e35986909f8b38bc7e1c6590d913f060ed8efc9f7f038c29e83e89f7b1b4c3b74fbb83c20be27dcc6350b361dbc7dbc6d305f13ed631a82f89f67196c37046758c9219d27d8c01b004a02a27d7c01f01513eb6028806a9f57006c01280a69f53109c1b24fa780d2393c2694fa580e60d8a7d1c4bb09a53e861028ecf06213e7e01c83131c5201a27cec6eb0d013e6e36b83129f33194c3744f9782623684379c6f302a53e56029806a9f27124c2b84f7582963dd24fbc04513ee0812278c4f10d19088e03f82229f2313ac04582229f1f00dc13787309e1b3c3426a4a039406134a7c6c48d06f53e2e38586e89413129c50487309f1300dc3984f8784de08127c2c465017206da7c1cdf50c99042606e826d02113e0632a86969eff007c0534f7d9d9a0622194c4bb06513dee2e782e69ef30bac17786769eef1514131467780fe086a084c1090cee1cc27bac59505653dce1a884bb1ee3014c1974f6f8cee08127b6c0451e8d3dae286852c9ed316c439b4f678d721b227b2c6391d6f079475b4f638da6181a1f9c48f068a0fcc21245498a9a15222eec5b10bb93d8625a8c709ebf15842b58de09ebb07bc09e8f5b9c1e3d6630584229c6702e47194f57827a057a395c1310c66078c0a9867d0e5611d27aac17f0b9610ea7a9c6451cdd3d462c782a09e9f19147074f4d83ce284214cc57f026a0a627a5c1310aee103a7a4c6990d153d1e25983129e8b142c2964f43825e15e414c4ab79c5a2adc2808a829b97051c2124da18aee166a07acc450eca36841c98dca81e303d407881d293431134227844113413d061f5841c9bbb37746d34f3f83c238ba79ec62f0b5e111c76f4f3b85d605d40e94f3982ea0b52736c17706da10f209cc1eb027239b278bc1351e2d3cde1098eac9e6b06540014f33857a3cbc17b4e7f842616e40b68e7f1e630af4797c6c30d953c2e78583109e5b387c11e4e4b85ba392a72ac1751ca93cae0f28e370c721aac36482f89df71cdc77d4e0983b219bc3438e089bd337a406849eb8c6e079c4f54f29826a15fc0db86bf052d3c9e088811d005d3c961f584209e4701441074f2180ce055a78fc4e904413c7608081d7031118b60ee862c9e3716bc2ee417182e2044c0ce4f19828e108a769c13d0845378e1fa84068273070c09c81371d2e3b4c6f14f178afe0a5a78ac17d08793c4e010812683171a240c54f1180a212f47084f0f808e0292786c7430d1d059e0b382ba9e17))) (q (ReplayFast.packedGroup 6 0x39cc1784fa1838610ea36dc71d0db5352e25980451f41027e0c2810b0022027a614cc291a95288609781311441394e31b8e530a591dce253835100a61dca5d7c229197d2e365d78b8c985330a46638229181d2ebe114822b175d352e6a58c5d044a340289cd1391d113fde0f08ff6a27339d474b5137987a33641128d309c2301647085135895612946845133894e12b42598db2a2630a1c204512f8a72156273fc6d70dc60d9247cc91f122223e473f891c971b2e341138b8a9aa308946a84bd197322f445df4c29844e30a2896c4ad094233fa3b9c0370ee60812691c05300a2348a895c041174539ee25682048d8b18e473d8e8e8d5f3cdc10986c50d5e402a894c1e11d113106620822b19b941f6109900a9ffb42ec2688ffca09713442974e439c8614aa74bc6390a59368e5148a551e6e26da622c30506060d62202c0f70809188e2d78165089610ba0bcc61502f2188c16b46338c6641f482542bba0d206b60d682ba8ecb05dc74b40f5988a03d43b283950722368a03bc577026201da893c059041d05560338154a24b048c0d051238376383a862c0b7016a270a35ec6af0d793aa68628ea91cc144860f48474a23f15e4328511d867a017a844c1d702024222076c0ed07fd446e3c0828508013dfe00b8f7ea16b31341a88c5a9d5318543068ea88c47188c31080ef2169446680c87810809334e261834898ef31dc1388cd2a22f15141324c8184de3202328c6350ca14456019803518053486034805300a234824ecc9e113b6110c4ec4ca1994233fa6d6cdad04de356a889cd8d1af20d4c5f0511189860d02887c023003e005c0a1805ea21b18d40f08f96a1a733b45dc835119fd168686985a0a20f18d4883510b8262435a2a7c5450a9d442631a863914c1441e3178ab89d9b114c2258a7a85eb076c17a8ecd030d4416271837a9b7f36fc1a78daea20701f403d81d2a203012405250ff802e00640624c498aee0c946248410a1fb139410f50fb810e074a87ccf4b07ba3d5287bc4010812150c2b850f586120c0c1ff454f8a9e1012879c353172943c6314844d08e143be00f83448d1316bc22581650d111d8e226844313c9196e32d8762a1db1c4c36850eb89f613f44f65099825e15e484c50e98c1a186c2d350e78e021b42872c02306890bd60ed82f48d1306243448e468de704bc2bc86f2a1c73da43644f0987ba1c447a546739e1219ca86ed0dd054143861fb8358a1bf0c5c20450dd83860b5a72fc047024d167672f859ca0b3147c82c50d587da435283dcd8720f635fa86dcf5f209d435e0f090d6a1b3134484050d782022c6a86ac421083a05141a250d386120c1420e454f83fe0c242a7849c9cef1c0473b50d184e2333a677c34900ba0a822faccef069e33a22d0cde7084516762d085f50b39433e0bb819ca19b0e5462350cb8106087a764c1311d9143263b4873d218f155486350c58ad6413a379c6f30b3531fe0128021018931d609a840e97db31fc63a90c51a152e865d08beca18f17642fd859aa18b09c41398cd08dd71bac7f750c3837210ea860c1c30541197e09790688c9b197c32650bf864a42f62bb8410a17718dc23a4c7598fe31d2624c1b1075d0eb662483ac99c30d4c1a88ce0a17301146f8508580a642147d1456f863215bc25b50b78ade0c7425b50b581e6074a2e8c5d10e6d42ce5f88fef178942c66a88d41069a3512857cc6718960d346274dc398ce2e641a88c4e97fb2ff46d9834f1b853fbe2608feea15b1c041d74d1384da344a650cca104da35a284dc0f321353f1e6e88c5b072636a238bc7170d952f7e5d5826d17b9062e0b2818b1e352f0e29c8fc6975b09b45e14ba197422eb41368bde82b305645d450ab87d63d520acc26d17b505560ac81a702a93c2635d90689c8b3914784830ca15318d476450a7928a0c9449d4ec983c23b22852cceb182a0e1c67b50238c66408a851c4fb09fa28fa850c17f05ad427e73780aaa13b0e3c6044f67897a3f845f9c06509a52fb65d08bc08edb18d40f08f668ca30bd47de859e875b2fcc5f68be480ef155431480b708ca077c2cd876d0ece19fc38081b71ed21cdc0a98157075a036c03b85af0202040c030816f82de194284dc2c104cd426633e86bb0ed241a40a982710b35425e31485550b354256319909383c611d280bc017202d38166848cf1069a33aa3aac3850ea903a602380e88dd71a7c3758e04a1230e341d64f679e863d9c17a508f806a2ed2846c1e11d05422e1928410a113054c0d681868b6716cc1b2508781d609926cec35106a63672842ce4f00d103a60cc80e8a10703c41fa5023a04611d2840c5790b3d41fe7148754a0fb397c23a4ce382ea0b4a61dcc3b070a30e2606cc0d19c60e346044c0d87260e14606507b870e310a33ac675021541e60778264a0ef01447f0903100d141d67f883108ef718bc3bd4f2988c63ca26b9c1e51ae5042602081089d77079475d464b84e2192a735c4a51cd537f61758dfc9cb302e472c507383ca3ba2837c4b320dd3f360228fcca0e3076c717431585f60c523afc2fb0ebd41be0228310a0db0b8c174906b82ea0b5a80ec4a520393c662c88f18a0d315e414b506787d641960bb843aa0c701741a15061838606ec0ce43f3804205041f9505f89860d1282ec05b03a50ec605c8511076135ce1788e1f1c99) (q (ReplayFast.packedGroup 6 0xb418383090f3633cc67c87e70ff609946678251100a109c67e47e7988a0c241818de906120c0c81b88148f373114415824b0fce1e6c89386d1221a1cbc2fb851110260f248908822a24f1e6c0f282f0a21b02d436886c90cde1aac11e822520e520ae622882b049a46cc409879b1e02142c115810c902b0c141848dcb05520a9c40a882d221a1efa3aac4ab0ea941fe83f806a9cff1304893430f86060c1c1848cf919ca33cc67e8bb9198e109c01c830f00f2138473f4e5383ce03426f4c55107fd11c60f38de908e1206e0f38e52900b0c1c1848805087e206a8dec609086d46ee3238e6ea37304f420f51b783de3d3a396c66d0e5a3be28dac64108ed46ce2918305060e030c1de50cf838606ec0cf4cdb9b2634cc1138cda9b370d446cd4f4d9e9a3b2c80546e581861b92852c24b043d40fe2bb8f4b207e166a606cc0d21493e360f590ce857316c415c4c899912337c1398d96994b0e747c64c7d994a31cc1378c7c9f2712147c951b1a33603dc66b5135828240aa899d133226a33ac2508ce8a35f182c2104ff1861a12f47f851ad898a16141a451ab8332397a8d4c0430621469e29c825ca0eb129425e907493ef12cc4fb502b8b0a10821efc35320564072180c0530602001c32483df1ee53f9e7f38f72a34b3f7c7018fe0a347022c275821e9fa302141da83789f1b3f441d98321002e00647c68344a343076c74486d10cde079405b8e87812e034271dc1e5012e452a5bdce87019d045e2bb8116965338ec2b84b118aca179a56fcb7b23422ca47bc8adf04562c428d0c22716213bb62358eeca33f1524134519d813a3f028cdc14722b3164415040d588360d22067c0cf035203520e6c6310d9a1b3c3b4873f22b2167a0dfc1bf039a057a87dc62f02ca112c7e04f01816e3d92218c4711e0210c2798ce8f02c63cc23e1c21b010643ea3e0c7c30f8200ba783c1e11e0d1dee1ae877a9a8313f42808aba989707f41244c2398463504675822518953f5e7eb820ca33312f4269516385d60bb413e8260a19307840f288709c2307dc708509787423d823b3c62f09f6458c08646b98c5e38bc36690c90d950fa629b83e8857709442bc85b105761d9c84b42bb8d721b0415d519782ee07b40cf51958b0a10728c9c5670abe12728c8c2ef0a4218928c7c5431c8105ee0be817aa31b04f48c5c1eb02bd1df63be85d8a313025c46951878b8612741b8843ca30b118c1e089888a8315042a190649f6f05fc2e582d28efb3edc3be4ddf8b0a377a8c1cdef06c105ee0bd802e86db0db421b443f82fe10fa2e1c5c30b8e12728c0c3eb14f51c6e1f58a6886bf0d7c38d8454a2ff190c752517d84e63e221b0c46508c20d828bdc53708c2118c1f1445588c2117c2eb8454a2f31c2c8ba4f8b9f1645d21afc46508c213741af432988ca118c194436180e60d82718ce3122e945de0c28456a2eb118423180df07c942ee1b0871b8dc61c6a781c05306550d9626e83648ce742ec781841081b3036c06c80dd0ce53f8e17685870c4934ee0458fe299c30b7c2f74bc9803a009c0544bb79a7634fc1a88bc8819b06c406645f5976e33842fa4bb7977a2ed41a68bb6a2e716342114f1f858e3c7a8b8c54904c532766538c95070632722a5c54b0a8e18928b7c5890c4a152c212516d8a8214fc312516b8b820b5a8b4c113024202ea15ccf2f057108fe05c823ea2cf160c2c0849ca2cb0be40d886cd0cfa3c828b1c5fd0bb1034e0f280d2a2c31804624515f8aee167a752c5850b4d034e75280d2a2bb094c14b50bd826242f2790c1df1e4139ce7398e889df318dc77c437386e60ef28adc63d0bcd4566300852ea2af144423086cd0da21b243888f850e6e10b42075155882e01741a351538b0a108a8a8c2d91e7144461a09111229f131431251499c92092287ac1e522713b5e76b82a0821f043c0f6811b21c9410e20490430801439671e819ca097079417b4ebd83ca18e475e82f6989318c4825477784263cb23a9c50b0c62134429787530eb21c443bb4105808204123bbc7011891045e268859e821f0f3c0f684671c1e3b6c30486110c8a0f041e583a1073e3a8408783050142028c2448de522921ddc02d811689131244872410f8556182c76986110912043c245802b09360fd42b883fe821f02840518de502be1ddc08780bb0499122624484990ae243d23bbc0a10eee057a8a6c50b2271452e75280d4a2933d5c8a3d06302bd062e0ec80970315450e2738376835b1b3436486bb0d8206b414b4ffd8aca17ba799c6311ff93a062b685ee91c3159482648ad8c6a07a474042bd8b7e22342df85a90b8222b415e914311c10af610986390a1a0af411e81a9035e3cca15ec6ad0d561b0c36482bd034a3a228a1c5bf0b8222b410985a92286234480586ad0d561b0c36482bd034a0bc28a2c389071608ca8a1c5bf07923a1446f4f2da01638cc759c7010d61374e7968dda821b18e475982f2820f043400281069b7b374c1a88dbc99830c146605135896644d2763c5111d8d0fce2c483f29cdb171c7364e5585ba3952214c46108512db61808b6c98a73114629505f876e417a660c4c309392c6658c8a7e9847308c11582291981308e61182271811450627183769aa334246a88c66975f08ac5d74181810e0b240798180a27f35e46a58cd8a27b0ccc78c513b82ae) (ReplayFast.packedGroup 6 0x89c5e6416b83fa00ac0b58213040e34d489b808d17920f3c1e683c3074212246968d2f069a1e5c40f8f4d102105ae0158237049a05ac0fe81ff1cc644dc5e483cf101202343c9802b0c763aea168c4fd22710b3e04d84fd1c0d0a463208e18840f00ac11b824c82d70b3c0fe802b040e084c148816b046e44dc69b808d0baa09341e683c30742122469a8d2d1a5e0d3475d8796859f07f416742078056081c0b5862f03fa44dc0468ebb0f250a46103816b0522364c27d85011016201c1e78e6510110b3e5e49136852300ac0fe82131a65081e0ff81fd059e05d4013801d014a44da0b5c7b302d62004151802b03fa0b44406821302d620041548cbf03fe34ac24d848b0ae21fe41378d3882d700ac0fe82d1101a084c5918cbf03fe34ac68781e5016a1e2c0f982070522094412c82f10ff21b4415581b7178e34d43e9816b00c63e047c442d183ca00ac05a81ff004e07f400e8e77059e0b440ba885502c2200405287e308c2025c60d8c3105223f0c178432788963c72149c6c90d561b4405a81e51c9a0a4c0db42d183fe07f416882cf0c26430212bcd0f1966089c68c402b8f22092c0158e8510ae18e43c887391092142c3c481ff03e607f43d281e51e0244e475e904b012a025c048822b045213ec5d786d10fbe32bc65e885b0cde1c0472a82df0f0a415440487f700a21bac19382568f5f15b467047aba2d60b823c6c62f20951e1e05b80d286bb07fc0fe906a80571e441ae83cf079600ac087878d03da1ce43c387ab10961f4405b80671ffe3d3c42e47ab8e7207f475e87c703ca18e474480671f961b3c069808d0e7e02bc5c68c4b0a0a3a5a3c3c79106ba0f3c1e5802b021e1e3439c81ff03e607f44088787104e1eec05b850b03ca18e480091391d12034c27d86d100c60184418866f0e0239540689055100602445d7822b045212ec16f8cbd195e1fbc12bc2571fad1e3639c879f0f561e5c3c681e10a1637a42688f530f5d1f0626886c48b730794744402b86ba1e4401381fd003a02940158f4f0b720ab41709136805700743e08027014a07fc0fe802b05461fa43f0916b05d21f523f0c2e10fc11fa60ff81fd0386071476b47e58c2a17b23e0c01d004e02940ff81fd08ee46d4304860d0492071416b82e7226d00ae1e582b30fca0a24143802b13a206f48278c4a80571ce424482e70b7239dc24d802b03fa100c1fa8e0f0c1618343e084228b7307fc0fe81b9037a16e416b47e5803a009c05287e183fa44da3eac1ff03fa0b3c16881c50b731854625435d8f2216e4125835c8f83072c124468583ca45321aec4970e72009c1bd8bc90f821a143ea8edb0fc2026c1ae47e18f1e02741aec4fd0e7231543f0835d0f3e07943f28f648fc31ce44238f010f411f5632085bf01ea10dc1fb85e68d0b190424b802706f607fc0fe87ab109639bc4e887e1037239e48b588531016112434247c18e721f0439c84fd0faa026c3f48f0110991fa677981e50fcb02bc89c850518951f563cf87b30a163ad471a91390f1e1e840f08ea10f1a182423b47c18f56212c42f80b71de516e63c885b904961ce41ea45b98f3a1e442dc87c10fb21e4439c91a1106d16e639c85b90f830f4442047398186148c62545b98f3a009c24b837b106e119428580b70fca16e43ea8c4a8b7307fc8cd883b0056008c01381fd003a07140e582a10ae6182c309858708ee3a8416b88430f8220f440386310262077c2dc816d0e711f9641b850b08ca07b43ce81ff03fa1ff43ea8249038a383c76d8f530c4e1824422884305ae15e40f282f921c6201a3eac60d1cdd1e463c8824c8f6f0c8407a47918f2207943db8e830fd51ede3db87e90f22026c3ea848b004e125c0fe801d07a20f243f2832109120dec6118c0d215e0e141138c268fab2f243dbc24d206e3a0c0f081e903b61edc3f5810f0fa944361e7824ca1e3112c0c4508b88960c3a83fc62b09f6176281bc3cf0fd539de0bf8e769fff18d40694ff983da06722f0c17505c606822efc5e10be6177a37fc3250dfe1c3c1d7860121153f2e0f0914a9f8b0b4c1678fc189d240b27ddc50b1bd13ae60408eb89f3312f425384d49efb160c2634eef8c5e3fe41794e118982384273bc1ff03fa172c16b4e739af60bc26f4c6391ffd369603380d29b3307847398d829b0f0b747774d778c86169a3acc21f185106a689c8759035239da5e8cb8d17a1350e1a98d42988b05947e24bf9807241fa5f7c5ad0b561a3a416c5790b3520ae0b284492339208e6bb8d871afe0e0c6c9464d8c9a01aa40acd4719fa089c6e7481397ce2fbc1a68bf88fcf0b743f3480583d218ca3fdc6351f751fce2518f990e991f9e31f8eee8f7f078c878479b82d2389a3b9c5790cbe469c2cd45db8c5e034a24ccf7d2095125631782f28313076c0b28188861f16bc31785da8613025c7e0430583921892181c22b19b100b602284b307063f2c7df402986060c141d6802d04d612644fb8028860f19bc839402989320c1c0148cf3070633f2014c30719e631140148495061233e467e830f084e088415a880489330c0c5f283051b32014c1848da516a600b41358c4505460ab41558ce50ff620b43df8da91a3a00dc09785790c6a07843b9873105f21a4436680071bda1c1433e87690e9a3dcc7f08d830b3602dc8ab80d907d100b662287f30932)))) (q (q (ReplayFast.packedGroup 6 0x6746628205001a037406d86910d2e1a546f686790cca1cec655820f020e00ec05a81df1e5203644cd90050ab517ae2f3900e891712940218df088673f242598ecf217110365a88427169d0ea605b850b1d890e9e0208a08855f02dc3c681e51f850a960f0848a82db1e8430b860f08ce3a143fb89e7200e3a1423387a10fee279c2f5880707ba11a453d846d14d611ac539845d108a2a1c16c85af145a18bc0b683a9125a0abc5428577054a286c24a81350d9a1b4436487110d8e3da420983a708650ea6233846914f616bc2368a6b08d629cc22e813103c238bc36686d10e221b1c0db840d075210ca2f5c1c1039217ac80688448bd7185c30785ea900f201c74284670f421fdc80489e6900f3a1423387a10fee279c0e081c9108a048c0cf828908051fde234846b100e38ac23387a11d0a29ec3fb846d1316388c580895f044e27f42138b41109e2c924fec46908d638ac5a28b27109f0afc03f824b0435201e42781c10392201c4fe83fb208a3ec40ce49fd88ce11a43d08e8514f627f44c5c98b16562c04115895e93fb201c23384690f423a1453d846d1c46257c4fe8427168a2cd40cc826d15e527f65a08b33033209b4578498b95ca2b4456e8227084e2b4a403c4671d0a1e844228565150a185c30785ed04d607244c5880720360b5c170498b9d0a1e84233898d07f641147d589fd13162b424fec18515f5262e56a8ace900f119c23487a11d0a29ec4af846708d21e847428a7b160208ac4c681650c2e183c42285ed04d618d417a826d100e109c599495f961a109c587484f962a213c5c1485b919a110c46248598496257a428c3fd0bcd213e1378b38908b1e842338469107a2a1c53d844b131920f641b89930886262a41bc44508a22a02407c71713d9202659c826d1629201e170880704da2cd415f8227164d201e3d0846708d2407a3ffc7ff15fa2bac1378aec8fff412459d826d16391fde233846d07ad1e86234846d0f420ddc5b2838916fd1f7e00b8fae8fbb128c2538b1c8f6f405459847a5936e11344de47a18c42185c3d084ed0f4a1edc3ee8b6907062d6a3eec38f07122d3a3dbc049165d1e963d28ae507162da23d2c39507122b6a3d0c46908da388c5bf839515c51e7e2b28e5c8f3b0a8415282668f2702dc6d8457f8afe31d23c7cc7704e632023b1cc6b044a354a34ec1970d39162605e80c10ff910fe2c48141083d0b4e0bf85cb05aa0b4c8d181a3087d1c5e3b189e7088e27fa358c213016a1ac436887168f13191c23b4717847a17dc82546af847a17f44fe466d889a3992248c2291a19009e3a18f23051e009a245c13116350d762d7844b1ddd0c9e0b28326840f3a94304906680ef18d476c4023840e008c01583c9078601dc742883f03ca026c336432589f244e2149c44b0e2d08fe0ec868883e70fac20f402789aa3dd40354023847e07cc01380231d0a00ac05a88090fbe2174313862f0c6a216c42c85c1162108fe0f9802700461e3c3d287931cee1e842228e6483e707cc013802300561e3c3cf87a503ba058c109900b0d621ab439786c313fa17cc23a41f3804e008c01581f310921f7c10981d9012e402c7658ee883e700ac05a802703e61f7431d885c83e700ac1098dd2804f008c01380779d0a1e92013c16b0056009c742885b10920b7440482131e5a402c1ad86ad1dc21b0c79b8850804f009c742802b109218bc75d904b0da21b2433787010d561b54763823f006607fc3ff919b109e0c9401585110f1207cc73f82a90d3e216433082a31f2a01dc3fb402780563a14424862f08ca144475d904b0da21b2436587010d561cf4719900b004e20241ae8e770b52214411487371e3610ac1494027842600aa011c207004600741e7848b07a20c8401380a5005612443ce87d9012e0764336d073092f19b436782f08923125c013837b01e9008e0158237221a2f2424b802706f600ac11b8023091612440fe801d049a1abc1e88321068a03d440787b7215e42c41128e048f6f00ac41b879d108a1e3431786c91d761aac114900a8d5f125c013837b02d600ac16e8ee10f6e20dc40386af10791ede00e848b07a21eda591c7eb02bd25be02e905c8317112c0c5485f813238222ecc62b0aaa176470d8ffa8c7b159431e87d090bb025c75b485790620672168c50b05a121565b68f9a90a70304017484d8362055a425c62f0a023b7a38bc1651c4e1c5c8384589883a3c642c48264908f3e7419646718c5613e478d44d99c1e06ec79244d783be019c3388c4888f3136423c84d68987130c8a743318662210e7018fee805300a48c948418052461a2e1c0290b8505ee014817a907700a48b44831805225ba413c02922cd20460148ea8901b00a4887480b80524162401c02921b520060148f5e827300a409c47fd80523c9a3fcc0291bc11fbe0148e60815b00a405641438052050a3f5c0291bc91fa60148de6805f00a4017449d805212723f1c227045630623f0cc07045232ba3eacd11044a30823e9c1e122750c160e383048a9f121c2a745dd8c5e177208bc631022d1f462df85e6826704cc8ae47c78c6a442a39cc5890e71035626280d48f7707a486447b380fe3c7a3cbc357194902ee0759162813f00a411b802b017500ee01d809e8f2318a4863454f891e153a3c5c63521b11ce624790d48bab18d4840448997ea) (q (ReplayFast.packedGroup 6 0x31de31d909298eb15b42f44c6b8aca238430985e898cf17042f44c558c6a0bca3d5c7ab05d1313e08d900e8a2714542894a2d894628b2422c1c71089312e1768143005e074c07982a0987704bc3e94c3184ca41b2616c449088a28e2312c62522e612725aac58d098d05060a08b54984f1274588c58d1621309617581d2983315948ad4c1587f2057a609ccdd044e34d25f9c4bd17e63c8a3eac7d51971302e2468348980f011483a4c01844e08ac6164bfd894e2ff25e3cbb3044e2f1a5fec03721092f3e141904085cf0ba4173827b16012f36274821c97970bf47084bc989d2119a2f5cb330bd52cfe59f8c3a976f12d41904baf845633fa5a0cc130452332a59fc38d18010b1659f82ed16660b145a04ba98682418c7a84b3f85da087433c84e9167d2e965dc8b8d84562e525a7c21d043612145a74b879cca28e25c1cb3316f20bac2618b79058a11625bfca3d0aaa28fa5bcc21d0436123487745e98c7e17a25bace8514712dc60ef888296db10542004b69850e03a25b2c219057e2d762c582a096b713b424e4b5587de107a5a8c08107792d3e00c832087070e0c6e44b4785d6119c2e2c46b0b89045608a802e968b184c5a247dd8fba19e2599c4e916652d16276858a9603172c8504afd832e2bf2289c51316012d060e98b3f853e119a59dc01701512ce60098348966b04043444b33858e0872598d1ad06b12cae0098346964f16fc8a180f4964b1c8407a4b2197ea2c766d583531ba12c6e7d58e5e887f068c21f45c58b8a127258aceed0b1a1272403cc7d100e43446814b11866e131a587d03100d52c3685a8b949217244415d890a85df0bbc2618e249613130c1a24b05960a324c5d4834f192d2c165828353069a2e92582cba306a2322a2c5c58f0b161272581c23700560bbc10b82c50fd6074a0bdc17b0879147611b802b0a421474580c02921d12bf67d880a90292187257dc4e708cd2bde2d185a508cd2bce5dc8cff06a63392395c86311321cac44e4af1858a0b823eec2c503a51d8602e87dc82171d840854aed86a62f32575cbfd1b3a2fac1a68bf095cf2edc5738d4317952b9e1a6834f179d2b9604e809b10f92b8e62d90f3188d2b7626380ac95b701fc7e2821a95b301f40524ad5838a06f40cf4ad380920e845974ad1877a0f5a567cdef1f7d2b261d08c70945b014425e8fa6943718740544a0981d600ba4fec9fd182a128460949fd894e12b463349a1838a072c07c499b815a179a4c5c569206925be1fb841e92bf170c21b484f830a33f2422c6190879155e2ab83e6907b09cc6c848098a9209923ffc7ff1012313c1128d449013089c1158c248e17170c21e44818f023a4471540118952137417f84270a6e1cd424086f50e160042403cc7d04e609b46b647ff981633c41148cc28fef332460882291a0d1f7620d8f0486db0fac1b647c3857e1e023dbc60b1c1d1e86233801320bd1d5e25990b88e8f027c124413f9ea204fc1fa4725a14628ec2808a628e430dec1bc84e70875004e009896e8987004c261469b802645c233cc0130f851996009919e8ca7004c8c84625802645ba310c01320b5187600991028a97004c2a54617802645b2307c013222117ae0098fe28b93004c6fe4549802615222adc0131e6915660098f3a81e3004c078446d80261d5a235c0130b9111a6009869a8007004c0014467802618920e9c01303a51176009854b21051166009896f06891036275808b073a0dea1d3c9a1107909768d18e90839f00dc7a38e29006e3eb20e0c025044105b600b8f128027004c5ba40d986a627da009cb1516f2004c0b683a116fe08ac5714013802603ec253816d070210045aa901510120972009c0d915ee0ff40098b5506a62b22009c4a72066004c0b6838108ce11b40e0830d0db21d0c269852507b1070606c8af707fa2d52009c0d902da0e041a5831716f22c840e085950aca073c2068f990e8e1b7c83783a715ee004c5b88ad8874f05b41c08f990e8e1b7c837903301f60e9c200826d0f6d10360e0859516f240cc0b6831706960e0420641cf838216545bc9033164205b418b834b0702073c206cb0903a3129472241cf96f205b41c08f99081a1d1a0e0cb1502da073c0e8834b079a2de4590831720660e040e0824d056608dc147820b0d3e103636f906f167d074622e8b04839f05b418b80d9039e187414483cd03820acc14782a1081a093431081d120220922206c46908d638ac5bc9033164205b41c0862103a2060c12682370492082c80d82bf0d3e0a1417186df0e422bdc2e7848b081a11620e0c16d079a0c5c31081d1039e0704126815f1bee092480d8e57074511760b6831701b209ac1448b3f02da0fa61c0843280230d9400883e8839312c4137912e81b305b45bc8b210fba03640e4845d01f601041d0816d0702101c80a87ff04ba08145ae8b5b16621a542eb85390ca5117659080d915ee185c30785e716e22d1a12ed0b91d9e3f220e4cb2101b22de40e4825d15ee11740cc8b0488bb2de459080d90392097457b86170c1e17ac582425d96122c743ee816d070203ec203848b202a1b5c37086dd16061ffc359867b0e76037429c872504ba15640c18b05056a3dea0e4c3a102d903665bc87dd162a0364573822b170d03665718b79206605b41c0846708d607040e4845d0026061401e80fb04e6) (ReplayFast.packedGroup 6 0x464793485b90b6237c6c288c690b72c9c42d4d85888e23aa2e1c467098e170a697cd8d097a345a593c44d088223924d0c24913421d1a558c381164d00461c48010875318ac1d44837906e2ac263ec64f1e712ace3048ab2984f12c4697451f8a3e3612123c4e5048d28260ff8a08964b0e045924b6583b23aaa423c2fd108d07f60fe8b649567185463e49a78a0e142434643ed87da309a4cfcab31346269c221899ea0bb025c4b5505b9d060932814c01920513d1e721846682270484089802e967340e472f4ab39e8e11442228ab2837f06fc59c5059813a026c4414f4d8836074a134cfb10156392c13441c18382119a712ce2504992ce671e83591eae2ce20f1c1e31e99412604d887a848f091c8655047848a093230fc60b0c3d41164d18449155d40fe2278441133d40de3059122a06b068c2014ecd86b20f141a44ab19d9a2ac2213c427118940ce2fe810c9c4b38941245031919a21fc22588c492d325a480f483d990a20f466c49698882113c4b44ad195a20f6a812d09b03393ffe1ab8f189b7b008c1ab8fff07ad2fde6de8bf695a30d5c56841d1897a0742622c0731889360614e82c308cd320e64182731b01406e1758260a02b1c7c22d4bd5869a2f52625c3ff01da0fd2406c80d18953dd60c98f7495632a1c2248ab08e571cac450500f8106403602d80c481db03b4204405f80be00ba804c8e9201222727a3cf471571402647588a5057622ba09fc48f1c5604fa5cec03900862e72803c441089e25f27d9cfb31e4536267c98b5d05650c161dc83588583070c16082a0859b0a6c14e82cd060a074a016c02d1b11401600481a308013ffe1de8853817a214a678ccf10f0137be30684c69b0b0cec5aa42cd83a60b340774d7d82860a826abc1cd2251337630a8dee805b36146ab8d7d005a33727f1d0ed217936466c88e889fb704f42108b158c162c527ebc71714153f3e0bb8438962b184c30d8b149ceb0cd41eb4d919cea14aa21ac435208535566c88d5504de336230fc6130c36187c58a40f381e60992273c4e71c3938e60c98a1a8ccb38e45f583951725070627482cb0382199229ec53d1795394602884bd1ca13f2e4638097131911661dc84589f8b02d47794fc38026074c22c80bd005d017e3f5805e9f7f028c05087ea9f5f18747874db981d61882572cae51b713eb61a08343091a3f3a7d3cf5301553e760f2911e9f3718d405a885c95d715b46fc4ae795d62b9c11385f49ef314dc3f94afd815602a400f8afc9ddb0e7c75c45cd859617325e3c5831dd905165e38be2818305140604be787262f9a5a8c07b16a10306060911c9087210c8124bc99ef22f248284f91837a20ec0ce4f879dd223fa7c0c09b013a3a144414f399e720b548a14f7b898e2d1a7bac113031a004c0174f5f83b221c27a6c1e703ba21827a3c44b155d3cee45e89bb1e6b026c8394f2d924e3b1c47d4f298522410a728ce5109a534f62b0856b09392bb66a48aed1a793c9e30e80a69983191c84f45cd89d21732298c13d162a14c430d918f19813c4e29183d68ec31d841de4f059b9e33f41158c589ddf09ac1744eed8c2616046574edf8672017a76bce8514b93b3e14090109d97148c37280c32291311e1158c469d07148c7414b3b868e007c59d4ec9870a3712698ccd91b1e089c6984ec59ba23ad67ed8bf49d532ee41a88cec9d07030c1244b3b86820d1c1e18b3a9cef048c2044ccd873e02a260bc4670986164a248cc1709223332731c4fb12b939860cc80aa8317088489b412589f618ac0c54115824a0452722c07f1c87090c87e44739c8611ca71ac6cf0e7e38a627d852a9acf006c1fa40ef81de099a6adc265034644d255ac6351569323e6478ce504da356a64fcd67193e09b467e4baf98b62ebc6e84c419882365270dc33b20850c0e6c78303187938466808ca304da35aa501c4a7097a280a56ed04f15b936b66d68ce49c1333e429e8cce9c0f12c46ec42c7858e0b8a702cf2f1d59380e14d82c103a5321e6438cdc9bfb027411946118c3e18442d34ccb832e06440e94b458c362d123aec4830eb903be0778cca9bdf2c440564de78a2a131a2c3c5870b4d189631280289bcb138c1bb4c259d0a276a57dd1170a8a03ce07980ef184a098a271c4e315f5101607584048c4b13a42728af68a6314c43124de1889e26126e9c5fd1dc936c60de83bc9b3b44141bd83790b8e2bda65ec4e91e3e32f41104d6d8c2618242d34d399a72263a6a9cd3b1f6e3e421f8c3f112bd351624783f49a8718d47644d3995160a4c53e4c879aae09b46434d378c5e1e1a69ac0dd188934be01b8f86855f1194157479d82761e72425c447109511fe0ed847e97fb0d445fe4837889e20da338c4470ce120b631a882c991718d481f454f8926153a2a6c54d19150db62e3836c9a57151482340d580ba0352688c023005d12660ec8498988b07dc7eb447f88c23112180c47f0601343e0f590e499e30b547154caf804632ba59ac1d7166933861c68dc4999703cc0e94a1393a628f45138a3f0576284a1f9c26107e6098a664cc8519b209b46aa477d8c5e1df2661c6290aaa166265fc56b0fdd32f6165828c8fd31fa42104caf8fde2d6a078c40101e2410a58acb1508cd31d616d85c118e9329641388e0992f18fc2f64c8b8586098a640c08906f131f6161827b0c41))) (q (q (ReplayFast.packedGroup 6 0x10fc678419f809220c40cf47518ea235fa757c3d7062e0f626f7c18517f5371e1d98e1c9b5f0f4c05d83d69ac30d4c83a4cef862e02ea671c1db1f6933562528ff098c30d440298ce2987f1b7c27e901c8ea333bc66a46b1a0ae13ec3158750860f026c18386b085db0bb42c8846c8be717cc61f4853815a17b21bdc08510a60dea1c2cdc7071a0e141c48daf18c22b4c60541c7838a071a5b4cadf16d1123e56f8dee87df006c1f743f1891e0fc2559cd411d5d1d8632087d08b1b186c76443738c361d820eec58d1ac102f605e8372827f077409f46198c322aca6c4d0411b113dd60238f7487e3121c1f84f6395be3eba7afc6350c762972052c031014a2e227a6c6390c5e2a2a70ace1510813d1e0298f831ee537866f08453089a25fa6f0cde114bd3ce60e281bd033933360a382b296cb02dc5b245f181023332089c0230225009e36b86e10db237b433180268b6b18e475d425b8be23c8a0b3c5b504b6059a57dc1eb1c7a067a3eec17522a21f7254ec1e505e21b4433780d1016e2a7457d8a6b088e2a5a57dc66d088629a254eca6f153a110455147dd95f60b5a0e3c1c3038e1f72793cf4d08cd15262c2903b232903ce2a480f29e3f34641158c1a9d93182c14e88089d5718e42bc8f630b712c5658a841c9b97009400c82170e8d11660cb845919952da65b4819902ba056c7d743f38f02372c1f94ea9873e02aa5bdcb7b0b7139de1d983589c9f3b246e74b5b815a2d6a2cec59d2129327631a859890af008c00d80211f62215a648cfb104cd323681281a08fd332743f48c910712323271cc46308c229c2715c7f904990dfe69d83c106fd1b6e36d8df085430a841594c9585160aca3b0c1cb0ec12c6664a8b18859b274c04d889281e70b340794c4f8ab2313a703ce0f0c8e0f52216c3d323760f5215bcc711a1d05be1fc8358821714e406e810a81c307842bb8fb880eb18c42bb850d016a077c098846322523cac36686d10d9219f438881b70e6e055c7a58075085a038415b806100c605ba192c50b064937f60ef80670c6a459406946ff816e1e1437f86689bbb44e4368866f0e0242440684db99a82119a6cfc26104c600947f54d859e3e3d1a6bacd751bb91f9630687e49aeb35d48668daa824304840ce8049080135d61c8838f18b935be1c7843289b30fac26c8e0f0c26430a6b4c467053a1a6a581cb030491358619d84229abf22a4478876d10ed35567f08be49aa3291405c89b69a9b39241d14ce380d2393c7ec44e9843e086c2748ce29a8313a410f4d3383320a1c58d4d2d84d610ca686c6012045342e1c48d9e9907320c66a4cdd9302295c87d8a629817302c6eb40878536021a656d19b028e021e04381d2960329ac80589c084bb09745804ca79a822a3427d8a8899372a8480589c6992b0fd48224a2d806a28b2627c0ef054117362a485cd08cd2b762f38e5d15b9083e25e820e8a8f105426285470b2530fe2fd8598868f130c1a34c2d80e60d923c7c78f1aea34341368cac981734141138d4c98033a1452d42c997a2308c1a985d0810f021c1648feb01dd109630f8424968336cc6af8c95021233aa1c1c38f07050a4e534829314dd2cfe5c38977185a28da598c21b043a007c60549ff8f3e23824d2cb3f20f51ffe2e88bd106a21ffa4b4c11b1a1d21163ba8d090952342a3bac4a709461284686472b97ba2efc1378bfe8cf32fdc395867919fd1cae754826f17b20d446b0440592d2101480f45c79eaa392411085c7086d19e61378d688c230e541c58dc8839b13440e645d19aa217445a045e98a0237f22e8cc011aa1161e1028e7b1c0d116e0c2845a88bb0ba417085c122b511266838ca704da35ba202c9a5089227fa1fac46f207e2c621f6c44f08822662175c5270ba104fe0eb8f5e81db04fc2f740bb817618fc204824b078e14cc25b80ed0fa2008c1ff85ef0bce065430c85bb19ba1172076cc9b017618fc12580ed027f0b842e085e681db17a42e08bcd1a6102ee204813f017603b464d85350a660b8c6c08404827f03b42048c9b189e0d641e385350a660ba4171818f032a0bac1ff8013027e0acc8d68d76827f0d648cd813f0692163c70642d3968e36e2076c40919360f441e680ed0236056c0ae811d02220b4c05d8f27017614d42998db9101234b414e83a708ce0b2c6998d93045230fa169c40901da05740ad811b079a0f4412580ab05a60e9c6c542d39f6e0b4c724913685a7211433c913681db326c01183ff01da1e040d1829d0a6a14cc2358d85096e0fb2076cc9b01da0ffc1e683c708121cac8bf86431aee18448748d6d0e32161c2a58b3104960fd475082d31c921dd43ef91368e57326c1e683c707a2102407d82b30496466c3954b3182da2cc2395cd550e5536167158d2d0f0130be1138c2e88bb117463f83f49a5b383414e8fb6827f0d6409f84c5069133be1138d2c827f0d64715813f19dd326e73b9131079a02ac18147e9871e0e1464d43ef804a0fbc3f4443f9e3210fa202c40510112c9e59382e09013406c404472b8e563a146c24def8156011c71c4d859416431477989e68ca7163c3294b2796020a747064a9198be30cc1378c0e8e2f1c5c7eb4a0588be118c2328a90934b25a44b5483789021002407c60b1bdd1c5e4078717088228121d3c837074e26344d28447133904660ae804702b6) (ReplayFast.packedGroup 6 0x4184232846108c607b40ce81770dee0d5c1e28e6f1eb22a3a37bc35f08c2118c52683f7235e39ba374c01d20c20d7c2308463073a1e5c37481ed033a38840bb83c512de2932374c797003a4184230846308be1ba452a81f3149d1ba63cb839d20c20d7c4b786e195c21814231845f14e628141ca83c7155643d446d432995c22c5c1158b84803b2b8400e8af5073a0e041af83f7062e1b840c28b6f16ce460c8ba401d86be2b8400e835707ee1ba455e8ac3158a3e2c19446e995ea2d7c36dc6db0dd245e45b5401d86be12d419083f7003a1bdc57a8761830a2dca37bc35f096a1194230846308be25e44bf897b12fa2bec19d879712bd1b86232845f12f20f044bf44af95c21f741fe835e86530ca436d8acc88ab0d343708e6a86bf1bdc5708b8116ee2df45b9835f16c62b1c22a879716be12bc57a8b8108ca3f7c376869922fa2c4a257c455074201242578b4b033234cc38ec0a702b6057430e44af895e2b1c5c0853708c2118c38e8fe716bd1c7622a8b810f2e2d8c5b9835f16f91b6e23284631e0512be5b583f908ab1b6c2578039170211545b946db97022d645ab835f169a1bdc56b84091dda066459e44af895e2b021afc38906bd12be5658b131702011422acb7d095e0e3c36d84548def1bdc5c08b7d007e12a41c98df10dba1c7c427470984522cb237bcb7d0dee1f74384839d0e391c265be86f70e121c745b98b7d1702118c2eb8395045608a457f8d3b13061d844b8471d84562c2a384cb7d17022dac8bd87090e3a213e427885695f73d0430584d8926b054449a4a33883e40dc20e498387d629e237bcb810dee2df24b8c46108c6117c8c08a728def0e342328fd50dee1c7c22a885784562c5a398c07308ca11841c590bb0e61213e1ca84548fbb2d641158b068ae31b842b8471b88ca1184231871b14cd1cee1f58a048e63118422f838b22ed1b866f983288b97172c7504663807e15c62558fd2865711942318053069e0caa1c1c3831a1636aa15bce4f1b4d05460338ebf1da205420dfc68f0a1a37d43a18f7109aa3804763413ba1d627a42808a0e826f005c00f8b22824316e487390548063046c09082ab00620f4476d81eb1cde102457d860d063609341718ea71605048615580311db607ac158875d1c1e2bec30483c505c60a9c7538d0f0fba2b4c0df410f946628fc45980b70c5e3ada018c10f03d600c4090811b231a38f415b84831655048608d810f03d6383c3048e0700620ecc750918d10ae410a018c10f03d6381c707860d0c1246dc8dd8edb02963d7408d918b1c7a3a9c687813b026e433c1de85f100620124204812101e2150c695828906e215c4618849f075a40b439282371682052c18986d70dc237b433190b31a4601aa391c01306851a5671a878c8cf70afc6b446679dea131c429445b9d8a08ac869403b879e46d401d831d00463b6c3208e0f037206ec0de845b0bc6199c2ae8e2b15ed199e22d828905c2199c71f820c8ccf0acc17081fd0499116e01185ed0fca16f42e085bb015a083411080250ada159415986211ea10836011824d0ff2409a0e4c6410bd900ee18e80231db619042e78fa11f5a0f3c1e583c1074217bc2f3899b049a0ab414384b90b5209ac13d823708de0e0401d41079b9e061462e403b8076199c7d78b89020e2e2422d81c90cf601441068ded0d22161e39885868cf7349c0c28c208ccf25c481e898310fa2604232850b1d55116e4278c0e839339ec11586950e76317c0e48c3280772e247d7803b020f041c22d8b8d17762e2a22dc45b108a2f040858bb088b708ac2568b9b02162e3a083cb8917322ffc5df8bdd0962042a01dcb8918d2373c62e818508b61c8c33d8667020e019c01d4c699f6e303c73d86910d2a37b439d8fc318d2072461b4fc39fc230727dbc22b108a340c67e8ccf030a042a7d7cca3180608ac6394fad85463e826f7c89313ba3c044ea4b99975637bc5cc4fa18c82179c2e085ef1db60b82290c52104913c9e0808c8495bf2b7c793445995be1162627cadf189d2c5656f8b149b0b2b7c6c24d6995be35a21a3cadf068d021e56f808681e72b7c0794e0395be380a656cadf1959046656f81188b9b2b7c2e6462595be18926c0cadf1b010b4e56f82d295fb2b7c57e45c395be170a0e0cadf03813dd656f8f749f072b7c7ed4a1b95be286a799cadf1f8514c656f8530982f2b7c60b40ef95be03ba665cadf1995138e56f84e29bcb2b7c6f24d9d95be3672078cadf01e12cae56f8b2a96132b7c5844af795be2bda3d0cadf0f41004e56f801289872b7c261469b95be1a6a310cadf0c41187656f861c8a972b7c2a5461795be185a307cadf0c1d156e56f855a88db2b7c236446995be11a2001cadf0005119e56f846683a72b7c0e94d2f9e4a0fac7d043df9b1a2f846bc8d2f07bd35368288d4c9e27025c4c04ebf83be3afa484c1e1121137760f2850b016e37742dc45c58c2617125d2cba517e9343679984d11a193c2e73783d69cff0ecc7d64d4b809217c235ec4c100b201140fb84ab05f641bc6038cf11a961b5c2798227000e37b4346874d065e3fbc73f900b04aa04d435e90688cff46244cb40cd80ce19fc33780cd1e4136e6495892f11e621a4092893284b712f412d424795be091c6dc45198a323c4a783c07309ba3c42764cf071b0533c62528f0a887f)) (q (ReplayFast.packedGroup 6 0x2b240da81ab03962b548a990390366410a0d5cac9080210fc0d58381079e18543218595004614942e183ad22661d4418686d90e8611e46058c8713b106d62d184c70c4906ce30a85c28357100430a80ab1f62433c2169153086a0ef20d1c1150aca185432185a300460f341e383d101563ec4273835915a60fdc7e781851ef618820c2ccdb19921c5a08ac6150b46190c02383fd07f62ce42f88193022a0ef4079835916720fec02385f107fa18540118525085a0e041d68f7d0c4a00b208acb390c86011c2f88615004614940e5883b091e3f041c083ad1efa0b4c016cd8b1af200b466a8256803b0e0c15b400d83221162002c005158e2ddc589811516d6007457a8353001a052c0e78b1e822b0d7c08a875f01b21b5c135826d1bda2cdc0d1828f1e462c7a002c35f16a612d4002401d9c621d7a002c005003a2d7c5a9815186ae2b22014c05d0042011c0c681931e650036252803906261b643a186dd0e3e1b5c382801d0c0a11840d581b50bf2118c22f80d904d600a41f283e3001a035c23e8f9f2356397c2698183059e115c5a44029803a03a45a14005805200141af8b6b022b0fec57a4029805211545bb402996a60d7c00283f716d5001600e835f07ba001425a83fd15922bd41a586db158d00165a980050dae001c014400588c2118c08a83e507c6001423d8313069e2b1a08ac7071bea00a61958ac6803b00a457a8151003a13640148151003a12bc0c283c115c211942318761132900760a88b7d022a2b841bf8761003a2b8418a86dd0e3e0e4c230845f08ae1c220c2cae1003a2df41c9815103660f240c241b380520074185871b08010616570801d030a2df41c98151022a0f541d981b315c200745be839302a200a42318e3914ea12bc15d8988836711840da85f91eba136451b892b1b4a23120c2c11502a2119423183c507a20f2c37b871b09ae299a08acae1022a06141b086e30dae00a400e875706522ba20c2c11500520074570846108be2d9c577818508ae1c7c36e875716150546230845f036605444ce8ae1012e237a0d9c15108be06cc19c81c30dee263219cc45f0dee231a0e1c09715c106ce0d9815115c2119422f83c30cfd06ce00e830b03860ce40a88ae108ca117c4cb8a9f036608a439d836c8387119422f86f714d6117c37b8a8302a226340e189711fca38b40d941c388be1bdc0a8898d06e20ecc0d98ab708c6117c539883f06be25c42b586a1038610921b6c46508be05444cb85ff1eaa3cc4517433986d20e8a15dcae10c0a06145b085710d8906ce0148ae115f206145c2415182a206cc1df801d0616118422f83a307660da41d68a5483670544014835f0aa2180c23081ab036a17e4231845f20c21bdc53d8a731f1a24b446382f70da219bc75f8a391bbe3ee4542415188c2117c2328a97140a00a400e830b07d61002014c1b302a200a41af846308be0fec08a84370872184c0e18f251dee29ca0d9c15100520d7c230845f022a3bdc53d415186be119423084630366054415d83fb151e39043058476857706cc014835f07f646f423b4151805203ec1af83c507820aec1fd811502a10aee1e081b3006207bc570835f07f61b843db8e40836700a407d835f08c20fec08a82bb07920f141e08151125606cc53e415188c610dc26c8609146a054446142bb80520d7c08a83fb01f6119423182bb09b2299c2a08840857700a408a846508c229a41af80291ded045600e8ae1070e0e445b340298dee03ec1af855108c206ac2fc845f07f61cc43e08cd709ae00a41d991952372107420f8613038610ec5118aaf0de6252a014c6f706be0fec39880fb0f82135c66b846508c2117c5358a1f152e21247aa836d145e207c58a845f08ca1bdc1af83fb0e6203ec3e084d708c22a5c7aa8a2f14d60dbc1b6884919ae287c3748339066e04540148d3d05751ba637b835f07f61cc407d87c109ae0f620d9c1b31b31135e232846114660ecc26c8a6915320f2c52188d109ae383c23b81bb126e40ac6fe8a9a89af18142328461036a182c3228e411536135c49b44d989b2182c37447c18c0a119423187dd1082299c53a8e39078a28d446181510c1219148328a770f8246120a8c463035606cc0da847702a224a2420c465035606cc0da846307960f0454988cf1482210423b89349083118c2328461151e1814304864520ca2a543e089948fbb1184231845f140a29cc1b48aa88e631bdc231845f0fba1cc42a08a0506d229ca2a0c3cf0c8e15023eec6f708ca11843ee83cf0792191c26c8a688fbb117c23287dd07860d7c1fd8461152e3d54517836d19ae287c1e68a4511a6008c5708b7d0452207c7c1893900ce392455f481f86be119422f90b70ace15ac15dc9f315420aec55147dd8dee0074185846508be29ac1d983c7075a28e22a0cae108ca118c1e48e6f0a811cc6232846108c6117c55483c9151d1bde00e8ae107260e445c2457195c2007401f834d0ae10ca658b873116150076194801d15c20d7c1fe8af5158e2dcc5bb873106a22d8c3cb8b5e8dd3182469746e188c2118c4cc8e39013223622a0c99514ce026446744af82ee3fe200ec01d06531f74570401d895e0d7c232846108c6117c25a801d06521ba437b86e114aa2914527881f0a8205dc420880b033a0cec6d846e1a0c20d7c1ab896f140a0efc37046f7803a) (ReplayFast.packedGroup 6 0x26340df813c83e721fc1e486ff130d06fe8db88f310fe0f444bb806703be0f244c387850cd619f4479887f12ee019c48482a912e505be43f898f0c721e1c4c3413d931e26444c68639236e23cc3eb87db10fe04f44bb82a9225225cc36686d10d9e04bc35d87010e7e05bc78b8297052a12fc2be83c5130e400473e90551e8a1e1c26e86eb094206fa0b7c991055225cc156896504a225d40b785c1183105be4c8898d131e21fc09e897702de1a141e2898682df263c27d8992827b46dc4798067055230ec4b940bb81760ac44c840bb8c6a165443f81e505f21b4438080bb06460ccc184898720aa263a05dc63510fe079417c86d10e5e072c4c6813d23723b4c0f980bb131e39c41d3835907ee397205dd1b902de0f444c68e3d1cca0f44733813d0fb226bc1d380bb0aca0c2487091b88613264431a887f03ca0be4368870106460ccc4c38ec710b102ee31f80bb058f0c644cd41cb83de072c1e483d11c0d072e4c7863510fe16e436686cf0ed21cfc0e583c512ee312426886010b3246d44c98555055625920e5c87f131e16e4368870103de04f44c390551d7a0c8c4bb8359182a46e20d1c0991d6d06168548906829306d41638af6822b0c8c37240c593c213ec4ee407d83ca3ee2014c0c5055a00a432180230a663df403e85650b460b8c2b38b4680fb031403e8fb1056234cc15682a90c86169c6b685811cba30c45698408818b03141e882b1055a0aa403e80290c86008c1ac80490a92068c59787df01563ec42f888311012052424781151ada17bc21e8184822b2bdc25a81148347008c28940c5818a01f47d383d2818b0ab4154824b00fa00a4321851716a202ac7d8880909d234c203ec2ad0a66092c03e8565074200a43218af705520ac47e08f7d0ace401419c811480fb0e841cf8533096e092c32185a722fe2f1c03f8ab307fe152c625407b8c6a3ada016c3cd0156092c1ab8533079a1f7c01683c7005201ec062807d199603541c1834909060c2415181a280fb0d5c1e683c70a6a01ec03e8d310cee40b418a846a80fb1f7c1a4848d214a34c203dc3570a6600b41e6802900fa120c262833700f60c2415181ca86133ec43ef81490556072e86781a38176029e0da8b2880fb0d5c1e687df005a0f1c1a4838300f701fc03d8ccb1a6100b61ab802d032606340cc80130226016e03f8d30805b0f341b6828b017500a602d833f008e00a41e3802d1efe3eac05391ad00f601f46bb828b08d100b601483c70696190c02d833f068a008c0c9818d06120e1c6bb8513008e0a2c3218193091e0fec0e581990a4a2cbc0798823005900a6321805b067e00a41c383450b4e1594145836d03323d4c1fd8fcf034500a6011858300510d16011835715920ff424185a700530d1c0148f7e867f016c19f834515923d84241917f16750d1619f853300b6190c01183e30b4e23841a285690ace0b8c0558fb1168e383470d842c87c7168c2044345867e190c299805b0fbe0d1c1a28e0d179234c21a2c643067e016c3ef8347070e02ac7378c6b03450cfe19f86430a660d5c1e883c700b6008c6d786250b4615942b48567168e0b8c698433f8c8614cc1ab805b0046120c24685830e320cdc2618ca50ad20cfc7d882e31c1a410a19fc24b1f8234c202dc3a107860f3419f805b00ba165480b838119960f7a19fc3810c8616540118347068a0d0c2d3833f13160f7a19fc0a301420cfa1c8c53308cd0e1e271839f1b8d0d1e3098585068d0e0e20b840086ff0b64892433f898a0cfc1f7802e86e326dc75d88b886df0adc364436d808e1c7458d436184f61f0a1afc03722550ce601182e30b8a41b214ec38b084d09a605a8ebe84cb0a0c132826305c1099613282bf1851099613485450506098c81c8265050a0afc12685e50bc6194c0ff8d3d10023aa4276428584d217940ff8285036a11ac28a8d3c850b098c134903903fe1514141826501560afc1cf833884d3151414182632072099a131c2690a8a0b7c16e826704c6008401285e50bc60a746b48d85050a0d7c2b5820c86bf15140ff8cbe850b09141429046867315ac5a243298482086a134c56b04d10a1628b80c484d309a431f83291b0e0a140d0432984d218fc6c383291d023dda194c2690c7e361c1428ad50a8a07fc42984b9192e386429285651db6060c2a885cf054603bc13381d503d6092c5e68fb107420f341c08329065705143a8835318263652194d13311f205143a88ed700720c4c7f986dd1816167480a4269860609a41d08269049a028c0508ef503fe0e7c19482410656064c0048f7510190cae134824d073e0ca43f2854503fe0cac10c849d1db615b419c83d90dca0cec41b4339962220da195ce810f021002194c24d0fca15140ff8e4b050a2b542908b5a84d33b6c2a281ff04d2392c6c3824d043212744078e7507b509a61348b2f003609fc80c42698a8a32442a282a304d10c5620a841b091e1002186c0230fdd0c2600991ac805708dc01587f8800b001475542eb800a0baa167c0051df50aee0028f68836f00140db42b7800a19620e7c0050c0d070e0028736836b17942f18466804f014425e8026836737847428a5f117225fc51c80970c5e3adc05b83c3148906ae52f88b912fe18bc42e81af0611068e4119113147e28dc51c8443170d04562b286150b46190c01181150346))))) (q (q (q (ReplayFast.packedGroup 6 0x64c1ef80031c1e46ec306824d0032048c08d82b30286124a001c199031a000c12585350a6634c403f90a515b61234242827d01d616340ff4003833205ac0c68193049a000c74183d7093602847ba43df833206340c985951ea600a412680031d060f5c1c083a107bd000e02385f100fe000c1208e4300260ef424dc3d707b20e841ac44939076074a247d19b056511f61eb913d07b511ee5cb8be717f511e66b58bf51f1e340209bc023026d109605781af0f060922112c7f7044a089c1158c2a820b037408242478106091a01cc0391ac1006600c8424870718e41c1417183da05c2194c083065111961328bce86bf01141af41c78372071a1f8c49b07e111766de83da85a7262c22e41ff83fe0b4a231c2fd1e8d0bae29482ea88c3025c46484fb1199117e04b889488b7027416344598136027444244579ba644e222ac1471dbd088612182210b7a119a21fc0e3087d10ee2ba81c281c7038c48c8439125e10ec49984fb10d21a141e2892681c710ec4998439125e21a434a84d112623d4c071443b887224bc21f8edb000a10ec48c845510d202ac04b8e5d209a316c2688930887710ec21f44558aa210e44978639087e3b6c0028e8f0d9a1b3c3b4873f0aca24c421d891909a245842cc443b887224bc76d80051d1e1b3c39f863910d20f1421d8926887310e421fce85125910e621f8869016e10e4498863510ba46ec002443990d20f2449380b700520f4448c81e508aa115c12589331c5e1b4436487010d563cb421c83510422174222bc86903ca3b6c0028e730da219bc743445583ca125c3c2443f8792249a21dc50b016e415c42e89331db6001221cc86911f61e4c49344358b1a41b2216c07f2201109e5c88bb304562f8a212c02500fe1d1a211c0b520e63adc33485f71d29107e17b8e890705106e17b8e8915690ffe0ed81e510f5089663182251a9d0fbe7988a2687cf385482143e58b06379a1f1c15b02ba074a01fc03f1f9a2ed40198c08874f03b417441178d561b0408b431186a600e4255869f1bda1b7c3a0831109fa46621aec35309563c8c5f98c3f0d3d00be17f835c800705ac72b807f031a064c504802f15b6090400143879142241c6a189fa86bb00cc2508f06864f3ecc3af4267804a372c13342c7a09200120cdc02d06b106260c7819503a503f671081ed232e388c0cd401d9e9e0b1c1ab83cb003a0c9c0c483fb1eae32143f4828901f9062666b8e0f0312182c7208c94864f0b1c1e580ad09b20f1464083771fa23e4c0e984170516062200ec2c7079613641e280fb003a32047e881d3082e062200ec327058e0d5c00e4327858e03ec7ab835707960d2c07e826b051244fa021c045173901060218041211d0b1e8708a32852707bc7ab40fd815a0f1407e91bb03da3d4c737860b03120fdc2a183590646105c1598f4d189e466c0578c8d011a3adc4658c551d6e1b4446488c10e02414a0c4d013146503f61e880ad000a154426c83c501fa3d3c2c281bb0846108419183dd031234e414982c70da23a3a163c50b000a1a1c38083af20aa06bc8188f1d112903f605680050aa213640c480fd05d232120c4c93306ba24aa07ecf4d0816040419380fd13d902b6056818913a206ec72d80230c8215b42b7899a831346d40c482c70aca0aca163c9d10376396c011864113360c6425b418993a206ec72d80230c82335c7ff83fb096e266a056c9d10376396c01191b5031215942b5856d015a07241329159056506260118641058e102207ecce30d961cf436486c10da21b1c34386cd0ed21aec31a840b070e2cd422586232116062487d8f1b07ba154c07e8cd707ce1c3435a822909f63b9c3b98a1c870f338c367873f0da21c04337863503ae13642058a7d070e28dc1e28a690a1644e429788c509923c043c28e7d20aa023c7b88dfb06c90e1e26c8a7d039a338a193ca8d20e21b4436586870d8e1cf453f832708960624311908b0b5e03f429b877f0aad0e0e31a862f15750d1e4ac8a6100ce23b21a2c64101d90cfe0cb8a1a866f022c2e38d3a862b130c1ac430988ee0aca14ac4b10952341a0f9c1c51f21072e3f187d481df0e84054c0490151006e15f905100fe124c194826701de006c34e41bf85d22b940558c3c82df168c0da855d0ac61fe201fc03f007201145c5416381363aea09ec45b161904d610e8c28822f058c10986ae81c7173c29284fb000a41c436586a710d202ac6dc80970466310c10882e68177387c3c64005800a3a144c64005827a18d400289890aee02ec479887f03ca0be4366876901c60f444bb859f0e22045c1a88ec10269045e05d88f301c621fc0f28117026b0a9c4b94117800a26241e88977026a07ca071c0bb11e60a9c4b98005131204f431a887f03ca0be436686bb1e2e0a643b4898f022e25dc367873f0da21c0438885771f72167c760857f0a72128c07183c5130e05bc05b8e7d1e8a3adc26e807300662f2a05dc13d0c6a00144c481e10262038417c8ec90aa21b3407d87111e960f742014005827a0014456898c800b04f40028977039623cc6fe887e800b00144c680bb211a23ca002c3d1017635ec09e863505f21b3c39f86d10e0221fc1e28987016e102c3eb87db131e05bc2858f451d3a400482a8eb709ba132426683231ee601cc78c86e71bea25cc37a868f0b66001209ece851322) (q (ReplayFast.packedGroup 6 0x1c040db86ab0e7a14ec7198ec702c201bc11e835b09c20c8c1d183e5063a0aec38585fb14aa1dfc0b48bca837f0f3c27382ad037d043e2928a3f0872043c0078ae4837f3d4c0df41b389ce075c0d942959d0a368a0ebc52505620aa42738e8514be075c48f423984960a54125888903ca1e34368866f047226c404d866d142226dc1e489b2847314941258239079e26da11cce650132092c11c89b508860a5627389bc8473026412582390c7a26f211cc09904961aa444441d7813200a400783c304960f3c0f08e2f0d921aac368872f0c5e11d40a7c70103c228544db8a45025e402c7c28e3320fa08441ad8a29044a3a442158a54801f0264125800f16ea19b445c8fc5136d003e7a9809903c238bc368866f029e003c45e809b0cda284452e83c91491003e00780992376053c0f08e2f0da21cbc3df8a150af2075a107d1bb117107de0fa81f9045d075e0a781e11c5e1b4439787bf0d96140442586a70d9a1da435d87110cfa1b4c364862f0b9e0f4c40e88211172295450a850f01363d0c527823320ce08442d48e8303863b9411c87a4829f053c04c400f8132003c280814fa3762dd2007c09903c20aa471786d10cde003c3be82a30496173c0a785551e762dfa0a7c2cd112641cc4d4400f8b5a16ac04c81e105520a3c71786cb0e7a1b343b485cf0546053c2e98dd503ee052c01181d7001e34920fbc5d30be628f422691bb14b9003e0fb84bd23321d046f6868d001e083a0ebc49f226636247b08514829f177c6938dd717f60a545f941439caa0b7413185ee813330040eb8a3b0286442404c8a57029e20ac4c041d79176050c0a7898122120f04523818d816e21720a7c8bb02862984018892103c23ed436886c70cde1b3433e8edb14c6026452b8825105206345288e6f0c16075c2ed8785019e06bc0d88a47011a053c1e080fb1476418422385210841075e01889211db6298c0f0809914ae075c1e0884b1475075e0188921105220940a18a611db6298c0c68a511cde182c0f08fb50da21c040f691090046291c39c80b71d6e02342be8ec9025204bc7ad8a1706460a8c7638c4f03e626e20c6c1e109323ed20a1cf530132295c8db892113fe298c0eb85e1148d02662288a630b7e30642038a3b117630042288a631db6260404c8143124213645288a612212063475b44518286300426c8a51117611447a9852e88a3050c4908407147622ec4c0809908a1050e2038a3b180246dc0188142880f300426c8a510c0a298c2df803b236a3064490813114c2442407087fb1d92154436680fb1e12101a302c8bb0c0a30041e08a47016e18bc7898eb68c0b22ec60084d914a23b6c0188f5314c614be53086291242077c41288292096126636686d30a5d075e4c081d70896059431790710da222ec33780b709321e140a6847e8bc322ec0f0862f05ee1b444c0872f0c5a296c20783c1147511464c081e10c5e0bdc36888bb081e28ec75b8451016e291a228c1e10c5e173c17b86d10d0e260466e83c114b611447458e93145515f607d814d0bc1050e0a189808a7704bc2be81c30a760a5a017c1f7005d180e7488ab3179a3c5207ec3c501f917fe0018eb88bf307946c845f782621f4a2f8ccd1186e08ac6b8446585063dba0d1c4b508c9050e0a18e8d14b5050e88488bb01323adc05b8a471176026488481db034606bc0a141a3834622ea0a1c143236a298a0d1c3c1034628ea2f0c08d018e06740b081b68b8f114c63145c5816619322e1c8130b6736fc1a98d9a857302d405b89b2825b04ac096865484a3094415c8e2e8b4f29e473c8a7086033a1421f830113cd167e10b8d848b3b40cc2ec45999d0a2a0a239c4fd08e5160e1c08d53134916066838c110726339a15dc2bb038628a42d78e911f510d9662f822b1a050ca61088c288603040400241cb8faa072c3f0405389ba12ec17e84a10d1a014c17e86e30c920c043cd836484c303ac76782bf032a0ca404382608aff31543668769105915c622984568adf33d4683838d1821105e8aa84171a8915a617f8c448383090c0e045578a1a210a07cce3d0046017c3f580f88a9732747de8fb4833f34c4816830282d705ac0cf4041808231ba2a4cba304da2f4a2a1cef508d9150616d8c668a5f19f438887690a1f12ac75180530a1d14861ee8e268a1f18bc8af90bd01c215dc2518fa30976154c3a08743000e1a345f7874d0a1e073a28bc2b305c636048cd451587fa4182289c2f11d0a1b4438085131d8e234c03389388a2723fc4478dfd138d13b67488ea105c1064e0018193167113a674289b683c712f4678413f827e078c5b844e78aca35b46fc44d78f8e01d2041c08301160ef20d5c1b31cca06aa263c5e1033913166fb811b219d0d3e1a78bd517b50d3e1a783531ac512fe1cf83bc8963000c72b44ab83c23f8c7da449d83b61114734449ba11a297a071c03101c5124e0ae81f088f712441158c2e82db06240b6445f959e408222dc75d1d99103e229885e87bf04bc2ea882d12123d0c5168d82861f111c18742c7858e116c22f41ff8c2a18fc3f282650bcd07667318958831b07643e380b3016e1fec2bb8d430d9a1b4403e865100ce1c440c68f792179069e024842d15b20b5a0c9c15d02b63d8a0c6c7130cde103c0d881a701a1050e2298ee320e1011e332847a8007011c0cc816b031a) (ReplayFast.packedGroup 6 0x2b4c1ed80311db6000c76586e505b20afc19b83dd075a1c947a9848f0812154470888a11202322c4eb419b867200a400680ab000646ec0cd800f07a60eb41dc8ccb08120a243ae915508010ce629980ab0006065c05491bb06723d8408b43399f620cfc30c861315a614d4006802d1bce0d0c18c833886870f1c016833f0c2602ac8dd8ad30092003404682ab05462bf420e83eb102a2a7442d433f8156012419f8ad30a6614d40068fb10006119c21a829f05120aac57e841908050d0600e8f5308b502060408d9d1f26387202fc8651e02244a011c02300bd0cae01183e683e7008c0f9416f804605ba18ec0230ccd0b760118adc859b008c1bd42cb80462d7209cc02302710af60118d7c8577008c4cd417b804605ea15cc02310190a560118d88850b008c30f426780463efa12bc0231a79091e01185308477008c38542398046162a111c0230b1108860118b22841f008c41341ff8046202a0ebc023100506fe0118800836f008c3fe41b384ce0882083c1071945058e1448f92821f04bc23f40f389f60266007809880fb14043be406f892211ec3b14039900a0fb2006c00d192e16fc03785431c2e17042f7863f0fca008c1258223007212d40a88666807314943a8814504ae208c01c8d8c801b043c2f1863f00de02ac76d807d01e6066c2618191032e0f4c3d0800d07660dca079c24b01561f9c33b819b01e501f6125806f01561f9c33b8edb1cc2043c14485e3050a154401485cf004614940248d4b096a3d84408856102a232bc1a581b516aa12e42b9858f15fa052c03e8ca11c22327c89684d30e8a058c3a583890a05058e6b28cf30212326203ec8a11d0a01f444e410f8c7e01bc011904f1cc202ac76d8197021e02a408b802d06322b7208bc61d18e20f4c201848322aa2d42087c06f1bf202ac2dd8edb1f6239842df80230c7e12dc4cd8add005a0f4c28f8de280df0f3412583a100de325c7e0832b001d03ce573800e80df01bc1d08b69081101be03783a1001e18fc1e1824b0bc603cc3f380a1032e064410d8ae70c1e403456f40f38bc6003c31f901716120eb2065c34f1aba35641a88bd280df008c408403d9d0a0aa400787bb11d23fdc7da88db0d9a1b4436485910cfa1a1c360806f007a092c065403d855223a4151889d0f7623ac01e86b907861404463406f854622744419089011a3e047e583c300dd032e31f888f0fce14cc45784671e6e0af2037c1f10b220a8c12585330a6a466c0798467048e31fc30c9136807b0f4c007803d00de04f41a18341003e1234125875880df003c1d0806f1a62092c29a8fc10c1e0eb2037c19703221c8c1d6403d87a6051c8cd80cb007a01ba065c59105460aa429980cb004a14d423385170c420b2c89b40cb85520a8c03785910196092c29a84670a2e350489b40cb85520a8c1e7800f0b22092c31f87e708ce0fcc5e683230f76144c5e8406f8b22028c019824b028e332c01183c3201a1682019c39f054616448cd8cd70f023a4401985330a6a1734698403d814207c430e403383fe1722007c24b019601bc2928033079e00c401e810f001e248a087c0330792032c23783cf0062083c15c8635021e3b6421c410f807a032c01983cf0a4a003a01ec0cb03ae00ce0a784e900de00cc01e80cb03561b2c39e86c90d561b4433786cd0ed241cc04d8e85184a2dd452e83c3148a402c83e822914521e4416e8a5e819701bc06583cf037d032e019803d00de0ba41708ae50c7e032c7af83711cca0e9c132825d200e2cfa065c2e905c21704572806f03561b4438083c9057622f4444887d116622d431a882b1c6622dc1ad84ec807b00f4019806f0a4a36340658193028a321412b8035021e129c2508cde819701bc0d586cb0d4e1b243558d8d007a023401982111f8208cc11684a10196222480588b50786325c0b140cb842201bc0d586c90d561b443378d8d011a14940f281b3016a032c08b823a83673f0404681b305720f241e189b71362399464b87a4836701bc03d89ba8357315417881e5117900f60198d8d19b2129c01e8d8d094e01bc2928b911836045e01b810e807b00f41158d8d00de14945f18d19021f39445f9814b1df900ce08b85cf0a4a00cc1e483c30356003c15584390cda247a019c117021e0f3c019814f9d0a22e2019c24b022e173c08781b30c5e0ae42ed8eb70066023489282d9022e173c08781b3079e18bc17986c90d561b4429282a3036e39b410e91370ba20a243ba81cb1ca23a140a741b78c5e0bcc36486c10529043e31782f30d921aac36887010b9e0f4c12581b70572217477980050062043a0dbc8b3116a22247198e5920fa0d6c45b8e911155045e03781b70792092c0eb8239079e2b9415d88b3117a22d4444887d0c6a02e4671882b0d9222dc08b829105b622aa15dc1e50572125c0684239836e075c125806f117e29944c28f9b1379075e12583c900de3b6c1e788bf14ca28fc15c8076836f06dc125806f037f3d7c742897f1172025c1b841b78f5e0aac24d892483670f3c0d541639166140445f406f837e01bc11c82b109ce1eec17881630da219bc0d941638c762dd43368163117d06ce45c8f35147101be0df823904960f0c27382a9056206cc3dd80231cca00a445c8d51148a297c50a891f0bb614443178e2f025e018c75b86cd0da21b243658d730d76))) (q (ReplayFast.packedGroup 6 0x1a0209bcf5303da00c431584fb07960f1409b85fd0a16141c2848ef303ca1e3434a8f65087e20d441c8a6d0efa1b4426680950122154c2ed86810afa04b47644137a0ae1d6c369878c824b0214806411f87ee0cda08cc38d185902f66db838b1b8100860f78021017a046407a8e0b07f2047c2438e07074a0a9c84381250c2233846e7412598ba315c6198c5108be316208cc119033902f60188eb9004235d4705811f00961e5c088848502a60b3404480228043047c0f781250222047423b84d91c0e18340108223017a008a092d1b5026e0ac43c4803101f6049400281db1e9a0be4368868702c2056c53e86891515058653f90f11519056e2688f4d03b60be4367873f0d9a1da46248d910c02330c540816503360bd2092c031000a22544f489ed024a279209bc2b102b603ec4e98031000a07bc8da84771c0e04dc304816102fe0a9c509416183a60ed421e4137947e22cc51e823f146d013e06b864c8043013c1e284770c12008473f8e3d0879008601084770c12047473f817a804311dc32286090c1600c40f789d1002e007c0108013044205fc73f843707f2047c1f882e50f3a444c509404f83de381c23b86470c4e00c400281db03de27440a5834b06ae05f40278137002603ec0b0817f05f21b443438187023e0b945f0913317f2066c6bf417d88ee18241a48251091a00c408881b7023a047c0be815302f50946241835708ee19140f789d1055643da0f5c4c512d2057e08d81eb02be099c07841818aee19cc0d881808427026c7e541cf87b20f6c1ce86e4833f0d3435e40bf817e11520cec00306d905262d18148819b077c066410b84e2042a0cdc09d08c105d613d867a82730d2c065803102720f6a082c5350721032e08d82ab0196003468740cb898a046c0f582e302ea0674153852501320ce41338ccb0c3a060c0a583c3074244cc29a8533049631fc8068809160a17d4065826d0209021e0438248831725fc04b88b883031cb4729416f83b607a418e415783da156209fc459000a025c4654101947a026c45e4079911e237c79b88ae80df07c40c081d2807b22740e78871020623ac019803d118e140403786430c5e3cfc36686bb05523a944528a2111b63c5c1278ec901f61e3a037c8eb118e140444e88e90aaa365c171819b056601bc15f8156807b00cc67781cf020600cc4758871113a22e401e855511d2190c15483c31d4a229446988db1e7e1b343888ec2807b073c081803311d600f447488710786234c125888f1e7e1b24355900b042200a4037403d839e21c42ca803d056500ce0e7824b0f76223c019810311d6227403c82a9115e2294109825080f3190c08181cf10e2168c23580790496067a019c103039e21c403c855111d623a47c981010f7604fc0d0816f01c2236c4388f3f0d961cf4159824b006640b446382d5061e237a0b7c1cf02061eec474887100f2154447588af201216c4070807d11b600cc463413f87f603ec47588e90c5215447cb88db19ae1bcc45241019f2623a44388079113a220c09f8f27020240a4787818a8207094c0e781030fce22bc0e787bb05e21b243608df90b7e05bc46f41cf839e003413187e7115e1d9446f89ff11d2315436486c102df3cdc0b74263839e094e31f80ed04c6237c2df825284c718fc076888303b60bc42b288e90c6a20ac46386c90d56003412583c3111e234c194900a84a717b41708265049609720e7c1cf056223a20e7c89d11d6155431482f30d9a1da4153882d114901e60a588eb113a3cfc36486ab0d9a1aec35b82e305d21eec2a8807911d20acc070815711b6093c161906704ea237c2d781cf0ef901e615488a500f2093c2a28d5b1e2e236a0b7c24b111d040644e810111d615443148b351f2e237c85588da820721c444e85510f760bc436686b70aca23a415980e111b6466c127826304ee040444140798aa2229415985950b46169403c855d0ac605bc0da830d049901e63dd889d10e20bc436486ab0da21c0436686b70cfa1e9c3d188eb05d20b8c0ba834309f6140427a84ff039e239c463827504f2092c1e1825304aa03ec0818909194232d444788d318c23c44805807907610d0e3be85a90b5e0b5c46f859f0677468c30141cf89f6140411388e7118e092c1e1888f2016234a0abc87111d203848cd88da82a70b34234406986761dbc38188a90f6a23c43d883431abe21dc3fd86cd069e1aec32f867d025e078431a876f0af2054c0ab90992102166c1ef80dd00a200d425e84a30a7201a432e86b3134e1a348d385b7039d0d3e3fd86cd0cfa04bc0f086350f164204477815706a23a1447583c90496235c763889086870d0c47581e911e218d419d873308e90d0e155803105d10cfe2858c48867723c43698fb51bb61fec0ed88eb10ee00c4443432b986a30141368c10863b079444140438fca0c72020c04306be01020c8c33b0dc903c605580f102863b6c19c819b049a3ec40c8800307ae416c7658ad320a20cd41998485065503c60558003067e03c420443419e5e1092078c33f06721f7c055819705120d0419c833f06b2066c12680ab0006065c1eb905b01860ccc73b87b31d4203c219fc19b049a02ac02480a9165e006482d860d1e150ce60cd824d1f6202ac0c8800307aa416c06187b315a6332c19c83b3087a105c20043398156066c12683d520b6) (q (ReplayFast.packedGroup 6 0x2c2400b801f043e121419083cf1cba154417886c90d563a140f28fb9193500ce019800d004200e412585330a6a00f430980691612003c00f8ae305922bcc10d809704561f9c8898005170605d416d8e85079e124c708896a80d300cc01e800d007e0d2c0348ef500ee1f9c0ae4077849600e4598821d05da03540ae8df705be27fc159406980fe14946119075039500f6006824b0a6611b42e48134806700340108039049614cc29a85250702026c01e809906ae00cc55881048067149429a8533049600e41c08021013600f404c835707a2003406a806900ee37dc15582a700661a6c2c1913680ef026c4ff80771d6e01ec31d8a31060e271a03bc0b7016a431484688fc80d3149404c87e718ea00cc77a403d801a0d2c6148ae316f217242e08b091cba005c5db40218072092c299853500f200f41e883cf015630a48d1806900ee02e45bc85c90b82183c58485850b22005c01080f505662edc2a040b9807a0f3c1e8800f00f202ac09e4077807a0f3c1e8800f00f202ac61482110072092c44588c1017201dc191813c80d301e403482f318aa39cc31782b111e101a601e83cf00f202ac61482110072092c36886c90d961c0435586a70196058417482a3055a01a42f48881201621e201ec0791d0a00e412588d3111e220c05c80bd2016084406688eb20e21b44380803d01960aac15182e710e2229408788de819b3a1401c88d30496223c03c80bd2016084483e88af001a05ec89b40bd82de1aac36482f080f33a1401c824b017a1f9c76d88af11a6223c3bb907d06b61ab477086c300f102f612580cd0da21b2438086ab020605141e780bd119a224472c8e3320fa23941ad85cb1161051608180cd0da21c0406586c90d563a14125888f20fa22bc16c803c817b040c06686d10e02032c36486ab049602f4280877b022e30a410891a31666402c750888c822f0f3c66040bd879e00e4125888b02c23b1c10880bc82073a1401c85351cde234a065ce85007201fc2928be10196045c76388d711a60f3c08188c0822f3a14125888f11220f3c44581038a02363a066ce85092a23ac018887703c20bc2065cbfd19b102f603f83d1001e0d4461480f1028901de2888ec71d6608f201cc0bd00720f241258e850206032c4e4809b016a01dc014807b157101de08181e500723a141e480cb017a026c12589c91dd219ac33e83c7001e14cc29a807715720ac44ab80671212109c5e885eb144901de08180391d0a0f2406580bd049601dc4e440cb82063a1408b80bd0792092c4ff80cb12c2268c03bc0b500ed032e08183c7001e079474280bd0792092c065809b05e21b4433780cd1f0d040e742811700720f2447588830f5e040a08bc0bd1d1a0f0c0c180ab017a045c04e817f078e0f0c0558ae3001d05fe1e383c9007223ac1e1824b18520c0c5a7817b85b6040a08bc3c3030602ac01c83c90496084c08b817b1391045e1e183c90306084c055824b13fe045c31a89c702f70ca4211411787860f240c18213015602f41258ebb1056271419d8c28817b0f0c1e4824b017a3a140b7849702f502f61e383c90786003c01c80cb087e3a144638a8713fe37f45424039878e003c1e183c9049602f431780390f7610fc71786d10e5e19bc84988c704d2270201cc3c3017a18bc1e483c70496032c0b7800505f2384c01c40bd878e0f0c1e48533036e02f45698d3101523d8405581970332045a05ec501017a0ecc62e861102fd02f603f83c7001e066c1a8850104961ffc6e191a3017906de1e3800f00fe066c1a985011b55066e2808bf482ff14046e74033879a02ac1e883c705d20b842e0824b1bf21594132825d0066066c0bf822483372c640cd81b7089e110484688f4836f040c82c81b6833710fc739908d007100ce17482e10b8237e431f824b04ca09742998617079a0f1c2b5803322d6320471e8caf07fa0c520bfc2e9006705741ac824b166604143cf824b16662bac01940398da219bc0bd40338c7e092c5998105038e173c0ae83cd078e193c1e8816f015640440bf885117120a9c72e85510a7e0fdc21e91b90b2612e4019800505e21b44397866f02f6399424e83f50c66169a019c3cd015601fc01984a7094227f42b78cf719f6026c14e403384960f3405583d1078e0d2c03f852509a61d2434c8033058e10141028c1080671544055819b163200e40198213036f431403d419b865615bc115844882ff18fc1258533079a02ac1e883c703e20acc0bf828f21fe31fc093819b06023eba0cdc3cd01560f441a5807f0a4a2e947c089fd17e630720bfc2c5056505761ab83c707a2092c59981c7201e041406a81d303e2057415882a70a8e10020becfed173502ee54388c701762c020a9c2e917c101fe0a9807f07422eba0adc0131a2101fe6e88cff02fa054c1c08d2d1b1a089c1258d4902b61ecc03f8b6902fa00340a98381205a43f410d82bf02fe2fb4219417d82b600346d98ce9044e363469f824b1c8a12c43d9867717d240b464982b5057e357406e817d1b6a0a240bf415b82a60e8c125815a82ff2bdc7c9417d984e09bc5e1417b918e27047e5907282c3222c80588c082b7468c2e84153975e03c46c64021804207bc1499146812b13ec0f08e890d9e1cfc365873d0da219bc31c8d9101a23a5c0698767099a132404a80910a0e15f42a98ec9025a) (ReplayFast.packedGroup 6 0x32e2021c401163640a4592403b8052008432089d103720f2c1e2856b06ae0fdc350803b01e2010a01dc3f706ae0ff42b6803b1946373c0838c5d1b9a34046e8861101be129c3908de5198a00942c68e10807700ec1c683951b8a10341148d468077316c62c8b9518ae300c62684a10712445406f8c510e4237941bb806d004a163426d8c330a7a3072010c0210052087c0eb803b236a3b6c4e881bb037a092407681c91de216f46a640ed8ad615942b682e103fa0aca010c0290ad615842b2856d236a190476d80b903fe383c0dd81bd043e09241598021043e00a42b085650ada46d43208ef51de206cc15040298c82179c2dd87d1005202b4625835706320b72014c6411db603b470781bb0fa217bc0a980b9050e102420180290bce16ec15d832103ba359a014c6411db603b40a98e0f0bde0a1c4ff80b9074a09ac0de81d50bce17042d487d10156127c014823f042232f45c4806d02be0014099810307de0262081c6cb0d4e00140558169012e04fc0e6810282d308cc11682050d221b8c7ee8c5082bf02ac17886cb0d4e3c148a2861118a1054e01d84090bde3b6c143834482673ed4744807682573b6c095839f00fe04b66a58e768257087c0eb821f021607cc125410b8286392207fc15f04f64042079c40104ae105427281b481cb21dc27d821a816b03cc00a40afa0ba227203ac0b30002193200ac071137a02bc53288bf013216e436586a70d9a1aec31c8e8514be00544928031130a20cc4178075143215e415589e102a604cc04b8f0114963a0c108822d04023adc04885c4815f3a1452f8015236e249203ac015054e2492038c237043d005600a88bf013218e41624015802a22fc0308833105e026431c85b90d9a1c443b4807104d602bc53280b514a6038425580751e96457c29b91a10fe502d60578a6500e2026400a88bf0b721b2436687690d7618e405a806303be3a1452f84d90546296450c882d025e197c2ea8ec9056e128c0b2810a815f0ab4038c099002a143445f85b90d921aac72686cd0d763cac31c81df106620bc6f49139094212f426f80710b2a096c29d8f0c80e3026445f80151e56077c286913909be16e436486ab1c9a37a425e84a1016a1b4433780d100e2278436586cd0c7201840318e8514be20cc4178a652132135c50c8f2314a61a7c37c84d923361954096868f14b2093c07f816907c2039200ac01514ca02bc15689e0815f026431c8e8514be0aa450c812f21ae3d4c4c24015917e02642dc86d10d9a18e44de806100c6077c7428a5f106620bc6ab84c905aa26140f6809105ce278484c8a1902563adc05781b10dda3b2407f801482573a1452f81ed013218e445f81df0afa04ac15280c305da3a0a057c0990c7222fc75b8f01015e292c1968e8309560bb66568a5285cf22fc04c85b90d9a1aec31c806100c620cc417826b05da3b2433a80dd0cbe0b9a048c09101623ada16ac099099a22fc2dc86cd0ed21aec03082d504d60bb41518a190af220b414b8f43225e196c65542ed825e0b9e1518a1885ab22fc04c85b90da21a1c366867d13c2025c84442cd863e1022164c46f00f10b160f082f90d9a19f442680d28257078417c812b039a22fa095c1e105f21b3c39f86d10e0219bc36687111bfa20cc4178a4b016e1e140908fbb1cfa3d1475b806300c2133426484dd0afa01cc161846302563662161c13101c23d2c8018d988073233401c83c514de04841918358839f142c2ab400d801a073a14ec00d0b31076600681d88527003423e4277801a106a138c00d083d09a6006838684cf00341c14263801a329a12ec00d1c49094e006834684a300347574185801a0612062c00d018909360068dee8277003409d420d801a0832125c00d204d08fe006905a847b00345684225801a1172110c00d214d087e006824c843b00341ec421b801a21ca109c00d12d9076e00689cc838f003448b41b7801a26b20cdc00d13e906660068aa48307003449d417f801a25620bdc00d12a505d600688e682db003444f4163801a241a0b0c00d13f505760068a06828b00344a2413d801a243a09ac00d11ed045e00688ec821f00344534105801a23ba081c00d119103560068a0e819b003455640cb801a253205ec00d0f5902ee00687a8817300341ea407f801a0f5a03cc00d07b501de0068a8880d300344f4403d801a256a01cc00d151500ce0068aba805b00345004029801a34ec82d9141204d00860fe82e0803f10b46984017a3362ea2007c3a10155003600b800d07a2003c00f8b0d001a0f4400783cf004200e4125809b012e001407180670059007e08b800d804200e4125801f011a00340148e85218a441c75b401f9852084400f83cd0042079401c824b1d0a0bc486286d10d9219bc35580d101362c02016c1e505e21b4433787850daa26fa00fc0170072003c1e983ad074204f200bc02103ca00e412580171a620bc4368866f1d0a30a404680f120e603441e780b71385005e01c802d049614d400b8fc109622b4c0828b6d0c1d005e01c824b201e00b400b853506062ccc5c181c7020a183c58481bb082a161400f821f0066058c2014033850e0f8c0b6402d802e00e412583d1005a0d5c01991a301ea08441e68e85017500ce0168c28802f00340198c2900420d5c4ff81e50072092c299853504222de42e485c10ae6)))) (q (q (ReplayFast.packedGroup 6 0xb40028877043610fc27e8123232e364c223886e806300b4002887705b221942d8821f043618ac21f84fd1ea621d4018844710de13644368577059e1414285886b078a030c43384d10a563644124874f034a3a6a018cf5310ea001443b85b10436177435887790a161cfc4358e29078a1344433402d887e21c401682df0cda21da016c02d1d0221da016c43f0cda21c2014c50b035214b2003c043000e00a41e580628053001c02183c50086001c0028029007627e2014c0430062001c1a5802903ca040c450805303361fd448187fb0d961cf401689e309f219c487a8d9113e217f42848507099a136483f813713de154c05988470955014e014805309f61a12029c043000e014c1e5806880a718bc76e8028807700ec1e589ec8077010c00280d51bba00a2016c0070796010a003c0531142010c7a98007005a18e4014803b00e6019c75e8e3b12cd01ce02180531142191423b803b000e00b40148ebd120500ee0a9803b00c7010c00282e902760b1c775403b80a6040c450400780a62284014802d008600144f0800713a63ac401d4007800e054c4ea4007808600144f0802d00521a5403189010fda1fc4021800513c2014c01680290f1a02dc285863903ca1b4436486cf0cde1c0439f8785075e3d1403084bb09ee13bc78684d50b561d040e180070af60cba031c04300a646dc4504053805200b40f2804300ee025406287ed13aa142c05b8063029600c44b190711d621b14342824d0da2024c047866f0d8e1c043c28e9d075e3e5432e86e300a6112c08c4063805201dc06289d5016e00b428587ed0fe2025431c81e5120216e43c38de9024244e403d86cd0da21b240318061099a132427787110e023a7403982c31ee637d45f7843b0d1d031601680950052134434a409580ee00a40168043000a005475e89f880ef010c0028077005a025400a4077805a01dc04ac4d1008600a401681e51b2200140a9813a80ef00b4014804300ee00c404a896280ef00a4016804300ee025675883c113a501de01686390052412c367873f00ee1dac4d4407780ee258c29189cf0b62010c0f689010fda1fc401686390052412c36486c1084a025203bc04312c607b448087ed0fe200b431c802920961b2c39e86a70da2079400282b501ea26a40618559018a04a434a809122721d9c26684c90a0e154c34582c51b3215f403b40f58c72412c367873f0d921aac7b58ebb045238da016c0290132041c450813302c6019c07a826902c600a40338043025e084c0f681850ff604a436686cb0cfa1bbc39e815501f600b42a88f5b08120c8c1858354805b010c00280d509b20f04016830f00d103d604c813302c600a403380f4825f058c021800501aa41c40c286d109b204bc363802d03b6188c1ee8cd68267041c04c82a70265054e1e080428267010c01882131142076c09980290086001406a862f1c7504ce01481e51f6a1b4434386cd0d761c44099823702a6058476082991d86469488f41538086001406a8031042607bc7ab84d901f643c40164133805207947da86d1036e3e7438080430062084c00280d500520d44763840f03360f040344107808646dc021800501aa18bc04c802902c6019c0818e3b0425040e7a9804281eb00a4021800501aa34dc0cd4029808603d40f0816d000a228c081889509f200a42b8887a8053010c7a980288207010c07a81e1000a05b4451862b05ee1b3c39f804302da001445183c1112e142c82b40f58052010c8db88628053010c00288a302da228408180f510c600c443d844b08a6226c44a84d90796226444980290aee134432840f5820622840b68043000a228c315810701ea21ec838844b0d9a1b2444d876909b222642bb915f1b420bac6c740f591421fec45080f502d9041e450816d0ff603d4450804302061fec3668711000a228c43d82e50896226c26c90f91131040e0b68043000a228c27d845703c200a207ac1cd1126010c018886303c20014451816d078a0f2c44b8325112903860958ee081a721543788366815f07d40fc823080ef1a9434c82151f1208c2021ce8502ba227403b821f03ca16e489c86cb0a161a9c4f98e83042208cc0ae889d03ca01dc89c850b13e6010c069407781a6057427e89e7062e034c03b815d09f6282c27e89e7011a02bc09583a280ef22740ae80e10a5213f44f380d31d6e02dc03b40e182ba13f44f380d302ba22741df900113e5034e07089db02ba227431c85b916f6034c36680af036219f409c8f21120903864ed815d113a019c48282a70562272c45081390af218c426881e50b7225ac6c88de90a961b3436886c90bfa141428684a90d761a1c36089ab10ba02bc34a81af036210940c3864b20d102b67a1865f1aae12f469a4077877e27ca021c3bf0136279a01dcf5312c500a61ff81e50062218a012cfe100a22c3a010c61b04864372002c021015a0f141e580290aca15448da8edb004a001421f803b14ee299c4618635031900ee0708077119646845364025804227440dc80290ada0f2c05683c5236a3b6c01d804307f600947d580f11e5100960148021015a3b6c8da856d0c820f2c1e289d10372010c1fd8565061206ec2b580f502060094821829106ea0994165410380420f1432083cb005215b407a864f1db615941848379220a2c9c14840ed8b020e5484e406d864e) (q (ReplayFast.packedGroup 6 0x1dc0168067011d00b6032802904a600b40f08e8511d2001403a8eb51b2101de03b802d11aa0784744850b0da244e4397807518ee0014474407780ce3af449e402980ee00a403e808104a60844032809500ce3af449e808f811e0f040184095805a078417886d10d961cbc3538c7711d2001403a88f1021a08cc285808d11aa0f04465813f109612bc471402981020194014808f00ce024e74288e8811f3a144aa402980ca0c8c0408253000a01d4049808f00ce0f04014408f811e00b2049c03100ce023e46e81e105e204c4366810d0e222832040cba500ee2b4c078838100ee2da40328af317ca2e9c219826d04d62f643e1840080fb0a1c130848e80ef087c0328e83017201dc03e848915e501f6032821f1d06087405c8077000a094c03a8b1c80ef0e84614407589f6076403388f080e7001410e402984ce07644a3803d005224f2035ccd9187208ac6bf406580ca22f40358005016a02640f282710d0a1b2c52486a7047e084411983c10201019603582ad000a087c11b80651ea60ba2035ced713fe02d46808ed713fe0ab410f823700ca0b8c00380b5040601ac03a8b6900ee1544137807317a23dbc395407380fa3dbc2f880731a2901de10f807700fa090c0a48dd900e634a203ec5d100e6072a03bcdd517a216942d1859e80d73b5c1568007040601ac4ff821f046e019415480b504da09cc03b808100e6375403e8bdc810334a468a807d8b4a168c2a6851d08cd01de171821f1ae237647b7854d1a56174457b8197048a05e203acbab195231ec039c21f046e12f4817406b9dae0ab410f823705a601967fe8d8d17c202d466f8d191f3201947f040699d060872031c0a30142344202fc21d06d201e2018c031087d014e1dd81248087148c06184be807b014c0168031087e010c1e08183016e13640a28005007a07943178e2f043e1b3438883cb10ba3adc04c8135011a07b47a9817703e605fc0e98129217d010e0168031087e032c021813503ca001401e8e2f0da219bc36687691ea605fc1e5809903da0f040c1878500be0c8c11083511eb617540a3813c80bf00c421f8005007a032c02181351ea605fc01681e50c520f040c180b71d6e017c10f808d03e638bc36486c10da21c040f683ab075e141421582af025215640e389df1d59017e0468e2f0d961cf436486c10b5e3fd47238229000e3ab41bf81c68087001401e802d012e112c0b283c116ca060a018c0310086014e742817a808700c4002803d0a0200b404d821f03ca38bc36886cb0cde1a9c508823303060844741403189fa0e0401880ab005a026c31c904b0d961a9c1948232806300b404d84fd008600c415a821f046e18c4016904b0d9e1cfc296852b0a0e13440f286d10d9619bc35380cf01a2000405880b300d619743518215046500c6021863109fa00b404d803100a600143e687cf0f7624540488b7b0b7244e46c88eb700021b2426884cd016601ac32686c10cba059c4d34053808600b404d803100a6018c48a805f0d2a13441e2891080c700c402180530c6213f4016809b0b62018c3e687cf0f760ea47798e2f0d2a08d42ec8f3d22721df405886d10992134426689f70a0e154c37e83970e6a1bd41b3406380c600c4021821f00a616c42ca84fd005a01cc29183c500d206ac1a08ef280e70e04016809b09fa07b4018804300a60a8c00382e30aaa310c6cb87df000602040b5882280c700c402180530b6213f403180690c6213f4016809b0f721ef40f2890b0d2a08d489c8b7b00fa13242668f890a0e154c7a44069805a13442fc4063869613f4021803100a601a41e2806280d31a1401640638b6218c4016809b0f8a1f2448681e51de638bc0488b7b0af206b412c807480a713f4016895703ca0b446c8893f09a20f1400a40438062010c01d805313fe255a029c03100863d4c01d4043805a00c427e809b0c56014c4aa81e51de638bc34a82351e7a44e40d886cd0da2129c4a786010e2219bc26c80cf128e000402140539ea618ac016803109fa026c3dd91391de638bc34a82351e7a18042fe81b10d9a1b44253894b0efa1c443378551019e081c000894300871dc4208403b92ba00144aa4031805a026c10f846f070201fc27e838100620b2419986e506b600b477c87290df60e5c1858358806300b40f3803b0cda252401889ff123634344a340318f9613f401689eb0062079c31b834b01c225042208eff08e637ac238881b0e4e1ca40d780b1016600042fe85090a0e1c5437d8431085e0e6c25280d2807700b41c082c900761c3c3938ef8807700b427e8031069600ec2268441008604b462e4043805a079c3728323066a060402181771dc23a8411d895d0ace35b2021c95113fe253a01dc4fd13d6079c31b8e7108e637ac238881b0e5206c405880b30002180428485070d4e1bec057839b07321294069835b022a104a018c4fd070200b4055809b18b900b610d803100760f04435850b005a00140728d7b227100ee018800501ca21dc0168861087e02ac04e85c6805b00c401d800510ee00b4003821b1ea621d42ec8ffb09f21b3c21f873f0796219c19f83c110d500ee0028877043600ec21f84f9206500ee00288770b5216bc4378e9910d6086c8338f53079621b443a875310cd00b601680319d0a21c2016c21b005a21ac28587af01ca0432016c3c10062) (ReplayFast.packedGroup 6 0x2e242c386911bda31042138fe11e3d002610f8237007601dc01680010696018c2a280091a5641e401982b30b4a168c0e08d308067052c6fb903900663102031c0070606064c41e402d851e01dc01d807d032600ec147821f00ee01f4000829b005a0f2c7d880ab22322b540ab402d843e0a6c03b82a7000200ec147807d005a100488d80f701023a442408d31017e0a4c120806300dd020673b8ea9073e31f203ec06b1882109c1938f1e805b001c0168c8317c232146c68c8906ba09cc68d407b9a3a35546d4407784fe09f42044075813e11a201dc03b050209845b48c2880771024132828300760044802403b88120a0c01d91330082005c1a580751eda17445e88027039501d6204803b184501ce1a5801680db2e4c1158bea80d30ecc05c4067874601fa02fc5e304ca17942b284b507ee017c8b5859f0432085c12082430a7e0a141f18c17063603e202fc8511c79008614482e1043e178c13285e50aca07c4159848f0ca600840da829f00be0d6425a83f707fa07f418d89a080bf087c177825d15e2074a02cd0170156087c14482b3091e0b8432981a718a5010e11c82bc806b10fc14e8e850c720a94539403199d601b4684402f83e6087a011c1110045005e000821e802b363c1158c3c80230a6c13d80f105c60ba410f825f0146027c665400d806a0092000c031000208dc00b800d175e1344614801500223dbc80880050272010a008cba5175e00441a9805d185200bc3cb839d023e2fda017c029000e00f41fe8faf1c2209b406e8cb5181e33cc01783f71c1100f61b28dd4802300a40038baf174a0d4c02e800d09961544403867907f21e5c0088f0480530164667401183f609bc6808cf9002233ca00acba50996134426782a304f60aac144803d0052019c2cb80bb021e02f400a82f3211a37b437c86cd02ea1a4435d800508f2197c082853909ea1a3a01dc26508c9005e02f800116422bcc1138aed0062017c5b480170512102200bc0010062017c01d80f116d20eb40068595000e0acc00d8ca1002e13441e0804280772da4579814b055603fc0038ca100762e9c0848bd880bf00c402dc3a101e100c6181800100b600c2027cad31a61010e01e8dfd1d0a05d2014c17d00ce15fc08740159fc21db2000c099001a010c2dc86cf0e7e000429586310a5a141c0148015000a1b2c3538685046e3a146928a4500f2073c5fa8e83070236ec7f0821107661a7c1198dc90cae3e92014c0010132003402185b90d961a9c0fb802905f60bf417f8dab1b761e5c6e440438002003404c87990f2a3a1445c8005002a00a662a86cf0e7e1b2c39e86310a5a14ac2ce8767099a001c2a98d8f134e09ec34884788003026405a8005043a01e4741821100023b540a18029117222dc45581e9008500a605a8143000a02640f2802914aa28a4021ce051d1100a605a814303ca0264744908d0d921b040f5891d1d5a2442000c0b5000a0004742897e800300342ca80b500d200140b78029043a0e9403c80990c6208dc0278e851042207413b8a4f16f601ec04886cd0da206bc0d880b300021c44343818700be0c8c42180431839017e2bb84ab0826037c326404f816a001403c816f00520874027839d073e017c1d9836b02823a14006859514aa09dc0b286d10d0e03040c38d1101f60132027c0b5000a00342ca806902de00a410e80990c6208dc3728191067a3a7c0278821103a295413b8b7b00f6024403981650d9a1b44059800101ae46c435d86870c9a28540568186809f02d40068069005202643188683088a205c40c8b7b00f60244039908d016600040274073816a001403c800d00d205bc014821d1d06084404c8e8900f61b4436481af0d0e1b040c380fb1d0a29547568a29042e08646888257059901a6002814e805302d4002821d00523a140c540298456023474183a5046e042c65a8ba519e600a467f4033884e2e240128f1f1965007e1888fe0801b003400f8033000a01a415682e880d300cc7a9800c80cb167c10c820e806700cc158800c80bb36ac6238ce480b335ac1158c32806700341568033043e016403440338066007c0748ba48067087c00f800d00ca00cc034805913fe09845b4821f04860524120800705d20b8c2ad8189042e19e45d7805d06a634440258dac80b3003400f821f0486052400380591ede201a02cc9ff001900ce156800c80533f846ff8fd4803f007c6988ad30605007e8898064801b087c0328033000a01a412180290556001c09c82a7003e0b8415f824115e20f8c40385e50c2e08642e0800d075a130c0798c1680770d4c647400d8bca185c002800d182e179425a8246806700a4032813905560ba400fd113003e0c0a016c193060500a60148065005a094c01980751b1d00ce032802d000a173c04980671d0a00ea018d11301de0c0a016cbe1005300a40398029005a01945fa803100b2045c69b803280b313ec75e88f08063066427d8aa6805300b4014821f046e01941d2852301863a0c76583bd057e00c4205805900ee0f041ce8369091e0b6416d899f0b8501de03c800504c501665f88bc500b213041984031843e00a429180c3077a00b403e836900ee00c42fb88dc80fb3a0c76582190a46030c1de808306fa12fc5d24077805a01dc01e85f7019901de0f2802d1d121b4433780cf011a2e92016c06504a6))) (q (q (ReplayFast.packedGroup 6 0x5401085650abe169417180650419008618b8f3920c20c6414a812b037e08f200cc01106360c6418b8007000209ac10f8015007a09041218019055200cc4034019856601fc1ab823d010613ac7f48042802b0c6c7a981ed1ff239bc15983571e7205cc30582b8802307ac003c007000209ac0c9800b000e00447678c288023006400880150696000413589ff05660a3c004803f2266008418986d71bda087c11b80250416082425e8051177900960048cb4804700240188bbe802b00440038019000a00041358015038a2bc401185610ad60832011c00104d6001c00c80050022005457881c5209e092a00ac111023a0f8c03a80148023001c000826b009600441fe80228023001c1fe8019000e001482783570096044418b8251044a088c00883e280430024672401b8012341467381d1196d001e005800706b20004135801b05d203c41df89ff05c2405c2e090df0bca099418a8059069238f407987aa8037001c1ac800100360064002802104d6178c2f28315054e17942b28005080215ac12b8547014e138c28d80668037001c0268359000209ac00c801b05c2087c00281f113fe413c72e83a70566372c160802b04be056a00dc019000e00041358ea71c7a0b8400d9011100d006e25b916b0a9e083200cceef000100561ac830500a6019a003c00919b20054003800104d60ba40028020802b002466c8357000e000413582e9000a07c4170821f13fe413c72e82b31b960054120831b057100567418250801b002467f40078012000413582a7000e017c66c4007843e0d2c00488450002336400482371d4e052c13583a705d20b8430685cf056a092c6e59011014a2fb45d0802518da32c43258cba800300240038001050e3362000c21f001a0004007c009046e2ee467f8cb51fc21a7c36f8d01225a31cc1a5800f002a0e041d091a919c90056004834b046e33fc65a8fe10d3e1b7c28c807f003204b40548cf30eaa3392007c00906962ee468083cb015603c407e8cf30eaa013c672400d8012001c00682ab043e2e2400787bb196a34045dc8c73181e05340008009043e08dc5dc8cff1fc208a46638ded0e821a7c32b86df097a44b41a590771ece198c26a80c70a52149c672835719da1bac4218577074a103467e8cf308520462007c21f000200240028b89001a087c11b82ad069632d467f8d01177231cc60784bd20ee032406380611fc205341e2869f0dbe198c1148ce5198e1034679856904e2036c1b7400d8012087c11b8001069632d467f8bb9001a31ca005ccd900130024005826b002a3f2434b86df008a12cc0078b2106250056007800917d600dc005826b226636cc68f801b040900260058015050e2f84005801504d6009c0048029070217fc06c83848013009c005826b006e39ec34880150516003c014838f07260bec01b84ad001207d47e38c35183e31941a984bd0a7213c45014029808e009e013801500160a1c00784b10ea1009e0058015050e009a00ac00b002a01040148049001609ac004803b051901261448be08083002c135800f005235bc0208049008e0e144fb834b00d216ca024c00b04d60fa2023cd2d00150106005826b01b200a201dc3e901e100a6005826b001e010473d86911bda087c11b807a804f003c0354015975e00540078047001600547d7826b001e010473d86970dbe122c0364015801e002c13580d900b9003e0138be1004e363400a80290006003a014c015004e002c004828d04d63e2434987430d2e19843488ded094e00dc25a808d1a2e425c0a884bd1fc20d2c69085b509a5005600a802780b6009c5fa80271719006e3488ded0035009e0138dd1004e002c144826b050e2e242c386911bda006c692402780160a2413582871712161c3488ded043e08ac11b8fc3175d006e0388fe0801701e4005819300ed002e03c801b2266001c00481f516d203c4020821f070208dc013804900c601bc01484bd033e0bec1cf807320de078c60386d70dbe13cc2938ded0dc61a04655820b04aa15d4005805700aa2f5c14b8363215a1afa013c079004e001c0048b691941009e03c821f046e03c41c0801b16d20104899800700e601f480e86d7004e37b40048d13007501f6003801b00f22da40048c8e80f32e9400d8079226635d45d78fcd00ba40740138d250456307203ccb2104562b8a014c0090a91006e00d802907fa01da014c05b005101de0038009199100a600d83fd005101be0048bde80c700245d68b9e8053001c0048faf04da00a202fc2e9043e017c17040498012056201ec23f04a1006e003801b007a064c037403d80122da4403402d843e01e403f8357047e0cdc372401b800e00f4137801a8057182c3068dcb0579008e09382e901ce27fc72e82a080370024548822b1ad50046044802280130024008804f00c50046004801b096a1514031802d04ca068c00885a50b46087c2a6802b08cd006e00d800900c600b403783a10339006e031821f001200b400d8049032601dc008904f0e8e03dc201407780c600b40c9903480c70c0c01680630012068c154854d15ee147410f406380c60c0a037c83d000d018e0168009043e018c02580eb04c2027c3a3860d21d2413c1d382e30236065470182b280c730a41b0840280772e9c7f08c7880670afc6cf402d84f60024027827b043e08dc13f826b04fa) (ReplayFast.packedGroup 3 0x540088007000209ac00c81a121be0e8c79c8551043e04ac26382e30372006c121814905660a3c0068cb517720c9c672401b8012087c12586150a3a0b5c133824f04ea1adc36682f2803300540028359002201fc18283b7001a00243dd82f10d961a9c10f824b046e08441178cb5174a007c02e40058012005400880070696000413580051ea60f2c159828f004603b4071803903c238bc36686b7003203ec13c85550bae006a00cc17103da1024257801d208500560048cd900220c6c18b8007000209ac00a819507f2087c017802d000a3d4c73782e305661834043802a802b004418c8007000209ac00c8f39043e)) (q (ReplayFast.packedGroup 1 0x541ac8005001a0004135818f032a004c0898009077e0e8c042808b0312087c124851d199a334a004c00906b203ec03f8e770666303401a400d8012) (ReplayFast.packedGroup 0 0x17000e0004001800f043d000600580070022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23902 : (runProg 6 (evenMask 217) (s23902,get4 s23902 0) p23902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h32 h44 h72 h82 h84 h86 h88 h92 h96 h104 h106 h108 h110 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s23902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4466,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z881 22),Z5578,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z6884 u82 82),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z227 65),(R Z4760 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1320,Z5810,Z1320,Z1320⟩,⟨(R u49 Z2524 49),(R Z7105 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3445⟩,⟨⟨Z471,Z4969,Z471,Z471⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6176 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u22 Z2773 22),(R (R (R (R Z7285 u44 44) u82 82) u108 108) u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3686⟩,⟨⟨Z669,Z5154,Z669,Z669⟩,⟨Z1924,(R (R Z6687 u44 44) u108 108),Z1924,Z1924⟩,⟨(R u127 Z3045 127),(R Z7696 u30 30),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u86 86),Z5639,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2238 u108 108),(R (R Z6930 u83 83) u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3260 127)⟩,⟨⟨Z282,(R Z4824 u72 72),Z282,Z282⟩,⟨(R Z1393 u83 83),Z5833,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u49 Z2542 49),(R (R (R Z7164 u44 44) u108 108) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3506⟩,⟨⟨(R u106 Z503 106),Z5018,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1761,(R (R (R Z6276 u44 44) u83 83) u108 108),Z1761,Z1761⟩,⟨(R u127 Z2850 127),(R (R (R Z7365 u44 44) u83 83) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3747⟩,⟨⟨(R Z722 u110 110),Z5186,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u104 Z1963 104),(R Z6735 u68 68),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7744 u110 110),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4610,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1158 88),Z5762,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2350,(R (R Z6989 u30 30) u116 116),Z2350,Z2350⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z344 79),(R Z4868 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1479,(R Z5991 u68 68),Z1479,Z1479⟩,⟨(R u49 Z2610 49),(R Z7192 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨(R u79 Z551 79),Z5042,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1812,(R Z6504 u30 30),Z1812,Z1812⟩,⟨(R u113 Z2943 113),(R Z7451 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3793⟩,⟨⟨(R u79 Z746 79),Z5477,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2058 104),(R (R Z6763 u68 68) u82 82),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z3154 127),(R (R Z7792 u110 110) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4086⟩⟩,⟨⟨⟨Z146,(R Z4733 u72 72),Z146,Z146⟩,⟨Z1282,Z5786,Z1282,Z1282⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7031 u110 110) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3357⟩,⟨⟨(R u1 Z424 1),(R Z4895 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z6083 u44 44) u108 108),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2719 49),(R Z7248 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3641⟩,⟨⟨Z618,Z5098,Z618,Z618⟩,⟨Z1893,(R Z6587 u110 110),Z1893,Z1893⟩,⟨(R u106 Z2997 106),(R (R Z7600 u44 44) u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3848⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5550,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2102,(R (R (R (R Z6834 u30 30) u44 44) u68 68) u108 108),Z2102,Z2102⟩,(R Z3203 u30 30),Z4178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4498,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),Z5582,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z6907 u82 82),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z238 65),(R Z4803 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u92 Z1327 92),Z5814,(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨(R u113 Z2528 113),(R (R Z7126 u30 30) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3458⟩,⟨⟨(R Z483 u42 42),Z4977,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6196 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2811 63),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3701⟩,⟨⟨(R Z694 u30 30),Z5159,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1932,(R Z6713 u68 68),Z1932,Z1932⟩,⟨(R u127 Z3056 127),(R (R Z7720 u30 30) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3959⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4579,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1086 22),Z5668,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2303,(R (R Z6941 u44 44) u108 108),Z2303,Z2303⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4837 u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5853,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u49 Z2546 49),(R (R Z7170 u116 116) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3531⟩,⟨⟨Z512,Z5023,Z512,Z512⟩,⟨Z1786,(R (R Z6330 u44 44) u108 108),Z1786,Z1786⟩,⟨Z2870,(R (R Z7397 u83 83) u118 118),Z2870,Z2870⟩,Z3759⟩,⟨⟨(R u15 Z728 15),Z5421,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1990,(R (R Z6745 u68 68) u116 116),Z1990,Z1990⟩,⟨Z3124,(R (R (R Z7760 u44 44) u108 108) u116 116),Z3124,Z3124⟩,(R Z4037 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4634,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1181 u83 83),Z5766,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2357,(R Z6997 u110 110),Z2357,Z2357⟩,Z3317⟩,⟨⟨Z364,(R Z4873 u72 72),Z364,Z364⟩,⟨Z1490,(R (R (R Z6012 u44 44) u68 68) u108 108),Z1490,Z1490⟩,⟨Z2652,(R (R Z7198 u82 82) u110 110),Z2652,Z2652⟩,Z3614⟩,⟨⟨Z562,Z5046,Z562,Z562⟩,⟨Z1817,(R (R Z6519 u30 30) u110 110),Z1817,Z1817⟩,⟨(R u113 Z2953 113),(R (R (R Z7480 u44 44) u108 108) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3800⟩,⟨⟨(R u79 Z750 79),Z5505,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2064 104),(R Z6783 u68 68),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3165 127),(R (R (R Z7810 u44 44) u108 108) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4091⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4742 u72 72),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1287,Z5791,Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7035 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3392⟩,⟨⟨(R u65 Z437 65),(R Z4899 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z6103 u82 82),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2744 113),(R (R Z7254 u82 82) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3647⟩,⟨⟨(R u15 Z631 15),Z5110,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1899,(R Z6624 u118 118),Z1899,Z1899⟩,⟨(R u106 Z3007 106),(R (R (R Z7624 u44 44) u108 108) u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3860⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5556,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z2108 u42 42),(R (R Z6845 u68 68) u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R Z3225 u118 118),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4558,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,Z5586,Z1023,Z1023⟩,⟨(R Z2214 u44 44),(R (R Z6913 u82 82) u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u22 Z250 22),(R Z4812 u72 72),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1355,Z5824,Z1355,Z1355⟩,⟨(R u113 Z2533 113),(R Z7133 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3488⟩,⟨⟨(R u106 Z489 106),Z4992,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1735,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1735,Z1735⟩,⟨(R u63 Z2826 63),(R (R Z7305 u83 83) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩,⟨⟨Z705,Z5163,Z705,Z705⟩,⟨Z1942,(R (R Z6720 u30 30) u68 68),Z1942,Z1942⟩,⟨(R u127 Z3063 127),(R (R (R Z7726 u30 30) u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨Z35,Z4586,Z35,Z35⟩,⟨(R (R u22 Z1099 22) u24 24),Z5703,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2319,(R Z6960 u30 30),Z2319,Z2319⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z302 15),(R Z4848 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5865,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u49 Z2550 49),(R (R Z7175 u82 82) u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3542⟩,⟨⟨(R u15 Z519 15),Z5027,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1791,Z6412,Z1791,Z1791⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z7439 u30 30) u44 44) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3763⟩,⟨⟨(R u15 Z735 15),Z5464,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2003,(R (R Z6751 u68 68) u82 82),Z2003,Z2003⟩,⟨(R u63 Z3128 63),(R (R Z7764 u110 110) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4045 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4694,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1236,Z5776,Z1236,Z1236⟩,⟨Z2364,(R (R Z7011 u44 44) u108 108),Z2364,Z2364⟩,Z3321⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4878 u72 72),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1495,(R Z6036 u82 82),Z1495,Z1495⟩,⟨Z2664,(R (R Z7224 u82 82) u116 116),Z2664,Z2664⟩,Z3618⟩,⟨⟨(R Z587 u44 44),Z5050,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1828,Z6548,Z1828,Z1828⟩,⟨Z2965,(R (R Z7486 u116 116) u118 118),Z2965,Z2965⟩,Z3827⟩,⟨⟨(R u79 Z755 79),Z5530,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2073 104),(R (R Z6791 u68 68) u118 118),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3182,(R (R (R (R Z7846 u44 44) u108 108) u116 116) u118 118),Z3182,Z3182⟩,Z4110⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4747 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1298,Z5802,Z1298,Z1298⟩,⟨(R Z2477 u44 44),(R Z7045 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3399⟩,⟨⟨(R u65 Z447 65),(R Z4903 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R (R (R (R Z1627 u24 24) u28 28) u30 30) u31 31) 32),Z6140,(R u32 (R (R (R (R Z1627 u24 24) u28 28) u30 30) u31 31) 32),(R u32 (R (R (R (R Z1627 u24 24) u28 28) u30 30) u31 31) 32)⟩,⟨Z2756,(R (R Z7263 u82 82) u118 118),Z2756,Z2756⟩,Z3661⟩,⟨⟨(R u79 Z645 79),Z5117,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1911,(R Z6668 u118 118),Z1911,Z1911⟩,⟨Z3013,(R (R Z7630 u116 116) u118 118),Z3013,Z3013⟩,Z3866⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5561,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u106 Z2115 106),(R (R Z6854 u68 68) u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R (R Z3229 u110 110) u118 118),Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4571,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1064,Z5616,Z1064,Z1064⟩,⟨Z2231,(R Z6917 u83 83),Z2231,Z2231⟩,(R u127 Z3256 127)⟩,⟨⟨Z262,(R Z4820 u72 72),Z262,Z262⟩,⟨(R (R Z1366 u28 28) u31 31),Z5829,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u113 Z2537 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3496⟩,⟨⟨Z497,Z5012,Z497,Z497⟩,⟨(R u106 Z1752 106),(R (R Z6220 u82 82) u110 110),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u127 Z2841 127),(R (R (R Z7351 u30 30) u83 83) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩,⟨⟨Z714,Z5178,Z714,Z714⟩,⟨(R Z1948 u40 40),(R (R Z6729 u68 68) u118 118),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z3093 u28 28),(R (R Z7736 u44 44) u108 108),(R Z3093 u28 28),(R Z3093 u28 28)⟩,(R Z4011 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,Z5757,Z1142,Z1142⟩,⟨(R Z2343 u110 110),(R Z6982 u30 30),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u15 Z320 15),(R Z4864 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5871,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2594,(R (R (R Z7186 u82 82) u83 83) u118 118),Z2594,Z2594⟩,Z3572⟩,⟨⟨(R u79 Z543 79),Z5032,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1800,(R (R Z6432 u44 44) u108 108),Z1800,Z1800⟩,⟨(R u49 Z2921 49),(R Z7443 u30 30),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3769⟩,⟨⟨(R u79 Z742 79),Z5470,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2010 104),(R (R (R (R Z6759 u44 44) u68 68) u82 82) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3140 63),(R (R (R Z7788 u44 44) u108 108) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4081⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4714,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1247,Z5782,Z1247,Z1247⟩,⟨(R Z2373 u42 42),(R (R (R Z7027 u44 44) u108 108) u110 110),(R Z2373 u42 42),(R Z2373 u42 42)⟩,Z3327⟩,⟨⟨(R u1 Z408 1),(R Z4889 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1532,Z6064,Z1532,Z1532⟩,⟨(R Z2673 u20 20),(R (R (R (R Z7243 u30 30) u44 44) u82 82) u108 108),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3633⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z5054,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z6563 u118 118),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R Z2990 u42 42),Z7588,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3831⟩,⟨⟨(R u15 Z760 15),Z5546,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R Z2081 u72 72) 104),(R (R (R Z6813 u44 44) u68 68) u108 108),(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,⟨(R Z3199 u30 30),(R (R Z7852 u116 116) u118 118),(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4753 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5806,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u49 Z2509 49),(R (R (R Z7063 u44 44) u83 83) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3418⟩,⟨⟨Z455,Z4956,Z455,Z455⟩,⟨(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R Z6163 u118 118),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32)⟩,⟨Z2767,(R (R (R Z7278 u44 44) u82 82) u108 108),Z2767,Z2767⟩,Z3668⟩,⟨⟨(R u79 Z656 79),Z5149,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1919,(R (R (R Z6680 u44 44) u108 108) u116 116),Z1919,Z1919⟩,⟨(R u63 Z3025 63),(R (R (R Z7692 u30 30) u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3877⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5565,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2171 106),(R (R (R Z6878 u68 68) u110 110) u116 116),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u63 Z3235 63),Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4474,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z882 22),Z5579,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R Z6896 u44 44) u108 108),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u65 Z232 65),(R Z4764 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,Z5811,Z1321,Z1321⟩,⟨(R u113 Z2525 113),(R Z7118 u30 30),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩,⟨⟨Z473,Z4971,Z473,Z473⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6184 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2774,(R (R (R Z7286 u44 44) u82 82) u108 108),Z2774,Z2774⟩,Z3688⟩,⟨⟨Z671,Z5155,Z671,Z671⟩,⟨Z1929,(R (R Z6688 u44 44) u108 108),Z1929,Z1929⟩,⟨(R u127 Z3049 127),(R (R Z7708 u30 30) u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4576,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,Z5643,Z1075,Z1075⟩,⟨(R Z2240 u108 108),Z6936,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3261 127)⟩,⟨⟨Z291,(R Z4825 u72 72),Z291,Z291⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5834,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u49 Z2543 49),(R (R (R Z7165 u44 44) u108 108) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3517⟩,⟨⟨(R u106 Z504 106),Z5019,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1765,(R Z6307 u30 30),Z1765,Z1765⟩,⟨(R u127 Z2852 127),(R (R Z7368 u83 83) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3749⟩,⟨⟨(R Z723 u110 110),Z5188,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6738 u68 68),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u92 Z3101 92),(R Z7746 u118 118),(R u92 Z3101 92),(R u92 Z3101 92)⟩,(R Z4033 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4614,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1159 88),Z5763,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2351,(R (R Z6990 u30 30) u118 118),Z2351,Z2351⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z346 79),(R Z4870 u72 72),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1480,(R Z5995 u68 68),Z1480,Z1480⟩,⟨(R u113 Z2632 113),(R Z7193 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3591⟩,⟨⟨(R u79 Z555 79),Z5043,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1813,(R Z6511 u30 30),Z1813,Z1813⟩,⟨(R u113 Z2946 113),(R Z7458 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3794⟩,⟨⟨(R u79 Z747 79),Z5484,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2059 104),(R (R Z6766 u68 68) u83 83),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3162 127),(R (R Z7794 u116 116) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4088⟩⟩,⟨⟨⟨Z152,(R Z4737 u72 72),Z152,Z152⟩,⟨Z1283,Z5787,Z1283,Z1283⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7032 u110 110) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3359⟩,⟨⟨(R u1 Z426 1),(R Z4896 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z6084 u44 44) u108 108),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2738 113),(R Z7249 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3642⟩,⟨⟨(R u15 Z621 15),Z5105,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1894,(R (R Z6611 u44 44) u108 108),Z1894,Z1894⟩,⟨Z3002,(R Z7602 u116 116),Z3002,Z3002⟩,Z3849⟩,⟨⟨(R u15 Z765 15),Z5551,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2104 u42 42),(R (R (R Z6837 u30 30) u68 68) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3210,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4502,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z939 u20 20),Z5583,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2189,(R Z6908 u82 82),Z2189,Z2189⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z239 65),(R Z4804 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1330 92),Z5815,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨(R u113 Z2529 113),Z7128,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3460⟩,⟨⟨(R Z484 u42 42),Z4981,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1712,(R Z6203 u82 82),Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R (R Z7291 u82 82) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3703⟩,⟨⟨(R Z695 u30 30),Z5160,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1933,(R (R Z6714 u68 68) u82 82),Z1933,Z1933⟩,⟨(R u127 Z3057 127),(R (R (R (R Z7723 u30 30) u44 44) u108 108) u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3971⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4580,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1095 22),Z5669,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2304,(R Z6942 u110 110),Z2304,Z2304⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z4839 u72 72),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5857,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u49 Z2547 49),(R Z7171 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3536⟩,⟨⟨(R u15 Z513 15),Z5024,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1787,(R (R Z6332 u44 44) u108 108),Z1787,Z1787⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7412 u30 30),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3760⟩,⟨⟨(R u15 Z730 15),Z5427,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1999 u40 40),(R (R Z6746 u68 68) u118 118),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3125 63),(R (R (R Z7761 u44 44) u108 108) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4038 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4638,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5767,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2358,(R Z6999 u118 118),Z2358,Z2358⟩,Z3318⟩,⟨⟨(R Z374 u24 24),(R Z4874 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1491,(R (R Z6015 u68 68) u110 110),Z1491,Z1491⟩,⟨Z2655,(R (R Z7199 u82 82) u116 116),Z2655,Z2655⟩,Z3615⟩,⟨⟨Z565,Z5047,Z565,Z565⟩,⟨Z1818,(R (R Z6523 u30 30) u116 116),Z1818,Z1818⟩,⟨(R u113 Z2955 113),(R (R (R Z7481 u44 44) u108 108) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3813⟩,⟨⟨(R u79 Z751 79),Z5517,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z2067 104),(R Z6784 u68 68),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u127 Z3166 127),(R (R Z7813 u110 110) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4097⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4743 u72 72),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1288,Z5792,Z1288,Z1288⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7036 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3394⟩,⟨⟨(R u65 Z440 65),(R Z4900 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),(R (R Z7255 u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3649⟩,⟨⟨(R u15 Z632 15),Z5111,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1901,(R (R Z6655 u44 44) u108 108),Z1901,Z1901⟩,⟨(R u106 Z3008 106),(R (R (R Z7625 u44 44) u108 108) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3861⟩,⟨⟨(R u79 Z785 79),Z5557,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2110 106),(R (R Z6846 u68 68) u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R Z3226 u110 110),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4560,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u22 Z1025 22),Z5608,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2215,(R (R Z6914 u82 82) u116 116),Z2215,Z2215⟩,(R u127 Z3253 127)⟩,⟨⟨Z258,(R Z4816 u72 72),Z258,Z258⟩,⟨Z1361,Z5825,Z1361,Z1361⟩,⟨(R u113 Z2534 113),(R Z7134 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3489⟩,⟨⟨(R u106 Z492 106),Z4994,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1736 u42 42),(R (R (R Z6215 u44 44) u82 82) u108 108),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u127 Z2834 127),(R (R (R Z7327 u44 44) u83 83) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3722⟩,⟨⟨Z708,Z5164,Z708,Z708⟩,⟨Z1943,(R Z6721 u68 68),Z1943,Z1943⟩,⟨Z3068,(R (R (R Z7728 u30 30) u110 110) u118 118),Z3068,Z3068⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4587,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z5753,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2321,(R (R Z6966 u44 44) u108 108),Z2321,Z2321⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z305 15),(R Z4859 u72 72),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u92 Z1443 92) u96 96),Z5868,(R (R u92 Z1443 92) u96 96),(R (R u92 Z1443 92) u96 96)⟩,⟨(R u49 Z2551 49),(R (R (R Z7177 u30 30) u82 82) u83 83),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3553⟩,⟨⟨(R u15 Z524 15),Z5028,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1796,Z6420,Z1796,Z1796⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7440 u30 30) u110 110),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3764⟩,⟨⟨(R u15 Z737 15),Z5465,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 Z2004 104),(R (R (R Z6753 u30 30) u68 68) u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3136 63),(R (R Z7766 u116 116) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4698,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1238,Z5778,Z1238,Z1238⟩,⟨Z2368,(R Z7012 u110 110),Z2368,Z2368⟩,Z3324⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4879 u72 72),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1496,Z6044,Z1496,Z1496⟩,⟨(R Z2670 u20 20),(R (R Z7225 u82 82) u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3619⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z5051,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1834,(R (R Z6551 u44 44) u108 108),Z1834,Z1834⟩,⟨Z2966,(R Z7488 u118 118),Z2966,Z2966⟩,Z3828⟩,⟨⟨(R u79 Z757 79),Z5542,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R Z2078 u72 72) 104),(R Z6808 u68 68),(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,⟨Z3183,(R (R (R Z7847 u44 44) u108 108) u116 116),Z3183,Z3183⟩,Z4118⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4748 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1308,Z5803,Z1308,Z1308⟩,⟨(R Z2478 u40 40),(R (R (R Z7048 u44 44) u82 82) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3403⟩,⟨⟨(R u65 Z449 65),Z4912,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) 32),Z6148,(R u32 (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) 32),(R u32 (R (R (R (R Z1628 u24 24) u28 28) u30 30) u31 31) 32)⟩,⟨(R u22 Z2757 22),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3663⟩,⟨⟨(R u79 Z646 79),Z5118,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1912,(R (R (R Z6675 u44 44) u108 108) u110 110),Z1912,Z1912⟩,⟨Z3018,(R Z7631 u116 116),Z3018,Z3018⟩,Z3868⟩,⟨⟨Z811,Z5562,Z811,Z811⟩,⟨Z2125,(R (R (R (R Z6875 u44 44) u68 68) u108 108) u116 116),Z2125,Z2125⟩,(R u63 Z3232 63),Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u86 86),Z5621,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2235,(R (R Z6921 u30 30) u83 83),Z2235,Z2235⟩,(R u127 Z3257 127)⟩,⟨⟨(R u22 Z263 22),(R Z4821 u72 72),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u92 Z1370 92),Z5830,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u113 Z2538 113),(R Z7148 u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3498⟩,⟨⟨(R u106 Z498 106),Z5015,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u106 Z1753 106),(R (R Z6228 u82 82) u118 118),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u127 Z2846 127),(R (R Z7352 u30 30) u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3742⟩,⟨⟨Z718,Z5179,Z718,Z718⟩,⟨(R Z1950 u40 40),(R Z6730 u68 68),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7737 u110 110),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4598,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5758,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R Z2344 u110 110),(R Z6984 u30 30),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u79 Z340 79),(R Z4865 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5872,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2597 49),(R (R Z7187 u82 82) u83 83),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩,⟨⟨(R u79 Z544 79),Z5033,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1808,Z6448,Z1808,Z1808⟩,⟨(R u49 Z2930 49),Z7444,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3771⟩,⟨⟨(R u79 Z743 79),Z5471,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,(R (R (R Z6760 u68 68) u82 82) u110 110),Z2016,Z2016⟩,⟨(R u127 Z3151 127),(R (R (R Z7789 u44 44) u108 108) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4718,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z5783,Z1254,Z1254⟩,⟨(R Z2374 u42 42),(R (R (R Z7028 u44 44) u108 108) u116 116),(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3328⟩,⟨⟨(R u1 Z411 1),(R Z4890 u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1533,Z6072,Z1533,Z1533⟩,⟨Z2700,(R (R (R Z7244 u30 30) u82 82) u110 110),Z2700,Z2700⟩,Z3635⟩,⟨⟨(R u92 Z594 92),Z5055,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1871,(R Z6564 u118 118),Z1871,Z1871⟩,⟨(R Z2991 u42 42),(R (R Z7592 u44 44) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3832⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5547,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u104 (R Z2082 u72 72) 104),(R (R Z6815 u68 68) u116 116),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,(R Z3200 u30 30),Z4155⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4754 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1315 92),Z5807,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u49 Z2511 49),(R (R Z7066 u83 83) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3420⟩,⟨⟨Z459,Z4957,Z459,Z459⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6164 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u22 Z2768 22),(R (R Z7281 u82 82) u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3672⟩,⟨⟨(R u79 Z657 79),Z5151,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1920,(R (R (R Z6682 u44 44) u108 108) u118 118),Z1920,Z1920⟩,⟨(R u63 Z3030 63),(R (R Z7693 u30 30) u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5574,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2172 106),(R (R (R Z6879 u68 68) u110 110) u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u63 Z3237 63),Z4432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4476,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u20 20),Z5580,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z6897 u110 110),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z233 65),(R Z4766 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1324,Z5812,Z1324,Z1324⟩,⟨(R u113 Z2526 113),(R (R (R Z7123 u30 30) u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3455⟩,⟨⟨Z480,Z4975,Z480,Z480⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6192 u30 30) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2806,(R (R (R Z7287 u82 82) u110 110) u116 116),Z2806,Z2806⟩,Z3697⟩,⟨⟨Z689,Z5156,Z689,Z689⟩,⟨Z1930,(R (R Z6695 u110 110) u118 118),Z1930,Z1930⟩,⟨(R u127 Z3050 127),(R (R Z7709 u30 30) u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4577,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1082 22),Z5649,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2241,Z6937,Z2241,Z2241⟩,(R u127 Z3263 127)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4834 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u92 Z1423 92),Z5835,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u49 Z2544 49),(R (R Z7166 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3525⟩,⟨⟨(R u106 Z505 106),Z5020,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1770,Z6320,Z1770,Z1770⟩,⟨Z2859,(R (R (R (R Z7390 u44 44) u83 83) u108 108) u118 118),Z2859,Z2859⟩,Z3756⟩,⟨⟨(R u15 Z726 15),Z5189,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1977,(R Z6739 u68 68),Z1977,Z1977⟩,⟨(R u92 Z3110 92),(R (R Z7754 u44 44) u108 108),(R u92 Z3110 92),(R u92 Z3110 92)⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1165 88),Z5764,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2352,Z6993,Z2352,Z2352⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z349 u72 72),(R Z4871 u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1481,(R Z6007 u68 68),Z1481,Z1481⟩,⟨(R u113 Z2634 113),(R Z7194 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3594⟩,⟨⟨(R u79 Z556 79),Z5044,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1814,(R Z6512 u30 30),Z1814,Z1814⟩,⟨(R u113 Z2947 113),(R Z7459 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3795⟩,⟨⟨(R u79 Z748 79),Z5499,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2061 104),(R (R (R Z6777 u68 68) u83 83) u118 118),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z3163 127),(R (R (R Z7808 u44 44) u108 108) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4089⟩⟩,⟨⟨⟨Z154,(R Z4739 u72 72),Z154,Z154⟩,⟨Z1285,Z5788,Z1285,Z1285⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7033 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3378⟩,⟨⟨Z429,(R Z4897 u72 72),Z429,Z429⟩,⟨(R Z1549 u96 96),(R Z6096 u118 118),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2739 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3644⟩,⟨⟨(R u15 Z622 15),Z5106,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1896,(R (R Z6612 u44 44) u108 108),Z1896,Z1896⟩,⟨(R u106 Z3003 106),(R (R Z7607 u44 44) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3854⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5554,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z2105 u42 42),(R (R (R Z6843 u44 44) u68 68) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3216,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z940 u20 20),Z5584,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2211 u44 44),(R Z6909 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u127 Z3250 127)⟩,⟨⟨Z247,(R Z4808 u72 72),Z247,Z247⟩,⟨(R Z1339 u82 82),Z5816,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u113 Z2530 113),Z7129,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3463⟩,⟨⟨(R Z485 u42 42),Z4983,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R Z1733 u42 42),(R Z6204 u82 82),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u63 Z2815 63),(R (R Z7292 u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3706⟩,⟨⟨Z702,Z5161,Z702,Z702⟩,⟨Z1934,(R Z6716 u68 68),Z1934,Z1934⟩,⟨(R u127 Z3061 127),(R (R (R (R Z7724 u30 30) u44 44) u108 108) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4584,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z5676,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨Z2314,(R Z6943 u116 116),Z2314,Z2314⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z4844 u72 72),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5860,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u49 Z2548 49),(R Z7172 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3538⟩,⟨⟨(R u15 Z517 15),Z5025,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1788,(R Z6335 u110 110),Z1788,Z1788⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7434 u30 30),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3761⟩,⟨⟨(R u15 Z731 15),Z5428,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2001 u40 40),(R Z6747 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3126 63),(R (R Z7762 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4039 u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4646,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96),Z5774,(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u96 96)⟩,⟨Z2362,(R (R Z7004 u44 44) u108 108),Z2362,Z2362⟩,Z3319⟩,⟨⟨(R Z375 u40 40),(R Z4875 u72 72),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1492,(R (R Z6019 u68 68) u116 116),Z1492,Z1492⟩,⟨Z2658,(R Z7201 u82 82),Z2658,Z2658⟩,Z3616⟩,⟨⟨Z567,Z5048,Z567,Z567⟩,⟨Z1821,Z6539,Z1821,Z1821⟩,⟨(R u113 Z2956 113),(R (R Z7483 u110 110) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3823⟩,⟨⟨(R u79 Z752 79),Z5518,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2068 104),(R (R (R Z6788 u44 44) u68 68) u108 108),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3175,(R (R (R Z7835 u44 44) u108 108) u118 118),Z3175,Z3175⟩,Z4105⟩⟩,⟨⟨⟨Z194,(R Z4745 u72 72),Z194,Z194⟩,⟨Z1296,Z5794,Z1296,Z1296⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7037 u82 82) u83 83),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3395⟩,⟨⟨(R u65 Z441 65),(R Z4901 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6120,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2750 u118 118),(R (R (R Z7260 u44 44) u82 82) u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3651⟩,⟨⟨(R u15 Z634 15),Z5112,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1905,(R (R Z6656 u44 44) u108 108),Z1905,Z1905⟩,⟨(R u106 Z3010 106),(R (R Z7626 u44 44) u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3863⟩,⟨⟨(R u79 Z788 79),Z5558,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2112 106),(R (R (R Z6851 u44 44) u68 68) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R (R Z3227 u110 110) u118 118),Z4381⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4568,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1049,Z5613,Z1049,Z1049⟩,⟨Z2229,(R (R Z6915 u82 82) u118 118),Z2229,Z2229⟩,(R u127 Z3254 127)⟩,⟨⟨(R u22 Z259 22),(R Z4817 u72 72),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5826,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u113 Z2535 113),(R Z7135 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3493⟩,⟨⟨(R u106 Z495 106),Z4998,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1737 u42 42),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u127 Z2837 127),(R (R Z7330 u83 83) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩,⟨⟨Z709,Z5166,Z709,Z709⟩,⟨Z1944,(R (R (R Z6726 u44 44) u68 68) u108 108),Z1944,Z1944⟩,⟨Z3071,(R (R (R Z7730 u30 30) u116 116) u118 118),Z3071,Z3071⟩,(R Z4009 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z5755,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2338,(R Z6967 u110 110),Z2338,Z2338⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u15 Z308 15),(R Z4860 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1447,Z5869,Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R (R (R (R Z7183 u44 44) u82 82) u83 83) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3561⟩,⟨⟨(R u15 Z531 15),Z5030,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1797,Z6428,Z1797,Z1797⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7441 u30 30) u116 116),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3765⟩,⟨⟨(R u15 Z739 15),Z5468,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2007 104),(R (R Z6754 u68 68) u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3137 63),(R Z7767 u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R Z4047 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4706,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1239,Z5779,Z1239,Z1239⟩,⟨(R Z2369 u42 42),(R Z7014 u118 118),(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3325⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4881 u72 72),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1497,Z6052,Z1497,Z1497⟩,⟨(R Z2671 u20 20),(R (R Z7238 u30 30) u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3620⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z5052,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z6552 u44 44) u108 108),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2978,(R (R (R Z7583 u30 30) u44 44) u108 108),Z2978,Z2978⟩,Z3829⟩,⟨⟨Z758,Z5543,Z758,Z758⟩,⟨(R u104 (R Z2079 u72 72) 104),(R Z6809 u68 68),(R u104 (R Z2079 u72 72) 104),(R u104 (R Z2079 u72 72) 104)⟩,⟨Z3191,(R (R (R Z7848 u44 44) u108 108) u118 118),Z3191,Z3191⟩,Z4130⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4749 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5804,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z7050 u82 82) u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3412⟩,⟨⟨(R u65 Z450 65),Z4916,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32),(R (R Z6151 u44 44) u108 108),(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32)⟩,⟨(R u22 Z2762 22),(R (R Z7268 u82 82) u110 110),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3665⟩,⟨⟨(R u79 Z647 79),Z5129,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1917,(R (R (R Z6676 u44 44) u108 108) u110 110),Z1917,Z1917⟩,⟨(R u63 Z3019 63),(R Z7632 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5563,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2135,(R (R (R (R Z6876 u44 44) u68 68) u108 108) u118 118),Z2135,Z2135⟩,(R u63 Z3233 63),Z4389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4573,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1071 u86 86),Z5622,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2236 u108 108),(R (R (R Z6927 u44 44) u83 83) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u22 Z267 22),(R Z4822 u72 72),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u92 Z1371 92),Z5831,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u113 Z2540 113),(R Z7150 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3500⟩,⟨⟨(R u106 Z500 106),Z5016,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u106 Z1755 106),(R Z6232 u82 82),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u127 Z2847 127),(R (R (R Z7357 u44 44) u83 83) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3745⟩,⟨⟨(R Z719 u110 110),Z5183,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u104 Z1951 104),(R (R Z6731 u68 68) u82 82),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7739 u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4602,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5759,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z2345 u110 110),(R (R (R Z6987 u30 30) u44 44) u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z341 79),(R Z4866 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5959 u68 68),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2598 49),(R Z7189 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3577⟩,⟨⟨(R u79 Z545 79),Z5034,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1809,(R Z6495 u30 30),Z1809,Z1809⟩,⟨(R u49 Z2932 49),(R (R Z7448 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3773⟩,⟨⟨(R u79 Z744 79),Z5472,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2029,Z2029⟩,⟨(R u127 Z3152 127),(R (R Z7790 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4722,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1260,Z5784,Z1260,Z1260⟩,⟨Z2401,(R (R (R Z7029 u44 44) u108 108) u118 118),Z2401,Z2401⟩,Z3351⟩,⟨⟨(R u1 Z414 1),(R Z4892 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1536,Z6080,Z1536,Z1536⟩,⟨(R u49 Z2706 49),(R (R (R Z7245 u30 30) u82 82) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3637⟩,⟨⟨(R u92 Z603 92),Z5056,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1873,Z6568,Z1873,Z1873⟩,⟨Z2992,(R Z7594 u116 116),Z2992,Z2992⟩,Z3842⟩,⟨⟨(R u15 Z762 15),Z5548,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2083,(R (R Z6816 u68 68) u118 118),Z2083,Z2083⟩,(R Z3201 u30 30),Z4158⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4758 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1317 92),Z5808,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u49 Z2515 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨Z460,Z4958,Z460,Z460⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6168,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u22 Z2769 22),(R (R (R (R Z7283 u44 44) u82 82) u108 108) u110 110),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3677⟩,⟨⟨(R u79 Z659 79),Z5152,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1922,(R (R (R Z6683 u44 44) u108 108) u118 118),Z1922,Z1922⟩,⟨(R u63 Z3031 63),(R (R Z7694 u30 30) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5575,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2182 106),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u63 Z3238 63),Z4434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4478,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,Z5581,Z934,Z934⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z6901 u82 82) u83 83),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u65 Z237 65),(R Z4767 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1326 92),Z5813,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u113 Z2527 113),(R (R Z7125 u30 30) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3456⟩,⟨⟨(R Z482 u42 42),Z4976,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6195 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2808 63),(R (R (R Z7288 u82 82) u110 110) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3699⟩,⟨⟨(R Z692 u30 30),Z5157,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1931,(R Z6712 u118 118),Z1931,Z1931⟩,⟨(R u127 Z3051 127),(R (R Z7710 u30 30) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4578,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1083 22),Z5663,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2300,Z6938,Z2300,Z2300⟩,Z3264⟩,⟨⟨(R Z295 u72 72),(R Z4835 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5837,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u49 Z2545 49),(R (R Z7168 u110 110) u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3528⟩,⟨⟨Z506,Z5021,Z506,Z506⟩,⟨Z1782,Z6328,Z1782,Z1782⟩,⟨Z2860,(R (R (R Z7393 u83 83) u110 110) u118 118),Z2860,Z2860⟩,Z3758⟩,⟨⟨(R u15 Z727 15),Z5192,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1989,(R (R (R Z6743 u44 44) u68 68) u108 108),Z1989,Z1989⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7759 u44 44) u108 108) u110 110),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4035 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4630,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1171,Z5765,Z1171,Z1171⟩,⟨Z2356,(R (R Z6996 u44 44) u108 108),Z2356,Z2356⟩,(R u127 Z3298 127)⟩,⟨⟨Z354,(R Z4872 u72 72),Z354,Z354⟩,⟨Z1482,(R (R (R Z6011 u44 44) u68 68) u108 108),Z1482,Z1482⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R (R Z7197 u44 44) u82 82) u108 108),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3613⟩,⟨⟨(R u79 Z557 79),Z5045,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1815,(R (R (R Z6516 u30 30) u44 44) u108 108),Z1815,Z1815⟩,⟨(R u113 Z2952 113),(R (R (R Z7479 u44 44) u108 108) u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3799⟩,⟨⟨(R u79 Z749 79),Z5504,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2062 104),(R (R Z6782 u30 30) u68 68),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3164 127),(R (R (R Z7809 u44 44) u108 108) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4090⟩⟩,⟨⟨⟨Z159,(R Z4741 u72 72),Z159,Z159⟩,⟨Z1286,Z5790,Z1286,Z1286⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7034 u116 116) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3380⟩,⟨⟨(R u65 Z434 65),(R Z4898 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6100,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2743 113),(R (R Z7253 u82 82) u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3645⟩,⟨⟨(R u15 Z630 15),Z5107,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1897,(R Z6615 u110 110),Z1897,Z1897⟩,⟨(R u106 Z3005 106),(R (R (R Z7623 u44 44) u108 108) u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3858⟩,⟨⟨(R u15 Z767 15),Z5555,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2107 u42 42),(R (R Z6844 u68 68) u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R (R Z3224 u110 110) u118 118),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4554,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z941 u20 20),Z5585,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2212 u44 44),(R (R (R Z6912 u44 44) u82 82) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3251 127)⟩,⟨⟨Z249,(R Z4809 u72 72),Z249,Z249⟩,⟨Z1341,Z5823,Z1341,Z1341⟩,⟨(R u113 Z2531 113),(R (R Z7132 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465⟩,⟨⟨Z486,Z4988,Z486,Z486⟩,⟨(R Z1734 u42 42),(R Z6212 u82 82),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u63 Z2820 63),(R (R Z7296 u30 30) u83 83),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3716⟩,⟨⟨Z703,Z5162,Z703,Z703⟩,⟨Z1941,(R Z6718 u68 68),Z1941,Z1941⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7725 u30 30) u44 44) u108 108) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4585,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z5683,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2318,Z6945,Z2318,Z2318⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z300,(R Z4845 u72 72),Z300,Z300⟩,⟨(R u92 Z1436 92),Z5864,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u49 Z2549 49),(R (R Z7173 u82 82) u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3540⟩,⟨⟨(R u15 Z518 15),Z5026,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1789,(R Z6344 u118 118),Z1789,Z1789⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7435 u30 30),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3762⟩,⟨⟨(R u15 Z732 15),Z5429,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2002 u40 40),(R (R Z6749 u68 68) u82 82),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3127 63),(R (R Z7763 u110 110) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨Z88,Z4678,Z88,Z88⟩,⟨Z1235,Z5775,Z1235,Z1235⟩,⟨Z2363,(R Z7007 u118 118),Z2363,Z2363⟩,Z3320⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4877 u72 72),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1494,Z6032,Z1494,Z1494⟩,⟨Z2661,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2661,Z2661⟩,Z3617⟩,⟨⟨(R Z586 u28 28),Z5049,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1822,Z6540,Z1822,Z1822⟩,⟨(R u113 Z2958 113),(R (R Z7484 u110 110) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3826⟩,⟨⟨(R u79 Z753 79),Z5522,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2070 104),(R (R Z6790 u68 68) u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3177,(R (R (R (R Z7844 u44 44) u108 108) u110 110) u118 118),Z3177,Z3177⟩,Z4107⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4746 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1297,Z5795,Z1297,Z1297⟩,⟨Z2454,(R Z7043 u82 82),Z2454,Z2454⟩,Z3397⟩,⟨⟨(R u65 Z446 65),(R Z4902 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6139,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2755,(R (R Z7262 u82 82) u116 116),Z2755,Z2755⟩,Z3654⟩,⟨⟨Z643,Z5113,Z643,Z643⟩,⟨Z1906,(R Z6659 u110 110),Z1906,Z1906⟩,⟨(R u106 Z3011 106),(R (R Z7628 u110 110) u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3864⟩,⟨⟨(R u79 Z791 79),Z5560,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z2113 106),(R (R Z6852 u68 68) u110 110),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R (R Z3228 u110 110) u118 118),Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1063,Z5614,Z1063,Z1063⟩,⟨Z2230,(R Z6916 u82 82),Z2230,Z2230⟩,(R u127 Z3255 127)⟩,⟨⟨(R u22 Z261 22),(R Z4818 u72 72),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5828,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u113 Z2536 113),(R Z7142 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3495⟩,⟨⟨Z496,Z4999,Z496,Z496⟩,⟨(R u106 Z1749 106),(R (R Z6219 u82 82) u110 110),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u127 Z2840 127),(R (R (R (R Z7348 u30 30) u44 44) u83 83) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩,⟨⟨Z711,Z5168,Z711,Z711⟩,⟨(R Z1947 u40 40),(R (R Z6727 u68 68) u110 110),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z3082,(R (R Z7732 u30 30) u118 118),Z3082,Z3082⟩,(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4590,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,Z5756,Z1129,Z1129⟩,⟨(R Z2342 u110 110),(R Z6968 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z309 15),(R Z4863 u72 72),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1467,Z5870,Z1467,Z1467⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z7184 u82 82) u83 83) u110 110),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3566⟩,⟨⟨(R u79 Z539 79),Z5031,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1799,(R (R Z6431 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u49 Z2920 49),(R (R Z7442 u30 30) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3767⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5469,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u104 Z2009 104),(R (R Z6755 u68 68) u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3139 63),(R Z7774 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4710,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1241,Z5780,Z1241,Z1241⟩,⟨(R Z2370 u42 42),(R (R Z7022 u44 44) u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3326⟩,⟨⟨Z406,(R Z4882 u72 72),Z406,Z406⟩,⟨Z1499,Z6063,Z1499,Z1499⟩,⟨(R Z2672 u20 20),(R (R Z7240 u30 30) u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3632⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z5053,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u104 Z1845 104),(R Z6555 u110 110),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2989 u42 42),(R (R Z7585 u30 30) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3830⟩,⟨⟨(R u15 Z759 15),Z5545,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R Z2080 u72 72) 104),(R Z6810 u68 68),(R u104 (R Z2080 u72 72) 104),(R u104 (R Z2080 u72 72) 104)⟩,⟨Z3194,(R (R (R Z7849 u110 110) u116 116) u118 118),Z3194,Z3194⟩,Z4153⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4750 u72 72),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5805,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z7051 u82 82) u118 118),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3417⟩,⟨⟨(R u65 Z452 65),Z4918,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R (R Z6152 u44 44) u108 108),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32),(R u32 (R (R (R Z1630 u24 24) u30 30) u31 31) 32)⟩,⟨Z2764,(R (R Z7270 u82 82) u118 118),Z2764,Z2764⟩,Z3666⟩,⟨⟨(R u79 Z648 79),Z5148,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1918,(R (R (R Z6679 u44 44) u108 108) u116 116),Z1918,Z1918⟩,⟨(R u63 Z3024 63),(R Z7689 u30 30),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5564,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2170 106),(R (R (R Z6877 u44 44) u68 68) u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u63 Z3234 63),Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4574,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u86 86),Z5628,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2237 u108 108),(R (R Z6928 u83 83) u110 110),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3259 127)⟩,⟨⟨Z269,(R Z4823 u72 72),Z269,Z269⟩,⟨(R u92 Z1377 92),Z5832,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2541,(R (R (R Z7163 u44 44) u108 108) u110 110),Z2541,Z2541⟩,Z3505⟩,⟨⟨(R u106 Z501 106),Z5017,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u106 Z1756 106),(R (R (R Z6275 u44 44) u83 83) u108 108),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u127 Z2849 127),(R (R Z7360 u83 83) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3746⟩,⟨⟨(R Z720 u110 110),Z5185,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u104 Z1954 104),(R (R Z6732 u68 68) u83 83),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3096 u28 28) u44 44),(R (R Z7743 u44 44) u108 108),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4606,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5760,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2347,(R (R Z6988 u30 30) u110 110),Z2347,Z2347⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z343 79),(R Z4867 u72 72),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1478,(R Z5971 u68 68),Z1478,Z1478⟩,⟨(R u49 Z2609 49),(R (R Z7191 u30 30) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3578⟩,⟨⟨(R u79 Z550 79),Z5035,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1811,(R Z6496 u30 30),Z1811,Z1811⟩,⟨(R u113 Z2940 113),(R Z7450 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3774⟩,⟨⟨(R u79 Z745 79),Z5473,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2057 104),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u127 Z3153 127),(R (R Z7791 u110 110) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4084⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4726,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1273,Z5785,Z1273,Z1273⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7030 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3352⟩,⟨⟨(R u1 Z415 1),(R Z4894 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1545,(R (R Z6082 u44 44) u108 108),Z1545,Z1545⟩,⟨(R u49 Z2707 49),(R (R (R Z7246 u30 30) u82 82) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3639⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z5093,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1892,(R (R Z6583 u44 44) u108 108),Z1892,Z1892⟩,⟨(R u106 Z2994 106),(R Z7595 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3847⟩,⟨⟨(R u15 Z763 15),Z5549,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2099,(R Z6817 u68 68),Z2099,Z2099⟩,(R Z3202 u30 30),Z4174⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4759 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1318 92),Z5809,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u49 Z2522 49),(R Z7104 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3437⟩,⟨⟨Z462,Z4962,Z462,Z462⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6175 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u22 Z2771 22),(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3680⟩,⟨⟨(R u79 Z660 79),Z5153,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1923,(R (R (R Z6684 u44 44) u108 108) u118 118),Z1923,Z1923⟩,⟨(R u63 Z3037 63),(R (R Z7695 u30 30) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5577,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R Z6883 u68 68) u118 118),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,(R u63 Z3239 63),Z4454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23902 ok23902)
