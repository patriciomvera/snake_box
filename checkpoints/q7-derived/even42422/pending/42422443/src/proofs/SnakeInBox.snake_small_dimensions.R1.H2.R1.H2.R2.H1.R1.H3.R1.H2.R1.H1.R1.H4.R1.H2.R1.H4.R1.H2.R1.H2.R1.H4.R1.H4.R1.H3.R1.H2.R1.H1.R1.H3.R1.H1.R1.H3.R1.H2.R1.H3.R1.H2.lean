import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s20638 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95669054717996) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 990900776048754758) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1126020867820241050) (lf 97863514603568) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3359035)) (node (node (lf 13624270987) (lf 1080959575597416494) (lf 13624270987) (lf 13624270987)) (node (lf 133603213598867) (lf 74773770403848) (lf 133603213598867) (lf 133603213598867)) (node (lf 8255283307) (lf 1098976173398753330) (lf 8255283307) (lf 8255283307)) (lf 3252619)) (node (node (lf 14161240211) (lf 119852807929940) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 828739304229896204) (lf 8389107771) (lf 8389107771)) (node (lf 112434528969722038816768052) (lf 990899677141106756) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 8855211853688846254096)) (node (node (lf 990878240020267148) (lf 105014501408806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1053962173398212802) (lf 9002947938064399990804) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2056439) (lf 9297915703657241051164))) (node (node (node (lf 872488965) (lf 819749698234925100) (lf 872488965) (lf 872488965)) (node (lf 33538124898317) (lf 7248609375) (lf 33538124898317) (lf 33538124898317)) (node (lf 778327) (lf 990895278289027120) (lf 778327) (lf 778327)) (lf 3342661)) (node (node (lf 6346382602072256233604) (lf 13825065012) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11363716799950966136882) (lf 7231970428395444469768) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7584211023) (lf 9002893914660080746552) (lf 7584211023) (lf 7584211023)) (lf 3408255)) (node (node (lf 10256777044238822162438) (lf 105012488110088) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 138551150198940) (lf 747678905225494548) (lf 138551150198940) (lf 138551150198940)) (node (lf 13872528070710259515496) (lf 945870277937086544) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 927820693310439440)) (node (node (lf 2214830097) (lf 111063492804656) (lf 2214830097) (lf 2214830097)) (node (lf 936862535504150670) (lf 91266444820518) (lf 936862535504150670) (lf 936862535504150670)) (lf 3162371) (lf 1080949679992504348))) (node (node (node (lf 2617319431) (lf 1135001672419835948) (lf 2617319431) (lf 2617319431)) (node (lf 11142328842871013457934) (lf 7305577260705321746440) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1892547) (lf 1098989367538040880) (lf 1892547) (lf 1892547)) (lf 3424599)) (node (node (lf 11745222791) (lf 12214501430) (lf 11745222791) (lf 11745222791)) (node (lf 1515577) (lf 891787499989942280) (lf 1515577) (lf 1515577)) (node (lf 62129722499121) (lf 101162318364728) (lf 62129722499121) (lf 62129722499121)) (lf 13087653934)) (node (node (lf 3959660571) (lf 936825694683004940) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 1098959680723877908) (lf 1614019) (lf 1614019)) (lf 9298289549712696230074) (lf 9297996761853464100880)) (node (node (lf 56628540203047) (lf 990896933328093234) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033618231379) (lf 91266713714726) (lf 50033618231379) (lf 50033618231379)) (lf 3227925) (lf 6862963506918730334248))) (node (node (node (lf 11342520455) (lf 102266258800686) (lf 11342520455) (lf 11342520455)) (node (lf 62125695688721) (lf 9002758780282980319240) (lf 62125695688721) (lf 62125695688721)) (node (lf 7047274567) (lf 828760194950823986) (lf 7047274567) (lf 7047274567)) (lf 3309929)) (node (node (lf 79724123619464) (lf 704596) (lf 79724123619464) (lf 79724123619464)) (node (lf 11585104750433446281242) (lf 765688905688498188) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16443662547) (lf 990895279094595644) (lf 16443662547) (lf 16443662547)) (lf 8855139796094808195088)) (node (node (lf 51129237020685) (lf 945837291984273428) (lf 51129237020685) (lf 51129237020685)) (node (lf 126457193447558) (lf 846758100785922068) (lf 126457193447558) (lf 126457193447558)) (lf 9445872513900345000124) (lf 1080943082923016208)) (node (node (lf 31339370061863) (lf 105015977803836) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327672045589) (lf 7674692304856976687146) (lf 64327672045589) (lf 64327672045589)) (lf 3309867) (lf 100066832859176)))) (node (node (node (node (lf 155659) (lf 8855220876281263800364) (lf 155659) (lf 155659)) (node (lf 129204361732267) (lf 936859779543466058) (lf 129204361732267) (lf 129204361732267)) (node (lf 68725718605909) (lf 882806686598234160) (lf 68725718605909) (lf 68725718605909)) (lf 3350935)) (node (node (lf 1155085) (lf 1135002771931185198) (lf 1155085) (lf 1155085)) (node (lf 133053390676114) (lf 7305712368694143107080) (lf 133053390676114) (lf 133053390676114)) (node (lf 16040943819) (lf 7674692312553558081592) (lf 16040943819) (lf 16040943819)) (lf 3449251)) (node (node (lf 29139004465171) (lf 1135039055815180400) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094074925) (lf 846753702739410956) (lf 4094074925) (lf 4094074925)) (node (lf 16913441010) (lf 1098986069003436100) (lf 16913441010) (lf 16913441010)) (lf 6715398548333900709904)) (node (node (lf 270359) (lf 860290894329774122) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 990873288862040084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023615) (lf 9297933718055750565916))) (node (node (node (lf 4630618117) (lf 113261241024556) (lf 4630618117) (lf 4630618117)) (node (lf 59927477755949) (lf 6124949611188743929864) (lf 59927477755949) (lf 59927477755949)) (node (lf 2105553) (lf 891820483057057840) (lf 2105553) (lf 2105553)) (lf 3293515)) (node (node (lf 774704907278172292) (lf 16107044916) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772698647) (lf 846751503984590856) (lf 31339772698647) (lf 31339772698647)) (node (lf 16175194343) (lf 9002902921859335503928) (lf 16175194343) (lf 16175194343)) (lf 3539327)) (node (node (lf 12282159251) (lf 1098983321566609416) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 9002758786880050085908) (lf 1564855) (lf 1564855)) (node (lf 8389615707) (lf 990907373722501202) (lf 8389615707) (lf 8389615707)) (lf 1134986279256490000)) (node (node (lf 352291) (lf 115455096930352) (lf 352291) (lf 352291)) (node (lf 1712209) (lf 9002812839971183280166) (lf 1712209) (lf 1712209)) (lf 3318163) (lf 9297996768450533867548))) (node (node (node (lf 11208302727) (lf 927837185984856110) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 9002677715489687502856) (lf 131403384938639) (lf 131403384938639)) (node (lf 1089999768121016514) (lf 990907372917112880) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3391835)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (node (lf 8120639543) (lf 8117513223126915891208) (lf 8120639543) (lf 8120639543)) (node (lf 17181843694) (lf 8117450201319434911804) (lf 17181843694) (lf 17181843694)) (lf 1597524)) (node (node (lf 10537361547) (lf 105012756578316) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 6936804515414115024916) (lf 1613893) (lf 1613893)) (lf 68727329235005) (lf 119856431841296)) (node (node (lf 88859811120685952352403462) (lf 882810542673657912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 133055538421954) (lf 828755793683021866) (lf 133055538421954) (lf 133055538421954)) (lf 3326231) (lf 9297933724652820332584))) (node (node (node (lf 11342585993) (lf 9297996778346138517550) (lf 11342585993) (lf 11342585993)) (node (lf 3288670225) (lf 7305676339897124077576) (lf 3288670225) (lf 3288670225)) (node (lf 16040911015) (lf 9002857882564526833714) (lf 16040911015) (lf 16040911015)) (lf 3309933)) (node (node (lf 114358941221000) (lf 16912449620) (lf 114358941221000) (lf 114358941221000)) (node (lf 103916399583387) (lf 801717702841729036) (lf 103916399583387) (lf 103916399583387)) (node (lf 16846315731) (lf 1098981670956924988) (lf 16846315731) (lf 16846315731)) (lf 756683905725431824)) (node (node (lf 85837127663781805736280084) (lf 81371108990996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4765294601) (lf 7674728321559367811092) (lf 4765294601) (lf 4765294601)) (lf 1056891) (lf 9298140877041540218896)) (node (node (lf 57728185999399) (lf 909834889686761540) (lf 57728185999399) (lf 57728185999399)) (node (lf 1794139) (lf 882798992432857130) (lf 1794139) (lf 1794139)) (lf 3506479) (lf 131952670539816)))) (node (node (node (node (lf 1204357) (lf 837764092583641132) (lf 1204357) (lf 1204357)) (node (lf 1053944579064430763) (lf 945870277333106768) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1567303803656110108) (lf 101162049536048) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3473729)) (node (node (lf 9887652997286160605188) (lf 12214255668) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 64325255864371) (lf 9002812823478508863496) (lf 64325255864371) (lf 64325255864371)) (node (lf 15772246187) (lf 846777892263657528) (lf 15772246187) (lf 15772246187)) (lf 3219847)) (node (node (lf 10182981059645553156114) (lf 860278797419986952) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 8389107757) (lf 7748515293456293724172) (lf 8389107757) (lf 8389107757)) (node (lf 2023543) (lf 9002947965552190685254) (lf 2023543) (lf 2023543)) (lf 783705505637187600)) (node (node (lf 10551960966120767406094) (lf 105014769811498) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 114912858300615) (lf 6936741474914936373286) (lf 114912858300615) (lf 114912858300615)) (lf 8658067569) (lf 8855220867485170778140))) (node (node (node (lf 1122437) (lf 11543707692) (lf 1122437) (lf 1122437)) (node (lf 11611234445) (lf 7231754255613330292744) (lf 11611234445) (lf 11611234445)) (node (lf 942187) (lf 990899676335603760) (lf 942187) (lf 942187)) (lf 3178833)) (node (node (lf 5301739535) (lf 113255469662260) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 7748515291257270468616) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040911055) (lf 936849884542795832) (lf 16040911055) (lf 16040911055)) (lf 13087408144)) (node (node (lf 1237141) (lf 860278797688422412) (lf 1237141) (lf 1237141)) (node (lf 1441222253529727024) (lf 846758097833033748) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16980599027) (lf 134148204101736) (lf 16980599027) (lf 16980599027)) (lf 819734302790434832)) (node (node (lf 15369314437) (lf 6980100144) (lf 15369314437) (lf 15369314437)) (node (lf 7583965201) (lf 7674692302657953431590) (lf 7583965201) (lf 7583965201)) (lf 3293453) (lf 10469965852))) (node (node (node (lf 11208417415) (lf 1135002771930906670) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 6789149491433807593480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7047258181) (lf 120953527566384) (lf 7047258181) (lf 7047258181)) (lf 3244381)) (node (node (lf 44533509398537) (lf 131953878499386) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524279119913) (lf 9003001974662858768392) (lf 66524279119913) (lf 66524279119913)) (node (lf 17181843664) (lf 891816087292264508) (lf 17181843664) (lf 17181843664)) (lf 1597560)) (node (node (lf 14698111123) (lf 860280997248581652) (lf 14698111123) (lf 14698111123)) (node (lf 125357547602052) (lf 8117396136133673811988) (lf 125357547602052) (lf 125357547602052)) (lf 139105067245757) (lf 927820693713305616)) (node (node (lf 100616656707719) (lf 101162318291000) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995625029) (lf 93465468076074) (lf 51132995625029) (lf 51132995625029)) (lf 3473695) (lf 783718699776720936))) (node (node (node (lf 2885787659) (lf 119858445107246) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 828737101985349640) (lf 1466419) (lf 1466419)) (node (lf 1108016365720617126) (lf 9002893911361545863218) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3441009)) (node (node (lf 5570453523) (lf 16912449622) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029098) (lf 990868890009862156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2007157) (lf 891820485338775620) (lf 2007157) (lf 2007157)) (lf 756683910288834576)) (node (node (lf 121506572230805) (lf 860285396503117862) (lf 121506572230805) (lf 121506572230805)) (node (lf 7047094341) (lf 9002893894868871446548) (lf 7047094341) (lf 7047094341)) (lf 974959) (lf 6346436651858344083484)) (node (node (lf 57727649128457) (lf 945863680263340100) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510733439179) (lf 9002956957358282653738) (lf 121510733439179) (lf 121510733439179)) (lf 3424565) (lf 1080956277062533160)))) (node (node (node (node (lf 1597579) (lf 1135001672419278892) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 120953259155548) (lf 1417261) (lf 1417261)) (node (lf 14832853149) (lf 891816085010481200) (lf 14832853149) (lf 14832853149)) (lf 3178821)) (node (node (lf 86321394720901) (lf 12482723892) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538930286613) (lf 7674674271766769500168) (lf 33538930286613) (lf 33538930286613)) (node (lf 13429788193594314407980) (lf 7748515317645549535288) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3441021)) (node (node (lf 10537312403) (lf 882780300131205128) (lf 10537312403) (lf 10537312403)) (node (lf 139100906021021) (lf 891789699013197836) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577880247) (lf 990900776652734534) (lf 16577880247) (lf 16577880247)) (lf 9297942718657935556624)) (node (node (lf 1237135) (lf 105015977410608) (lf 1237135) (lf 1237135)) (node (lf 131405666967695) (lf 846767993437683750) (lf 131405666967695) (lf 131405666967695)) (lf 1056881) (lf 10469408796))) (node (node (node (lf 13221601413) (lf 94566053740588) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 6124985639985762959368) (lf 1433647) (lf 1433647)) (node (lf 1990885) (lf 936857579513495600) (lf 1990885) (lf 1990885)) (lf 3227987)) (node (node (lf 11745239183) (lf 138546787287092) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925158) (lf 9002893888271801679880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1974385) (lf 945857083797553208) (lf 1974385) (lf 1974385)) (lf 878297596391964716)) (node (node (lf 1515669) (lf 860288693293219852) (lf 1515669) (lf 1515669)) (node (lf 565315) (lf 945837291111579668) (lf 565315) (lf 565315)) (lf 16846315739) (lf 102264245534736)) (node (node (lf 15302197380) (lf 134148203995184) (lf 15302197380) (lf 15302197380)) (node (lf 132505178595473) (lf 909818391173873702) (lf 132505178595473) (lf 132505178595473)) (lf 3490065) (lf 1080949680529866780))) (node (node (node (lf 1122313) (lf 819750795464851502) (lf 1122313) (lf 1122313)) (node (lf 26941189333009) (lf 7748380183268449107976) (lf 26941189333009) (lf 26941189333009)) (node (lf 16443547845) (lf 134148204101680) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 79724190736521) (lf 13825130574) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416630952) (lf 666609713886167052) (lf 12416630952) (lf 12416630952)) (node (lf 7986896947) (lf 936852083566051388) (lf 7986896947) (lf 7986896947)) (lf 6862891436130552741904)) (node (node (lf 1286173) (lf 860290892853379092) (lf 1286173) (lf 1286173)) (node (lf 127007486173319) (lf 7305757411287486660628) (lf 127007486173319) (lf 127007486173319)) (lf 141304224522429) (lf 981863889644453904)) (node (node (lf 1035923583082487942) (lf 936852082962071612) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 46734814781461) (lf 9002812842170206535722) (lf 46734814781461) (lf 46734814781461)) (lf 3326247) (lf 837761893560385576))) (node (node (node (lf 10403029131) (lf 927837186521940014) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 909801896485978120) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8121032745) (lf 936846586007912498) (lf 8121032745) (lf 8121032745)) (lf 3539313)) (node (node (lf 14161191059) (lf 138554572243056) (lf 14161191059) (lf 14161191059)) (node (lf 1548349) (lf 9002812825677532119052) (lf 1548349) (lf 1548349)) (node (lf 66528305913909) (lf 9002947964452679057476) (lf 66528305913909) (lf 66528305913909)) (lf 94567664025616)) (node (node (lf 121506572181645) (lf 882796792805621798) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519692063694914) (lf 891794097059708948) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2105595) (lf 6862945485923151052828)) (node (node (lf 12416524425) (lf 107764958199876) (lf 12416524425) (lf 12416524425)) (node (lf 138003542139035) (lf 846774590507466800) (lf 138003542139035) (lf 138003542139035)) (lf 3408183) (lf 9298239969427482083368))))) (node (node (node (node (node (lf 155653) (lf 7600842279266732589100) (lf 155653) (lf 155653)) (node (lf 90068884532266470469812234) (lf 108864469794886) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1126020867820175514) (lf 97863783039024) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3391803)) (node (node (lf 11476885643) (lf 1135002771931168814) (lf 11476885643) (lf 11476885643)) (node (lf 102266796662930) (lf 74774038839304) (lf 102266796662930) (lf 102266796662930)) (node (lf 7315742795) (lf 1098976173398786098) (lf 7315742795) (lf 7315742795)) (lf 3375481)) (node (node (lf 14161436819) (lf 131949449314388) (lf 14161436819) (lf 14161436819)) (node (lf 33539064504349) (lf 828739304498331660) (lf 33539064504349) (lf 33539064504349)) (node (lf 112434676543674628493180980) (lf 9003002007648207601732) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 774698308798349328)) (node (node (lf 990895282651873428) (lf 1098983323579875366) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 981897982089117834) (lf 8117513229723985657876) (lf 981897982089117834) (lf 981897982089117834)) (lf 2056431) (lf 774704901304713244))) (node (node (node (lf 1409359877) (lf 102266124582956) (lf 1409359877) (lf 1409359877)) (node (lf 59927477723179) (lf 134153237332072) (lf 59927477723179) (lf 59927477723179)) (node (lf 778319) (lf 103361072824368) (lf 778319) (lf 778319)) (lf 3162439)) (node (node (lf 702640716170477700) (lf 688180) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11363716797751741530132) (lf 7305757404690416893960) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 7584210991) (lf 7674737348549831868472) (lf 7584210991) (lf 7584210991)) (lf 3441023)) (node (node (lf 1237139) (lf 74773770788872) (lf 1237139) (lf 1237139)) (node (lf 1135011022429847708) (lf 6936723450620822208532) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 13872528070710259515448) (lf 114356457898064) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 79170474770448)) (node (node (lf 270365) (lf 114362027737136) (lf 270365) (lf 270365)) (node (lf 1071971074416656526) (lf 1098969576328527910) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3187075) (lf 1134992876326256668))) (node (node (node (lf 4765048839) (lf 819750793317351470) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 7674512142180183867400) (lf 96218744414351) (lf 96218744414351)) (node (lf 1990891) (lf 945870276460675120) (lf 1990891) (lf 1990891)) (lf 3490135)) (node (node (lf 13892706439) (lf 12214517814) (lf 13892706439) (lf 13892706439)) (node (lf 3825655861) (lf 891787500258377736) (lf 3825655861) (lf 3825655861)) (node (lf 62129454063665) (lf 1098979471933636664) (lf 62129454063665) (lf 62129454063665)) (lf 138546787147828)) (node (node (lf 6107144219) (lf 945832893937762316) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 6789203541226405904404) (lf 1630403) (lf 1630403)) (lf 2072701) (lf 113259361976336)) (node (node (lf 88859811120685952419553314) (lf 105015306682418) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102158438020456222141603906) (lf 1098969576328986662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3277077) (lf 94569274638376))) (node (node (node (lf 9731907717) (lf 7600896323561772761134) (lf 9731907717) (lf 9731907717)) (node (lf 3288703017) (lf 765686706665242632) (lf 3288703017) (lf 3288703017)) (node (lf 7047274535) (lf 9002839868166017318962) (lf 7047274535) (lf 7047274535)) (lf 3178861)) (node (node (lf 936828446616682632) (lf 14630469716) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11585104750433446215706) (lf 6789167508031340363788) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16443662515) (lf 9003002003250161090620) (lf 16443662515) (lf 16443662515)) (lf 9297861653864642740240)) (node (node (lf 51131384569877) (lf 990873288258060308) (lf 51131384569877) (lf 51131384569877)) (node (lf 1035941177349128326) (lf 846758101054357524) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153060609606779068) (lf 79172890968080)) (node (node (lf 26940786663433) (lf 1098983325056270396) (lf 26940786663433) (lf 26940786663433)) (node (lf 64327135043605) (lf 846770195413827626) (lf 64327135043605) (lf 64327135043605)) (lf 3359023) (lf 819747496795750440)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783720901215895596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431499) (lf 990902975072010314) (lf 102815948431499) (lf 102815948431499)) (node (lf 51133398294557) (lf 891813885987192880) (lf 51133398294557) (lf 51133398294557)) (lf 3375425)) (node (node (lf 9887652990688889487364) (lf 1080959576134516782) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089973376620322962) (lf 7748434226463977652232) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16040943787) (lf 7748479288848530505784) (lf 16040943787) (lf 16040943787)) (lf 3506553)) (node (node (lf 46732801187861) (lf 107764958093380) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 846753703007846412) (lf 4094074909) (lf 4094074909)) (node (lf 16443654372) (lf 7748542346939895201862) (lf 16443654372) (lf 16443654372)) (lf 6862972500923845558288)) (node (node (lf 270351) (lf 882810541734133802) (lf 270351) (lf 270351)) (node (lf 1695823) (lf 9003001981259928535060) (lf 1695823) (lf 1695823)) (lf 1958079) (lf 783712100559470620))) (node (node (node (lf 4630683653) (lf 11543412780) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 630578717843881992) (lf 59926672416781) (lf 59926672416781)) (node (lf 17181671632) (lf 909834881834975280) (lf 17181671632) (lf 17181671632)) (lf 3359055)) (node (node (lf 774704907479523460) (lf 983092) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11437512781245968695334) (lf 9002857859474782650376) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16175194319) (lf 909828286778523704) (lf 16175194319) (lf 16175194319)) (lf 878296495001272336)) (node (node (lf 12282159239) (lf 1098953083654496264) (lf 12282159239) (lf 12282159239)) (node (lf 1564847) (lf 765693303735009300) (lf 1564847) (lf 1564847)) (node (lf 8389615675) (lf 9003002015344788996178) (lf 8389615675) (lf 8389615675)) (lf 100065222246416)) (node (node (lf 417827) (lf 120959097602096) (lf 417827) (lf 417827)) (node (lf 7583965263) (lf 6936804525309719674918) (lf 7583965263) (lf 7583965263)) (lf 3350935) (lf 113260167282716))) (node (node (node (lf 13355786375) (lf 95663149187118) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 6272640657369000624136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1876069) (lf 115455700910128) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 26939175837705) (lf 100063611879478) (lf 26939175837705) (lf 26939175837705)) (node (lf 66524279136297) (lf 945830695518486536) (lf 66524279136297) (lf 66524279136297)) (node (lf 16175186128) (lf 882808888037507132) (lf 16175186128) (lf 16175186128)) (lf 1597526)) (node (node (lf 12550643867) (lf 76973062479884) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910645915652) (lf 7231952420594004721684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 68726792364093) (lf 131951059927056)) (node (node (lf 100617059377319) (lf 882806688410271800) (lf 100617059377319) (lf 100617059377319)) (node (lf 119860928987282) (lf 846770192460939306) (lf 119860928987282) (lf 119860928987282)) (lf 3391773) (lf 783718697629237288))) (node (node (node (lf 756683911430455428) (lf 113261375242286) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7583703081) (lf 765686710423339016) (lf 7583703081) (lf 7583703081)) (node (lf 16577781959) (lf 7305793456577180106802) (lf 16577781959) (lf 16577781959)) (lf 3342701)) (node (node (lf 1204243) (lf 14630469718) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 828739301008605196) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846315699) (lf 7674737355146901635140) (lf 16846315699) (lf 16846315699)) (lf 92368640737296)) (node (node (lf 85837127663781805736280076) (lf 1098983322371915796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7047094343) (lf 7748515297854340235284) (lf 7047094343) (lf 7047094343)) (lf 1056863) (lf 1080943083460100112)) (node (node (lf 57727112241161) (lf 909834883244310596) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133398278219) (lf 882798992701292586) (lf 51133398278219) (lf 51133398278219)) (lf 3162419) (lf 11275272232)))) (node (node (node (node (lf 1138823) (lf 11543150636) (lf 1138823) (lf 1138823)) (node (lf 1053937981860438154) (lf 990906273606893648) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12839492372788973043740) (lf 101162317971504) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3506497)) (node (node (lf 86321394720907) (lf 100061195714612) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834773) (lf 6936804508817045258248) (lf 33538661834773) (lf 33538661834773)) (node (lf 68727060930605) (lf 9002857885863061717048) (lf 68727060930605) (lf 68727060930605)) (lf 3375485)) (node (node (lf 10182981059645083369476) (lf 105012487651336) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107741) (lf 882782499758440460) (lf 8389107741) (lf 8389107741)) (node (lf 8121147479) (lf 8117513257211776352326) (lf 8121147479) (lf 8121147479)) (lf 783705505771405328)) (node (node (lf 1269911) (lf 1098983323848310826) (lf 1269911) (lf 1269911)) (node (lf 131405666967755) (lf 765703203097755686) (lf 131405666967755) (lf 131405666967755)) (lf 1056893) (lf 783712105122873372))) (node (node (node (lf 13221568645) (lf 138550008840236) (lf 13221568645) (lf 13221568645)) (node (lf 103915460059277) (lf 7305541231908302716936) (lf 103915460059277) (lf 103915460059277)) (node (lf 106994141370981130044981282) (lf 107759119401008) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211601)) (node (node (lf 5301985295) (lf 1080977167783411764) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957911) (lf 8117450172732132589576) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040911023) (lf 936849884811231288) (lf 16040911023) (lf 16040911023)) (lf 878296495806578716)) (node (node (lf 1237129) (lf 747674510333100044) (lf 1237129) (lf 1237129)) (node (lf 1441222253529727008) (lf 882786895388868628) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 16980599019) (lf 8855256889685120040976)) (node (node (lf 11544100996) (lf 12818677808) (lf 11544100996) (lf 11544100996)) (node (lf 1513271052884099088) (lf 846767996390572070) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 3326221) (lf 138548935098396))) (node (node (node (lf 13355901063) (lf 100067235512366) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 6936723444023752441864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852630117) (lf 1098999263142838320) (lf 7852630117) (lf 7852630117)) (lf 3277149)) (node (node (lf 82209907356971112272592904) (lf 12483231802) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639529) (lf 74774039298056) (lf 8120639529) (lf 8120639529)) (node (lf 1990771) (lf 891816087560699964) (lf 1990771) (lf 1990771)) (lf 16913031292)) (node (node (lf 12550627467) (lf 105013292957716) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 828743702276407316) (lf 1630279) (lf 1630279)) (lf 139105067049149) (lf 927820693847523344)) (node (node (lf 100617059360903) (lf 1098983324787834936) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045651) (lf 93465736511530) (lf 64327672045651) (lf 64327672045651)) (lf 3490079) (lf 8855220874082240544808))) (node (node (node (lf 5033271307) (lf 131953073193006) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 846751500763267080) (lf 32439284441139) (lf 32439284441139)) (node (lf 8121098345) (lf 7674737345251296985138) (lf 8121098345) (lf 8121098345)) (lf 3457393)) (node (node (lf 10134659219) (lf 131956025983066) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029082) (lf 76972793659404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68727329415221) (lf 891820485607211076) (lf 68727329415221) (lf 68727329415221)) (lf 6420241635954756255760)) (node (node (lf 103914386186381) (lf 860288695038050342) (lf 103914386186381) (lf 103914386186381)) (node (lf 5436383241) (lf 7674737328758622568468) (lf 5436383241) (lf 5436383241)) (lf 974943) (lf 6420223628153316507676)) (node (node (lf 57728185999369) (lf 990899676537126980) (lf 57728185999369) (lf 57728185999369)) (node (lf 138003542139091) (lf 93465736970282) (lf 138003542139091) (lf 138003542139091)) (lf 3506485) (lf 92367030485032)))) (node (node (node (node (lf 1597587) (lf 100067101294636) (lf 1597587) (lf 1597587)) (node (lf 33538393350187) (lf 120953527591004) (lf 33538393350187) (lf 33538393350187)) (node (lf 139103053766813) (lf 909830483788398640) (lf 139103053766813) (lf 139103053766813)) (lf 3227973)) (node (node (lf 95117487743109) (lf 102260219002932) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325524332597) (lf 828737105206640648) (lf 64325524332597) (lf 64325524332597)) (node (lf 13429788191944845590572) (lf 8117450199120411656248) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3539325)) (node (node (lf 10537312389) (lf 891817738707189768) (lf 10537312389) (lf 10537312389)) (node (lf 139100905906333) (lf 891789699281633292) (lf 139100905906333) (lf 139100905906333)) (node (lf 16577781943) (lf 9003002008747719229510) (lf 16577781943) (lf 16577781943)) (lf 819734300642934800)) (node (node (lf 1564823) (lf 107764957872176) (lf 1564823) (lf 1564823)) (node (lf 131405532717255) (lf 882796790993518630) (lf 131405532717255) (lf 131405532717255)) (lf 17249050865) (lf 927827290380206108))) (node (node (node (lf 1220741) (lf 1135001672419541036) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 666607514862911496) (lf 26941189349415) (lf 26941189349415)) (node (lf 1876163) (lf 990900775847247920) (lf 1876163) (lf 1876163)) (lf 3277139)) (node (node (lf 13892722831) (lf 131948912230452) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651925142) (lf 7674737322161552801800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62129856946281) (lf 9002956965054864048184) (lf 62129856946281) (lf 62129856946281)) (lf 107213926858796)) (node (node (lf 1515657) (lf 882810539720867852) (lf 1515657) (lf 1515657)) (node (lf 581699) (lf 990873288056373268) (lf 581699) (lf 581699)) (lf 16846315707) (lf 7600896307069098344464)) (node (node (lf 15302230148) (lf 846774592856358962) (lf 15302230148) (lf 15302230148)) (node (lf 16174948497) (lf 945847188192903206) (lf 16174948497) (lf 16174948497)) (lf 3522833) (lf 9298239962830412316700))) (node (node (node (lf 2751602697) (lf 8855256906177794457646) (lf 2751602697) (lf 2751602697)) (node (lf 62125695688745) (lf 8117315064743311228936) (lf 62125695688745) (lf 62125695688745)) (node (lf 2007269) (lf 6936804531906789441586) (lf 2007269) (lf 2007269)) (lf 3162467)) (node (node (lf 114908697059469) (lf 131955220676686) (lf 114908697059469) (lf 114908697059469)) (node (lf 1531963) (lf 747674507178983436) (lf 1531963) (lf 1531963)) (node (lf 7718199347) (lf 936852083834486844) (lf 7718199347) (lf 7718199347)) (lf 85771570872336)) (node (node (lf 33537051025421) (lf 882810540257738772) (lf 33537051025421) (lf 33537051025421)) (node (lf 126457663250626) (lf 7453331363877431509012) (lf 126457663250626) (lf 126457663250626)) (lf 139104664395965) (lf 1080943082922999824)) (node (node (lf 1035927981128999046) (lf 945860937725395004) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 64327135158293) (lf 6936804527508742930474) (lf 64327135158293) (lf 64327135158293)) (lf 3162411) (lf 11274715176))) (node (node (node (lf 11476770955) (lf 8855364992568851546158) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 936823494652854280) (lf 102816619585683) (lf 102816619585683)) (node (lf 108807751488355205487820840) (lf 9002947954557074407474) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3178869)) (node (node (lf 12013723795) (lf 16912449656) (lf 12013723795) (lf 12013723795)) (node (lf 4094124085) (lf 6936804511016068513804) (lf 4094124085) (lf 4094124085)) (node (lf 68727329169461) (lf 8117513256112264724548) (lf 68727329169461) (lf 68727329169461)) (lf 7600833256674315042832)) (node (node (lf 121508719730837) (lf 990896932522786854) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175256455500754599946) (lf 9002902902068126203924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2105591) (lf 92369446043676)) (node (node (lf 101166412513416) (lf 107759388057668) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410684874907) (lf 882803388063301680) (lf 120410684874907) (lf 120410684874907)) (lf 3424567) (lf 783720896652492844))))) (node (node (node (node (node (lf 90119) (lf 783720898799976492) (lf 90119) (lf 90119)) (node (lf 102816082665643) (lf 108858631249990) (lf 102816082665643) (lf 102816082665643)) (node (lf 1126020317460381850) (lf 1098976173398310960) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3440955)) (node (node (lf 13624369291) (lf 1080959575597432878) (lf 13624369291) (lf 13624369291)) (node (lf 133053390700723) (lf 1098953083654111240) (lf 133053390700723) (lf 133053390700723)) (node (lf 7315742763) (lf 7231970454783723536440) (lf 7315742763) (lf 7315742763)) (lf 3408249)) (node (node (lf 7748434236364146507923) (lf 1135039055815114836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860085) (lf 7231970430594467725324) (lf 68723570860085) (lf 68723570860085)) (node (lf 138554908754148) (lf 107759388131396) (lf 138554908754148) (lf 138554908754148)) (lf 9297933711458680799248)) (node (node (lf 990895282651873420) (lf 105014769352746) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1053955576127045770) (lf 945837292588253204) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2056383) (lf 6862963500321660567580))) (node (node (node (lf 4630585349) (lf 837764094328520748) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 134148204068959) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810641) (lf 103361341259824) (lf 1810641) (lf 1810641)) (lf 3162443)) (node (node (lf 774698310208405636) (lf 704564) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 8117414143935113560072) (lf 1499191) (lf 1499191)) (node (lf 7449731119) (lf 891813888269008952) (lf 7449731119) (lf 7449731119)) (lf 3473791)) (node (node (lf 1237127) (lf 105012488142856) (lf 1237127) (lf 1237127)) (node (lf 138551150084252) (lf 747678908983590932) (lf 138551150084252) (lf 138551150084252)) (node (lf 13872528070710259417144) (lf 1098992666073170000) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 79170608988176)) (node (node (lf 270353) (lf 114355585286192) (lf 270353) (lf 270353)) (node (lf 1071971074416623758) (lf 7748434242956652068902) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3219847) (lf 100066027552796))) (node (node (node (lf 9597689991) (lf 837765192095268910) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 666607518621007880) (lf 131403384971431) (lf 131403384971431)) (node (lf 1925315) (lf 114356189265968) (lf 1925315) (lf 1925315)) (lf 3539287)) (node (node (lf 13892968591) (lf 131953610063926) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136309) (lf 9002902895471056437256) (lf 66524279136309) (lf 66524279136309)) (node (lf 111225898279995991730552880) (lf 1098979471933669432) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 13087752250)) (node (node (lf 6107389979) (lf 990868890211549196) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 6936777493816350752788) (lf 1663171) (lf 1663171)) (lf 68727329366109) (lf 9664364560)) (node (node (lf 88859811084653856798556166) (lf 1098983324385181746) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020455122562727954) (lf 1098969576329019430) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3293461) (lf 8855211866882985787432))) (node (node (node (lf 92918464454789) (lf 8855274920576303972398) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288702993) (lf 6936741458422261956616) (lf 3288702993) (lf 3288702993)) (node (lf 6912794663) (lf 7748479285549995622450) (lf 6912794663) (lf 6912794663)) (lf 3244397)) (node (node (lf 114358941237388) (lf 16107044948) (lf 114358941237388) (lf 114358941237388)) (node (lf 103916399648939) (lf 6936741460621285212172) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577880275) (lf 103361341620284) (lf 16577880275) (lf 16577880275)) (lf 6346436645261274316816)) (node (node (lf 51131384569869) (lf 105013293416468) (lf 51131384569869) (lf 51131384569869)) (node (lf 5436399685) (lf 9002857866071852417044) (lf 5436399685) (lf 5436399685)) (lf 1139548161054572732) (lf 1134986279256768528)) (node (node (lf 57727649128487) (lf 891820491177246788) (lf 57727649128487) (lf 57727649128487)) (node (lf 12618104422856248672278) (lf 9002857878166480322602) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3408175) (lf 8855256902879259574312)))) (node (node (node (node (lf 1106053) (lf 9297942734051098345516) (lf 1106053) (lf 1106053)) (node (lf 102816082649227) (lf 111063493050442) (lf 102816082649227) (lf 102816082649227)) (node (lf 68725718556701) (lf 936849882931986480) (lf 68725718556701) (lf 68725718556701)) (lf 3408193)) (node (node (lf 9887652997286160605194) (lf 9298239972726016966702) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 33538930286643) (lf 801715507442368520) (lf 33538930286643) (lf 33538930286643)) (node (lf 16846250187) (lf 8117414170323392626744) (lf 16846250187) (lf 16846250187)) (lf 3539321)) (node (node (lf 10182836931262867980292) (lf 860264503768612872) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8389107765) (lf 9002857861673805905932) (lf 8389107765) (lf 8389107765)) (node (lf 138554908754148) (lf 7748569368537659473990) (lf 138554908754148) (lf 138554908754148)) (lf 95667175669776)) (node (node (lf 221207) (lf 936842187357421610) (lf 221207) (lf 221207)) (node (lf 100949364644900102929465358) (lf 81371109064724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1153058960071049406) (lf 6862972507520915324956))) (node (node (node (lf 9463472261) (lf 11543429164) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 6789032397843495747592) (lf 59927477723149) (lf 59927477723149)) (node (lf 876645) (lf 936856480001851440) (lf 876645) (lf 876645)) (lf 3440975)) (node (node (lf 1171471) (lf 16912449588) (lf 1171471) (lf 1171471)) (node (lf 11437512781245968695318) (lf 7305793433487435923464) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16175194287) (lf 7748569360841078079544) (lf 16175194287) (lf 16175194287)) (lf 878297594512916496)) (node (node (lf 10134659209) (lf 860268902083624972) (lf 10134659209) (lf 10134659209)) (node (lf 4094107697) (lf 6936741465019331723284) (lf 4094107697) (lf 4094107697)) (node (lf 8255332443) (lf 1098993765584797778) (lf 8255332443) (lf 8255332443)) (lf 7600878292670588829712)) (node (node (lf 11611218053) (lf 120952655151152) (lf 11611218053) (lf 11611218053)) (node (lf 5436465169) (lf 828753597881057318) (lf 5436465169) (lf 5436465169)) (lf 3178765) (lf 10469687324))) (node (node (node (lf 11208351879) (lf 95663283404846) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 747672308155727880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7315726437) (lf 1098993765584617520) (lf 7315726437) (lf 7315726437)) (lf 3539291)) (node (node (lf 44531361882121) (lf 1080963974181027894) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639465) (lf 9002956938666584981512) (lf 3825639465) (lf 3825639465)) (node (lf 140753663541456) (lf 882808888305942588) (lf 140753663541456) (lf 140753663541456)) (lf 14631329882)) (node (node (lf 14698127515) (lf 1098983321835044876) (lf 14698127515) (lf 14698127515)) (node (lf 15302435010) (lf 7674674278363839266836) (lf 15302435010) (lf 15302435010)) (lf 114852675792889672658288700) (lf 9664659472)) (node (node (lf 96218610196615) (lf 105015709335608) (lf 96218610196615) (lf 96218610196615)) (node (lf 133055068520594) (lf 882798990016774186) (lf 133055068520594) (lf 133055068520594)) (lf 3490077) (lf 6715398561528040243240))) (node (node (node (lf 1006739467) (lf 11677630510) (lf 1006739467) (lf 1006739467)) (node (lf 62125695639569) (lf 765686710691774472) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577781927) (lf 7674728338052042227762) (lf 16577781927) (lf 16577781927)) (lf 3285391)) (node (node (lf 3422724115) (lf 16107044950) (lf 3422724115) (lf 3422724115)) (node (lf 138001260044443) (lf 846753699786522636) (lf 138001260044443) (lf 138001260044443)) (node (lf 16309182643) (lf 7748524331441874059332) (lf 16309182643) (lf 16309182643)) (lf 756683907872915472)) (node (node (lf 86322065875085) (lf 860280998456541222) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436399625) (lf 8117450179329202356244) (lf 5436399625) (lf 5436399625)) (lf 1007735) (lf 9298239956233342550032)) (node (node (lf 31339370061833) (lf 936856481008582724) (lf 31339370061833) (lf 31339370061833)) (node (lf 67626206978123) (lf 891806191687614506) (lf 67626206978123) (lf 67626206978123)) (lf 3309875) (lf 927833890268758056)))) (node (node (node (node (lf 1204359) (lf 94563637559340) (lf 1204359) (lf 1204359)) (node (lf 1053944578930204810) (lf 114356457824336) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1567320846287667228) (lf 1098979471933243440) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3522881)) (node (node (lf 95117487743115) (lf 1080963973643681844) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325524299827) (lf 7231952413996934955016) (lf 64325524299827) (lf 64325524299827)) (node (lf 13429788193594314408036) (lf 7305793459875714990136) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391869)) (node (node (lf 83418980840616371454885892) (lf 860290892048072712) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399599773) (lf 882782500026875916) (lf 103916399599773) (lf 103916399599773)) (node (lf 8121147447) (lf 945864780378947654) (lf 8121147447) (lf 8121147447)) (lf 8855220860888101011472)) (node (node (lf 1269903) (lf 105015306240048) (lf 1269903) (lf 1269903)) (node (lf 131405666967751) (lf 801731996492890150) (lf 131405666967751) (lf 131405666967751)) (lf 8658034801) (lf 9297942725255005323292))) (node (node (node (lf 10000375941) (lf 8855364991469339918380) (lf 10000375941) (lf 10000375941)) (node (lf 12684992653) (lf 630578721601978376) (lf 12684992653) (lf 12684992653)) (node (lf 1892581) (lf 107759387836464) (lf 1892581) (lf 1892581)) (lf 3293521)) (node (node (lf 9731956875) (lf 1135020364117164084) (lf 9731956875) (lf 9731956875)) (node (lf 100617327796375) (lf 882780300735184904) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040714415) (lf 9002947957855609290808) (lf 16040714415) (lf 16040714415)) (lf 13087506460)) (node (node (lf 1515671) (lf 860280996711710732) (lf 1515671) (lf 1515671)) (node (lf 1441222253529661472) (lf 909808493555744788) (lf 1441222253529661472) (lf 1441222253529661472)) (lf 16980599003) (lf 819734305072136208)) (node (node (lf 15302230184) (lf 7248535600) (lf 15302230184) (lf 15302230184)) (node (lf 16174948559) (lf 882796793409601574) (lf 16174948559) (lf 16174948559)) (lf 3375377) (lf 1134992876326518812))) (node (node (node (lf 13356032135) (lf 7600878309163263246382) (lf 13356032135) (lf 13356032135)) (node (lf 3288719405) (lf 7231871349203642138632) (lf 3288719405) (lf 3288719405)) (node (lf 7315693637) (lf 7248609328) (lf 7315693637) (lf 7315693637)) (lf 3293533)) (node (node (lf 82209907429036952849072140) (lf 138550948364346) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11511308765289750364200) (lf 1098953083654569992) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7852679251) (lf 9002902924058358759484) (lf 7852679251) (lf 7852679251)) (lf 119859854393430)) (node (node (lf 14698111115) (lf 81370236190740) (lf 14698111115) (lf 14698111115)) (node (lf 5839118407) (lf 9002839851673342902292) (lf 5839118407) (lf 5839118407)) (lf 141304224719069) (lf 8043708236831480463376)) (node (node (lf 127005875364007) (lf 882810542942093372) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995624981) (lf 1098971775351783466) (lf 51132995624981) (lf 51132995624981)) (lf 3162407) (lf 783718702192640040))) (node (node (node (lf 5033517067) (lf 11677925422) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 882780298319101960) (lf 63225878470707) (lf 63225878470707)) (node (lf 66528037642281) (lf 891810589734125618) (lf 66528037642281) (lf 66528037642281)) (lf 3482023)) (node (node (lf 10403094675) (lf 14630715482) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150619963546) (lf 76973062094860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68727597867093) (lf 9002902928456405270596) (lf 68727597867093) (lf 68727597867093)) (lf 774698304234946576)) (node (node (lf 121506572230797) (lf 860290894061338662) (lf 121506572230797) (lf 121506572230797)) (node (lf 7046995977) (lf 7748524305053594992660) (lf 7046995977) (lf 7046995977)) (lf 909407) (lf 756690502795198492)) (node (node (lf 12416524455) (lf 107764958167108) (lf 12416524455) (lf 12416524455)) (node (lf 121510733439131) (lf 1098971775352274986) (lf 121510733439131) (lf 121510733439131)) (lf 3522869) (lf 1134999473396285480)))) (node (node (node (node (lf 873778601320824964) (lf 819749695819005996) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 26941055131661) (lf 1098999268176199772) (lf 26941055131661) (lf 26941055131661)) (node (lf 16980353181) (lf 936852081955274800) (lf 16980353181) (lf 16980353181)) (lf 3260741)) (node (node (lf 95118293082253) (lf 1080966172666970164) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864341) (lf 828737105475076104) (lf 64325255864341) (lf 64325255864341)) (node (lf 13429788193594314358828) (lf 882806689014251576) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359103)) (node (node (lf 85771907383428) (lf 891787499385962504) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916332482716) (lf 9002956940865608237068) (lf 103916332482716) (lf 103916332482716)) (node (lf 135805928259766) (lf 108858899759174) (lf 135805928259766) (lf 135805928259766)) (lf 837748699420852240)) (node (node (lf 1564815) (lf 107758515421232) (lf 1564815) (lf 1564815)) (node (lf 113813078204559) (lf 936839987327270950) (lf 113813078204559) (lf 113813078204559)) (lf 2105597) (lf 85767544537116))) (node (node (node (lf 13221666949) (lf 1080958476622889004) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060971) (lf 6936642379230459625480) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925351) (lf 108858631045168) (lf 1925351) (lf 1925351)) (lf 3359063)) (node (node (lf 11745222795) (lf 138546787303476) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651826838) (lf 7748524298456525225992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62129722695761) (lf 990893080071340088) (lf 62129722695761) (lf 62129722695761)) (lf 1080958476085461027)) (node (node (lf 101165137297544) (lf 882782499154460684) (lf 101165137297544) (lf 101165137297544)) (node (lf 614467) (lf 81370840170516) (lf 614467) (lf 614467)) (lf 16846250203) (lf 837748701299949584)) (node (node (lf 1368103) (lf 882810542271004722) (lf 1368103) (lf 1368103)) (node (lf 131955422773392) (lf 9002956955159259398182) (lf 131955422773392) (lf 131955422773392)) (lf 3178773) (lf 6420241649148895789096))) (node (node (node (lf 9731907719) (lf 819750797746552878) (lf 9731907719) (lf 9731907719)) (node (lf 3288719377) (lf 747672311913824264) (lf 3288719377) (lf 3288719377)) (node (lf 1876165) (lf 7674674294856513683506) (lf 1876165) (lf 1876165)) (lf 3228003)) (node (node (lf 114908697059465) (lf 13825409102) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064487979) (lf 6936723446222775697420) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577896691) (lf 9002947960054632546364) (lf 16577896691) (lf 16577896691)) (lf 7600761199080276983824)) (node (node (lf 33537319477261) (lf 882786897200971796) (lf 33537319477261) (lf 33537319477261)) (node (lf 113263053914246) (lf 7674692292762348781588) (lf 113263053914246) (lf 113263053914246)) (lf 1153060609606975708) (lf 79172890951696)) (node (node (lf 1035927981531652230) (lf 990896933999181884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327672045637) (lf 828755797172748330) (lf 64327672045637) (lf 64327672045637)) (lf 3195179) (lf 1080956277062271016))) (node (node (node (lf 13624254603) (lf 927837188803641390) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 945830694041813000) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925227) (lf 945853785262669874) (lf 1925227) (lf 1925227)) (lf 3277173)) (node (node (lf 14161207443) (lf 1080977167783460942) (lf 14161207443) (lf 14161207443)) (node (lf 4094124077) (lf 7231952416195958210572) (lf 4094124077) (lf 4094124077)) (node (lf 112434676557187077582389332) (lf 945863680867319876) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 774698306382430224)) (node (node (lf 121508719730829) (lf 990883183862710310) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175328513094792527882) (lf 936830093333495828) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 2105583) (lf 8855193845887406506012)) (node (node (lf 1400875) (lf 1098986074036666436) (lf 1400875) (lf 1400875)) (node (lf 1126020867820241098) (lf 936846584397054000) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3522871) (lf 6715398563727063498796))))) (node (node (node (node (node (lf 155655) (lf 783720898934194220) (lf 155655) (lf 155655)) (node (lf 96218878664843) (lf 108858899685446) (lf 96218878664843) (lf 96218878664843)) (node (lf 1810525) (lf 846777889042399280) (lf 1810525) (lf 1810525)) (lf 3522875)) (node (node (lf 13624500363) (lf 95665565384750) (lf 13624500363) (lf 13624500363)) (node (lf 133053122240658) (lf 7231925392399170682888) (lf 133053122240658) (lf 133053122240658)) (node (lf 7181262891) (lf 7453331383668640809016) (lf 7181262891) (lf 7181262891)) (lf 3424633)) (node (node (lf 1220629) (lf 131949449314390) (lf 1220629) (lf 1220629)) (node (lf 68723570860061) (lf 7305757406889440149516) (lf 68723570860061) (lf 68723570860061)) (node (lf 138554908754148) (lf 1098986069003403332) (lf 138554908754148) (lf 138554908754148)) (lf 783705503489703952)) (node (node (lf 990895282651824268) (lf 860285396771553322) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1053962173196812426) (lf 9002956945263654748180) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023663) (lf 94568469331996))) (node (node (node (lf 1409392645) (lf 8855274919476792344620) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350157) (lf 134153237332076) (lf 33538393350157) (lf 33538393350157)) (node (lf 2105565) (lf 1098981670956531760) (lf 2105565) (lf 2105565)) (lf 3195211)) (node (node (lf 774704907479523466) (lf 14630469684) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339772796967) (lf 846751503716155400) (lf 31339772796967) (lf 31339772796967)) (node (lf 16175194347) (lf 891813888537444408) (lf 16175194347) (lf 16175194347)) (lf 3506559)) (node (node (lf 1499287) (lf 74774039224328) (lf 1499287) (lf 1499287)) (node (lf 1564859) (lf 747678909252026388) (lf 1564859) (lf 1564859)) (node (lf 2056315) (lf 1098992666073202768) (lf 2056315) (lf 2056315)) (lf 1080943082922737680)) (node (node (lf 319523) (lf 115461539381296) (lf 319523) (lf 319523)) (node (lf 1071970524325265550) (lf 801732000116785190) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3285391) (lf 102265050841116))) (node (node (node (lf 10134560903) (lf 11677368366) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 666607518889443336) (lf 131403384971407) (lf 131403384971407)) (node (lf 1990851) (lf 1098992666072973360) (lf 1990851) (lf 1990851)) (lf 3359067)) (node (node (lf 7600842263877932630150) (lf 12214796342) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655849) (lf 936823496263729160) (lf 3825655849) (lf 3825655849)) (node (lf 140753663541456) (lf 7305793462074738245692) (lf 140753663541456) (lf 140753663541456)) (lf 13826023502)) (node (node (lf 10537361555) (lf 105012756545548) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 7674647256766074994708) (lf 1728707) (lf 1728707)) (lf 68727329366077) (lf 9664380944)) (node (node (lf 88859811120682653817520134) (lf 860290895269298232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102158438020456222074355730) (lf 801734195516145706) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3326229) (lf 774711502937882664))) (node (node (node (lf 11342520453) (lf 837765196256067630) (lf 11342520453) (lf 11342520453)) (node (lf 7583703085) (lf 7231889363602151653384) (lf 7583703085) (lf 7583703085)) (node (lf 16040911047) (lf 846774593728774194) (lf 16040911047) (lf 16040911047)) (lf 3260781)) (node (node (lf 114358941237384) (lf 983124) (lf 114358941237384) (lf 114358941237384)) (node (lf 103916399648923) (lf 765688909715030028) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577880243) (lf 1098981670956892220) (lf 16577880243) (lf 16577880243)) (lf 6420223621556246741008)) (node (node (lf 85835946946058649289785356) (lf 81370840555540) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7047012421) (lf 7305793440084505690132) (lf 7047012421) (lf 7047012421)) (lf 1153060609204125884) (lf 981863891657768976)) (node (node (lf 31338833174537) (lf 891820484734795844) (lf 31338833174537) (lf 31338833174537)) (node (lf 12618104422856248573974) (lf 7305793452179133595690) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3457327) (lf 11274977320)))) (node (node (node (node (lf 1138821) (lf 819749693805723692) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 111057922941002) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1567320846287716436) (lf 990893079265738800) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3440961)) (node (node (lf 9887652997285959254020) (lf 1135002771931463726) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579221) (lf 801715507710803976) (lf 31339638579221) (lf 31339638579221)) (node (lf 16846250155) (lf 846777891995222072) (lf 16846250155) (lf 16846250155)) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 630578720997998600) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4094009373) (lf 7305793435686459179020) (lf 4094009373) (lf 4094009373)) (node (lf 16913440996) (lf 936857581124190278) (lf 16913440996) (lf 16913440996)) (lf 7600842263873569800208)) (node (node (lf 188431) (lf 945860936517435434) (lf 188431) (lf 188431)) (node (lf 100949364644900102929432590) (lf 1098959680724336660) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8658067577) (lf 95667980976156))) (node (node (node (lf 10000343173) (lf 131952938975276) (lf 10000343173) (lf 10000343173)) (node (lf 12684992683) (lf 6936606350433440595976) (lf 12684992683) (lf 12684992683)) (node (lf 876647) (lf 945863679390810160) (lf 876647) (lf 876647)) (lf 3490127)) (node (node (lf 3154255887) (lf 113255335444532) (lf 3154255887) (lf 3154255887)) (node (lf 11437512781245968597014) (lf 7674728314962298044424) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16040943791) (lf 8117504242315940200504) (lf 16040943791) (lf 16040943791)) (lf 107212047810576)) (node (node (lf 12416376981) (lf 666609717040283660) (lf 12416376981) (lf 12416376981)) (node (lf 1441184869865881632) (lf 828743699055116308) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 8255135803) (lf 1098999263142936668) (lf 8255135803) (lf 8255135803)) (lf 819734302656217104)) (node (node (lf 15369347241) (lf 12818645040) (lf 15369347241) (lf 15369347241)) (node (lf 62127843434513) (lf 828753598149492774) (lf 62127843434513) (lf 62127843434513)) (lf 3244301) (lf 131951865233436))) (node (node (node (lf 13355835527) (lf 1080959575597154350) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 6567788562548890320904) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852597349) (lf 120953259130928) (lf 7852597349) (lf 7852597349)) (lf 3178845)) (node (node (lf 44533509398541) (lf 12482936890) (lf 44533509398541) (lf 44533509398541)) (node (lf 8120639541) (lf 990866691792273416) (lf 8120639541) (lf 8120639541)) (node (lf 140753663541456) (lf 9002893916859104002108) (lf 140753663541456) (lf 140753663541456)) (lf 16107724912)) (node (node (lf 12550627475) (lf 860278798225293332) (lf 12550627475) (lf 12550627475)) (node (lf 125357547602052) (lf 7748461254658811691028) (lf 125357547602052) (lf 125357547602052)) (lf 139105067245789) (lf 138548129792016)) (node (node (lf 127005338443943) (lf 105015709368376) (lf 127005338443943) (lf 127005338443943)) (node (lf 1089990970752647314) (lf 990885382684278826) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3522845) (lf 95668786282536))) (node (node (node (lf 1812045835) (lf 11677646894) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 801715503818473480) (lf 7583703057) (lf 7583703057)) (node (lf 15503777959) (lf 882803390479368242) (lf 15503777959) (lf 15503777959)) (lf 3375473)) (node (node (lf 5570207763) (lf 983126) (lf 5570207763) (lf 5570207763)) (node (lf 7010609527555859234970) (lf 882782497342357516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224480056519836713138) (lf 8117459212916736180292) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 8855193839290336739344)) (node (node (lf 103914386186389) (lf 105014500917286) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047012361) (lf 882786897804951572) (lf 7047012361) (lf 7047012361)) (lf 1007727) (lf 1134986279257047056)) (node (node (lf 57728186064937) (lf 945863686705791044) (lf 57728186064937) (lf 57728186064937)) (node (lf 104576584825608357357961242) (lf 936842188229836842) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3391797) (lf 92364748783656)))) (node (node (node (node (lf 1204363) (lf 1080958476085526572) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422538) (lf 115455969452114) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 16980353243) (lf 882808885621522480) (lf 16980353243) (lf 16980353243)) (lf 3547567)) (node (node (lf 95118293049483) (lf 1135007169977434164) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412501) (lf 7305739390291907379208) (lf 64324987412501) (lf 64324987412501)) (node (lf 13429734148749317144620) (lf 7674728341350577111096) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3416479)) (node (node (lf 10182981059645553156100) (lf 882810539452432392) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 139100906021037) (lf 9002893890470824935436) (lf 139100906021037) (lf 139100906021037)) (node (lf 7986667575) (lf 9002956972751445442630) (lf 7986667575) (lf 7986667575)) (lf 783705508053106704)) (node (node (lf 1564827) (lf 105015708942384) (lf 1564827) (lf 1564827)) (node (lf 114912858267791) (lf 828753594659766310) (lf 114912858267791) (lf 114912858267791)) (lf 1056889) (lf 837755296490618908))) (node (node (node (lf 1155205) (lf 1080958476085788716) (lf 1155205) (lf 1155205)) (node (lf 103365704237196) (lf 630578721870413832) (lf 103365704237196) (lf 103365704237196)) (node (lf 1925349) (lf 1098986069003108400) (lf 1925349) (lf 1925349)) (lf 3162451)) (node (node (lf 9731956871) (lf 131948912214068) (lf 9731956871) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 882780301003620360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855513644349823500462) (lf 8117513249515194957880) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 13087604776)) (node (node (lf 1220745) (lf 105012756086796) (lf 1220745) (lf 1220745)) (node (lf 1441222253261226016) (lf 936830091722620948) (lf 1441222253261226016) (lf 1441222253261226016)) (lf 16980598971) (lf 9297978747454954586128)) (node (node (lf 125355869667460) (lf 134153237332016) (lf 125355869667460) (lf 125355869667460)) (node (lf 14027448465) (lf 891803992664358950) (lf 14027448465) (lf 14027448465)) (lf 3408145) (lf 1080949679992782876))) (node (node (node (lf 7305658333200028598407) (lf 819750795330633774) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288719401) (lf 7453232278088559411208) (lf 3288719401) (lf 3288719401)) (node (lf 7852564549) (lf 134148204068912) (lf 7852564549) (lf 7852564549)) (lf 3318163)) (node (node (lf 82209907429036952849072136) (lf 13825114190) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 1098953083654602760) (lf 12416639145) (lf 12416639145)) (node (lf 7852679219) (lf 9002920938456868274236) (lf 7852679219) (lf 7852679219)) (lf 702640710196887568)) (node (node (lf 14698373275) (lf 860288693830090772) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 7231970434992514236436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 141304224719037) (lf 9298086833846011674640)) (node (node (lf 819750800968704134) (lf 882808887433527356) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 64327135158341) (lf 7748434245155675324458) (lf 64327135158341) (lf 64327135158341)) (lf 3211559) (lf 819747494782468136))) (node (node (node (lf 9597722763) (lf 138550143057966) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 891787497708060680) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7584161833) (lf 9002902918560800620594) (lf 7584161833) (lf 7584161833)) (lf 3506545)) (node (node (lf 12013707411) (lf 16107110512) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 1098955282677366796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68727597867061) (lf 936856481612562500) (lf 68727597867061) (lf 68727597867061)) (lf 6715389541134645952528)) (node (node (lf 103914386137229) (lf 882810541465698342) (lf 103914386137229) (lf 103914386137229)) (node (lf 7047094281) (lf 8117459186528457113620) (lf 7047094281) (lf 7047094281)) (lf 14093889000144529899614) (lf 6715371533333206204444)) (node (node (lf 11342766217) (lf 107759119622212) (lf 11342766217) (lf 11342766217)) (node (lf 121510733373595) (lf 828760191729549360) (lf 121510733373595) (lf 121510733373595)) (lf 3359031) (lf 1080956277599633448)))) (node (node (node (node (lf 1089541) (lf 8855256905078282829868) (lf 1089541) (lf 1089541)) (node (lf 59926672416811) (lf 12818677864) (lf 59926672416811) (lf 59926672416811)) (node (lf 778331) (lf 945859281344233520) (lf 778331) (lf 778331)) (lf 3293509)) (node (node (lf 95118293049477) (lf 1135009369000722484) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325524299797) (lf 9002839845076273135624) (lf 64325524299797) (lf 64325524299797)) (node (lf 1957999) (lf 882806689282687032) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 5838921751) (lf 990866691188293640) (lf 5838921751) (lf 5838921751)) (node (lf 138551150198956) (lf 76973062553612) (lf 138551150198956) (lf 138551150198956)) (node (lf 66528306077753) (lf 1098987168515031110) (lf 66528306077753) (lf 66528306077753)) (lf 9664102416)) (node (node (lf 104463940632718) (lf 108864469516336) (lf 104463940632718) (lf 104463940632718)) (node (lf 1071971074416656582) (lf 945847186716229670) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2105585) (lf 85767678754844))) (node (node (node (lf 1613957) (lf 9298239971626505338924) (lf 1613957) (lf 1613957)) (node (lf 61026049810471) (lf 7231790284410349322248) (lf 61026049810471) (lf 61026049810471)) (node (lf 1990887) (lf 1098987168514752560) (lf 1990887) (lf 1990887)) (lf 3408215)) (node (node (lf 13892706443) (lf 1135039055815114804) (lf 13892706443) (lf 13892706443)) (node (lf 9076653868811560468630) (lf 8117459179931387346952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62129722695729) (lf 9003002001051137835064) (lf 62129722695729) (lf 62129722695729)) (lf 1080958476085649452)) (node (node (lf 1269787) (lf 891789698409218060) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 81371108605972) (lf 680003) (lf 680003)) (lf 16846119099) (lf 837748703581650960)) (node (node (lf 56628003282983) (lf 936846585403932722) (lf 56628003282983) (lf 56628003282983)) (node (lf 1728595) (lf 990883184466690086) (lf 1728595) (lf 1728595)) (lf 3195157) (lf 774711498374479912))) (node (node (node (lf 92918464454791) (lf 9297978763947629002798) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703087) (lf 747672312182259720) (lf 7583703087) (lf 7583703087)) (node (lf 1892455) (lf 7748461271151486107698) (lf 1892455) (lf 1892455)) (lf 3211625)) (node (node (lf 114908697043081) (lf 138552290541646) (lf 114908697043081) (lf 114908697043081)) (node (lf 11584825526706189451290) (lf 747674510937079820) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16846332147) (lf 9002956967253887303740) (lf 16846332147) (lf 16846332147)) (lf 702640712478588944)) (node (node (lf 33537050976269) (lf 936830092729516052) (lf 33537050976269) (lf 33537050976269)) (node (lf 1035941177349128326) (lf 7748479269057321205780) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153060609606975676) (lf 1134986279256752144)) (node (node (lf 1384489) (lf 105015977771068) (lf 1384489) (lf 1384489)) (node (lf 51132995510293) (lf 7231970447087142141994) (lf 51132995510293) (lf 51132995510293)) (lf 3244331) (lf 1134999473396023336))) (node (node (node (lf 11476787339) (lf 9298086850338686091310) (lf 11476787339) (lf 11476787339)) (node (lf 133602945163411) (lf 990866690986606600) (lf 133602945163411) (lf 133602945163411)) (node (lf 7449976939) (lf 97863783481394) (lf 7449976939) (lf 7449976939)) (lf 3309941)) (node (node (lf 12013756563) (lf 1080977168320561230) (lf 12013756563) (lf 12013756563)) (node (lf 4094124061) (lf 7305739392490930634764) (lf 4094124061) (lf 4094124061)) (node (lf 112434676557187077582389300) (lf 9002956971651933814852) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 774698306516647952)) (node (node (lf 846763051944411276) (lf 105014501376038) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12175328519691862294538) (lf 936830093601931284) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 2105535) (lf 756690507358601244)) (node (node (lf 32438747504683) (lf 1098986069003329604) (lf 32438747504683) (lf 32438747504683)) (node (lf 990912328639266970) (lf 945853783786012720) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211577) (lf 6862972516317008347180))))))
set_option maxRecDepth 524288 in
private def p20638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3612101c1a9040508060d4820086af06946a941c7834e071a0e1c1a7038507160d381c48393069c0e44279867a0df20d5c1ab04f10d2e19c834a86770cec1ab43c3867e0f0a1e3c33f078d0e36211838c8c2b185c30a46078c2e181a2fec6170bf917d630b85f48b77185c2dd41918cb206422e6c6590b9918be32c862e8c13196432545b98cb216e2090c609024116ce30485b28cab195c32a46358cae18d22d8c6570b6119ce33a86728bcf19d42f345f18d1217c2320c6890c8119f634b86948c931a5c32446038d2e180a2f7c6970bdd174634f85d08c8f1a7c323463d8d3e18f2315c69f0c55180634f86008bef1a7c2fb466d8cda19f2329c66d0ca5194634086508b5f1a042d746338d2218ca2ffc6910bfd172634785c880171a3c00546378d1e18da2bbc6a50aed1a7635485768cbb1a842bb465b8d4e15da2e9c6a30aed174634e85768867197421945c98cb610ca0c8c5d3032116862e8819082431724090400b8b42002a1f7c41f07dd0f9621083e487cf10841f3438f88460e3a1bdc33d06f50dfe19e837e86f30cf41bc43c5867e0f126ecc1f71bb10d461a083509ba30c9c6e84ddb868e376a6ddc4871b7536661a28d989b230d146c84d6f867235ba706c04b1b0536561a28d94893b0cac24e4d578072357a20dc41b1aad382e01e834e849b0cac12642538656094a1a6c34106990e261a2838887070d141c14381868a0e0215cc32905710af619482bc857f0ca415f43c9868e0f2217bc32705ed0bc619382f085df0c9c17743cb868e0f2a1b0c34306c10ade19482b685770ca415d435f86860d7a1adc34306b50d761a1835c870b0d141c24387868a0e1a1e7c347079d351e1a28d469c13116c6ce4e07807a18a2026c0e7009a0762127c1d703b611a41274e0582de067a701c43f0a0d190e32c86428bf71a242fd4e01895a13226ffc14b02fd187e30f867e9bfb171433f42498b1a09240cf4dfb818202f400e4df9967630840af8af0879b0d1c1e64dd98062376421a81b69bef0f6c67d4df582aa02d40cf45cf8c2e173a6f9c1450a5e0f041f7435180660d426f8c4a9094e11226f7c329024e0ada343c6890d0d37b65538a3502be29126d6c45d1b5937ae5c58d0307b234aa6f4c57b0b0215721e6c4ed0799379e0a4809702fd37962cd855e9bc730dc5a083d918990f3608183cc85e70c9c1794de1832604f26efc13d1bbb064c0c14ddb81f20f3a6ecc04903b5375e23684690b19375610282f084ef06ac13b4dd3868e03e41e64dd18a6e0bca6e7c3470799197e09382bc8bc7131432f85e285eb0c9c17a4dcd864e14dc17a4185829606126e5c491010e0852128c32b04a12c2e22d81ba95cb372c5738ae5043e2c2a573cd3304362b9a6e5cae115da088c57a4dc9849a371e25984af089137160d480710405176e11285da95bf07c40f18ade9b87297c54181e515a537062c8854c9b7f2e6c0f58c329b7b00a46db4dbb835201d41014db9846a36c26dbc4550695176e22a8485067206a403880290406176c1a5461f8cae187a6dac45d007e06e22e2c6570b8936ce01b81b29b6300dc0dd4daf8ab614222e3c6090b8d36b601f81b695932b2456883d71565150621e843f0a8136ae21b84390a8135462378d509b53042c0b44da78946098405782409b4b02e40724da38b260cca2b3c09d012e159c026801c9b0b01c46c24da188a6151c24d4d9f80ea08022f5c68f0bd5367601d81b881c702ec07143638686013c062836284ff0074094827f0575366e01b81b69b3301f41c145cb8d2e172a6cbc5330a621122055c0b901cd029e053800f0155365603e83849b2714d420d85629ad303146b44d9180fa0e1a6c7c52f028a0b826c6c4ed02060a1a6c5c4dd0a1536062198d810935362625684cc9b0f151424d4d85804203340454d83887610d41af4d818cc61a3c32d4d7f8a8a0f842814d7d8906125a6bdc485044a125a6bcc547085935de174819e9aeb037c0524d738c36199634086649ae3151c28145db9ae2176a312c6251ae31a3c30c4d6f88ae00ac1f1834a8b870f6c07781148b6f035c34a86970b6d134633685c2893b12b412840f5868a03d224cc05103b510b624e842d093104be097819e8997132c2be84d09adb120c24d40f58922021c1c240f381ea03cc0cf4d6b8bd61a3c33d4d69896a0e8a69cc32b049d176625a83a68acf05b404b819f01e617622b2c5650af2159a2ecc0a3003a05b469c45ab8b5617626b1cd630bb519be2bb84c50d3a197e34f866e8c471a3c31245a38b46188a314c3410c5118ee34785da8b4f169c31d45a58b4a197a1a7c34108ba0d3a2d4c5a90bc1359e24d8d658c4a358e34786628baf1a442eb4d6188ba3412314c45906a1092e195824a8b5316a431445d58d1e17526afc341069d177e34085de9abb03e408e4d5b81320602094c12b025200726acc125024600726abc5351aab05342004d53815e097406b4d5180aa076a6a7c6010d3e1a4a287c0f7050d017e02f80650039142628784390a11353626184c11981352e27182869a93064c0c24d47829205341c34d45887e09f40ee4d438d9a0f043654d4181ee007422382888e1709bc3854d3f9a7e130425e8c229a7f30942618ce49a7b1b0412f86ce9a77013469cc051033d34de12f826f0e2d34d601a811c9a6708b4114822315c1) (ReplayFast.packedGroup 6 0x25dc4b68971005200ac75e8931129e05dc18e46e18b1615fc195897f0dc23acc4c046e186520c9c3708e7b12e225fc2c5857f0656260426484bf113a213c12a88171d6e3b1c11882351d4d3ade3eb806903f51b8633487d7129e008c03489108cd30c9c2c5857f0cd2253c4c086e112ea3afc4b78ec9045225fc2648eb7097e205c44e809d05fe1e8275bc96f0cd2253c37089751d7e26042c5857f065625fc759c4c91d651b863348ec50dc21614193857f046a36e418e845b02fa1572370c96f1302253c3eb858b033a15fc498822b1d923adc4b981f9122203844bf84c9019612fc380831b0dc13b264b789810b1615fc1958ec912fe132425f8ecb84ba213a764c96f13021f5c2c5857f1d9225fc26484bf1d553b26763819b02793b1e498896f13021f5c2c5819d0afe07e448880e112fe132406584bf0e4d1b86498896f1302253c3eb858b033a15fc75b897303f22444070897f0992032c25f86e102161d6a762c981064e0c8418f8159043208bc11a896d12de24c42428eb90b6619ac4bf8ec3889a3b0625f84969d6f0c9c194828f053a3ada75fc32706520a7c1498eb7930625c44bdc4e3050919a64c0897b1d6e260c19483271cf625c42c2857f0cd225d42af82950a8e1e8c75dc2ff113d19a675b898308a625ec19483271cf625c4190831d0a86086475d823512da25bc498848500e2126c33186690c7616c4100825d011525ee75b8329064e39ec4b8803b0b0a15fc195897b037610dc108898112da3af40bd855d063d25ee4c08329064e39ec4b88eb71d7625b43eb81af043205644c184851d7a36e40bd893112f601c433a8e4f011d3af64c18585064e15fc4ba855f052a151c16e889e9d77260c2c2858b0afe0cac117896f1302157c4ba82950a8e214412f84c9117d3ae6038808e9d6f381c4bb813712220dd44bf4eb582f234d2759c4bf109e09743934eb180f6083a13ac2750b913ab623988aa9d5701a43934ea988b20d42314c02f0c513a962a1815906411f5e755832906561f5c7524ea792ea0b744b64ea59d3e25c46da89771d56260c752894f1d6200ac1f18ea709ae17b613b85ed0b8a044a753ce9f052e25c2752c983064e0ca473d8ead12e20a4475347d79d521f5c75288429d630c9c19480eb01da0a0c4b84eaf89c2376a755ceab065222ac16c82c912e53ab64c1832912fe22ac16c851f12e53aae74f89711d52260c14b8291129e04e44b94ea99d3e25c41948e09129e0a3c753c2d912e53a9612b896e9d4700c4750c45b03713a7e1938329050a0a0c21c801103713a76194832b03af01240eb4da3861a368a74dc52b0ba13936180811f0a2e09cc16182ad1b4617dc30540d58b32069413780d489d713ac7264e998a2a09cc16282aa9d2f0b3c27b8cb49cd300746fd8e689aaf11646ab41cf9a72094410481cf08913a5628985209d2715ec2c384c89d23055c29f84009d1f02d405b801c9d1b05240a38e8b80c6017400e4dcd862e3732302c5fb0c091976301865c9d1330f41b48c329d0f01ec0544e858a26148a07ec10101fa067a249c49310613a0e193814b033d3a060a582f4856b351415a43a5896a03141d24e6d823e39b270fc2fd03fe387a73fc3a9099539f616187349b53138c2854185883a06120a1c143081636a272bc14b1cad071e02081c69ce312d47384d8f84e6363a73cc11f1cf139ee07b82829cf3108428b8273055a17f434e4e77816202bc43e4e759bf60942739c347068a0ffa738c0c504a139be0ff8da70bca0b8a736c517055938e627d810b171518b671c862c9cd705440cf416b8b9e05aa2f2c6030bc939a61038d3887df050c1f74e67840a35fe0628d7e9ccb16cc3104e638b0a158a730c19501cd00ce019834e9cbf02d40724e5d88b606d272dc33502d617362e686129c37167470d4d898b36362234dc5830d353966024801c9caf08146e64e3f828238fa72ac1470292007271fc3071c7d0ad615a82868b7711dc02d85ba9ca715ec2c085629ca3126c727c5b30cd53936273858c9c9700ec0dd4e498052023a723c535082e158a722c3130b260cd2721c03b027939062c182f49c7f14ac1714e3d8b3e10aa71dc11b0232007271cc64107cd38de05c8e24807300e41a744af8496094425782149c6b01a47128e33833204f2718c129057938be059838e9c5b14fc2024e2b8136025400e4e2986aa389e28b811f07cd389603480e09c47049c15d4e2181620e3c1b784c49c23097405780d48a7700d405140d5866a384406a42818a76053c14082f68d37081469c45cf8b9e1a6a70fc1450a5e0b8a70ec04903b1386e20e842a9c3305342014e1788de0d8270ac1570a7e100a709c1a30b320cd2708c5b90c25383e05c8d389be700c40dc4dd5817236126e4c673098936de099819e9b3f011c0354d87828614a41e083ee9b0b12b469c4d7f896a34e26a9c0b900d52b9e11a8db28b77035c2dd84c48cf3169c30e4047808a011c0cf45bb8b7619e2354c0b101ad1a9e01881b28d4b0f5c59946a394562a0c1128a628d432bcc62a822517a11a7e05e824a8d2f12b41264695820613b41444691801a005408e4567806a159a124c32b049109fe194827e8cbf0ca432f468f86563722344c22715cd1a062298d7e8ceb114c6c34659883e37ca32bc32b1ba9192e19c8db68c2f121c6cf437d844a)) (q (ReplayFast.packedGroup 6 0xad602882b49c2306947084e39881a38e278cc0ff1e313c76014834a9adb11546b64989889a26226c3c40b1b0d0806112820083a304ac0e841c783d6071a6e2c1271b89395e18b8e569c8b068c7224dbd867236f230bc1a90c2d3c6e18f832502960bda100c071090a08020bdc03b02f60472692c0f30239343e28a82ac99ef01ec03b8d3899e3014c1ae4ceb83260602560c46706bd2aee027819e83a3074415e4aaf816e067a556c3dd07c62e221b6caad155e2b041b7836c955f2ab455d8aaf06d62ad2556caad158233ac1b64aad95762ab2675cac106ee33aa1b6c36d19ed2b061b98ac0958f2b1c1b383651a492b1e68f83711a212b061ba83691a1d0db61bb836d19e12aee5608ac706ce2aea560c37106ca2b0278cc1971e2f13ac1444e218176067a6adc1931ab518e6328863881af128405886130c2216e431786731c42035a6adc1811ab6024c6ac43f7810a0fdc1c34f1580f60852789c57d0b0615726facdf51cd63a2a788ce3500d202640498f0f9ab204f213bc4d704ed289e0fb806a94470fac5118a269b9b08146e64f0d887206e2785c45b0a153c2607b811c9e0f0a747594f0583ee3a8a781c07b0425273e1e889ce92ef06a422689769e030a1c17b4d8184420594047443380520ce42428225035210cc2e48d810b5e186475c840d1b793bfe27c89049dfb18842d989829d8312147604efb869639940474ef988c601040f581c49def03dc1444ef588b63bce01881ba9de33ae4732864a9ddf18943254eed846a3b82764c2251d913bae22183ce8d871b0c3104ee9920a097c4414ee781ee0bdc1904ee589c60a22771c6870a493b8622d8db09bfb37f42814edf80762c2a76ec31b0ac51976297865d1b1d37266e486109db308ec0e24ed181f20f2a089c28f02253afe025835c9d4f14fc0ab82f49d3f120c72dc4551da1385e02a8e169b8b0b5c15e4d7181fa373a6b3c2db0429289e0398ebe944710c41e249db85ca08524e9c53507f9273e1f588e2938f12441c349a780e6022a4c7c135033d262624184bd092d17162a2840e8b870a7c6b8815f0cfe17142e14975890a08946e249518562076a0e3c463038d253615882869293004c1c2427980e6120c6b38278830b0c640c249398416054c1774937912e148a49ac017014924b60d18e5a846708cc370492981da0432492c00903552436242849a912f185434641c18c52069c2c2857f06520cac27885470abe21446c081c1112d227e2cb8336913b0a5c22b802b113a18841a5489d81da1b0e2e381128a0f10dc28345ed80ae007227fc32706523b3c1428e9f087213fc753894d1b72278c4db832d13a607e44948375144513fe193832905060a1421c84430656005c10b84d301d624947678ecd144e18a4486892d09fe36e449d8935126e08ec2f644ff9d9a3b3c4928329064e0a1421c844306560a0c00b8217121a24b426980eb144e22742c2857f0abe13fc4c5898f113e262227fc29d0c52121427f854713aa17b411d89988bdb0f8c015829d06520cac2f6884289ff18a40d383290656214444b86c303820b242e4867b09fd24b631485850afe0cac49689511b72157c4ac895305362522486c32706520a0c142843908860cac00b8217124a3b3c76686290b0a162c2bf890d125a25446dc855f12b2254c4b284c90a8e08ec25f888c921b0c9c1948283050a10e4221832b002e085c0758e9f124a3b3c513889d0c5216142bf890d1276262c6dc855f13aa24e44cd49498a8e08ec428490d8c5216142bf832b121a36e42af8949134e276c4c7893984760a7c2a38850921b24e40fc890d06ea251a4a4c5850afe157c44f89c703f2245648a837513bd227e1f1802b064e0a7c2a38d71113e19fc17f8974924b27e44a489251db2273a76dc2310dc13b661938329050a10e46dc89e1065a26ca492ce9f03f224941ba8a1e944f289c22b845313f1289e19383291d4e11544bd8a269daf121424b4ed580260292769c011002e028a768c34b1ae6125a767c327065225ea6b8c3db09aa35c2753c2711d4d3b3619383291cf5140628f85009d93121433a4ebf87d60dfa4cfc367133d27964f28025004224ea4f2c917005224324c0c5e10b623ae24a7c4e11b9d24862218216923701c4039898b130227a2314c6690c52248475f894f123627941b789169237253c75f891a9d8f10d46d84ec58dea09743fd491b86ce0dd448d4e439c8606ea501c00d037524864fa894f14063afc1b489209d7f07dc74e4ebd84ba1ef275bc2c711953ace28f88aa8a0f110c2834eb186520b62753c327065227f44bd89bc930701c40454981864e0cac4bfc491010e085a4bbc4850b9125d62e2811492e71c3412f874a92e310f41c2496f8c860f9a4b6c4db0b91253e194832b08de01540ee49318026028a243c04b06c101d603a848706fd116622c834c92231384282489d864e0ca43ebc10309da0a2a1dcc3b901cd1b86193832b1d6119a601f834e8bdb0b2433442cb89ae03b42f682cb0cd3044c6fe85008c530c9c19487d70cd225bc370889d126200840148027122225dc4a781f91cf625cc4b882910c52260a44ec89d043225bc370866900020c9c1948231046a26044b68975090a3afc4a78e7b12e20b74101863b12fe198c761489d8cd2007c1938329065606ec21b843908b6117410882851302) (q (ReplayFast.packedGroup 6 0x2ec4547c19901c1291e1b7837519e50ac638282b08ee302ac25b80bb01cd0ac641e843508b60ac40fc881708ba1dc43f2c4f9106d0ac640b8f270f8a06cc0f281f1001a00c456b8a5f0562291a382c05f0fca1c145478bc3806201a40d94a8f8e0a2a3c6308bc2951f116c21c803715ce07ec2398a8e8493160c2be8248951f160c2be825f101609260e58245049215740be831d151e02a25e1c4730f8f09ac3e3470588b615f426185830e062f0c3828cc3884a1572382c7030e0a09bc37a82cf09ee3312381c26f0e052f0e659851f1a4d2a3e00b80791e01092612285830afa161c18f832502962a3c12447e597861f940488c619c6e31823f2c05f178606c40fa87e51722318612f847310152e4621d8437164e02e478a807b015205dc0be8d5b1d051f965e181f908b61f945c8826f0dea13dc3814b9188b611743b84a8f9e760bda420c25f04de1bca3f2c5830afa1c143e4c55d02fa029a382c26f0e091f060f88dc28ee334241ba8ad685630a5c4a88a8e80bf0ac43b887e500be087c114822b086e323c5848be300f6084c122826704ca39646d9405f85621dc43f2805e8927072c6e2405f8afa160c22d855f00be20fc41e87c108b62e4202fc45b0876160c24988410f920cb412f826f10323cbc661880d0e0a0c2c14f82950f122d4c6308e8101ee0914106805f03f5210622d84930f83151c1968cc28927323c2498841059e2062249c45b09261f0440947e588b61f925fac39301e92ec621b84350b163cfc0708e21017212da048c26f0df1023628a852480030244000808c8f9309ac3e4483384de09ac37247e59e4206c43f28229043e2f8c1158f2316111f962c1857d0abe20cc79288331e4206c40fc8bf51e5e097c13787e517621c125facf2103f220cc0d88f2f04be09bc5fa87e4906720cc673881309f620aa791c4371e7a3c52790ceb3045608a46d98b089d6720bc5e1c26b0f852bee5e181e315a91dc61588ce508b61dc41968cc08ee30ac46728afb0ee13aae3438670964f02e41254afb8b0615f42af8d31164e07e40d881f50872162c2c18f251e5e097c13787e515f6091c5fa881906160a7c14a8789171a31fc0a5850f0566067a5fac30d0dea2ec679e8f4095f70bd40ca824a8fcb1fec186880c8ee3160c2be855f0562339459382b119ca160c2be855f1e4e34c45c6829f102e09ac79b42b188b61dc41588f2b0b0615f42af821f045212fc22e87e515f6099412a8bf5176239660fd8ca79d560b3c034876a976307dc1228bb097eb222c44687c1109d2ec6532837517bd2bee22e87e5043e08a411584bf086e324c6428afb17b601ec109824503f609945fa8c6717621db2633c4f711ed2fd63938bb181be0dc464447e58b0e087c11484bf176207bc3fb82c90a3e1f945f281271e420af25d8c21f045212fc5ed8f21175607943f44baf8e0209744044b91902e1f0627b82cf19251dc622d8771056215f42c1855f164e1f02410cbf505363aca3e0c587087610e42c18ce91922147c0f787c1036222ac148829d18ce2d8c07b8ef7050e074400e815305ea0834133825511151f0613387f68ee30ac42c3845d08b61dc44108f2509862ec43e081fb1e520cb464f8367194d1f062be85830abe3cbc12f87c1061a39623e0c58310321fec18982451d021e0a3b8c57d08b6160c2af8b910f821dc45d787c508e61f1a72cc30b101a1e241228e8097630cb4659482199d2324428f883d1156097c161880b1042072c32f4baf83ca07bc5d7477188b615f45c885830abe10ec79082f502a6053c3b881ef03e22a740188e588f833c8c13587c906021f025c8cce91922147c0f787c685630ac45c88f2b08ba07e40d88bb1045208ac79e8f309763087c114822b086e2ec47988f1506ea29925d8cbdf1e2a2c125c8cbb1056211740fc81b117223cf479682271e892e460fc845d086e2e44113821b1e863c547a2cb15146f0dd451b4f4397d60dd45364bb197620ac26bac07b01492ec622d8d7517613d0605c80e09e7f06540704f3d887210dc2c18f3900f6084c054824702963cf2797cf2f104720cc18288229aeb160c2be855f1ae93cf61798e8305663cee07d82869e730bd4740815301513cbe40c8301102135d6419830d10252ec60fc8b9188ba3cb256ec0df005a0292158c2b109861fa4131882e85630ac425f8add045220ba56ec2b1097e3cac115821f0fd207940f88f2f1762294c56e8b91006201ec6ba4f2f9e4236cc5724f2b897e20ba5e2c367160d0ac62c1857d08b6157c1588f2b164f099c79742b18b0615f422d855f1e4e3cac79b81e51e723c8c1588bc5164e0a7c40b4f399e56160c2be845b0abe11dc79bc7c9061a1efa3b8c7c906021f040a587709e57336c22e8ccd06ea0d9c7958aa89e6b012c1af4f3389ae3c7e07681aa856310e421b85831e423c7c17a82b101fe0a1a798cb0506ea28ba797c311061222fa796cccd06ea2aa2792c5830afa116c2af8f25107d3cae6698f29872a3832790c437086a3c82793c03b036509de07682768ee31f2418987709e4b0c3440b4f23907e0c044134f21848a076400982129e3f160c17882f3048a2fbe041821297c32f84114821b17dd2f8666d821f17c1035e1d880d685970a7416541cf9b8e073a13fc44704fd140622785009b0301c46c0443388aa10ca2e1c4530b85) (ReplayFast.packedGroup 6 0x208a37dc2c105ae1bde2cb86f70a2a148c34586430df6200c12e8cc5100d1bee37d8cc50dfd20d60d1830b06651b96382808d193e1b92408c87110691bde3fe825d0ded1e1618e8c928e0b1c1441746b9887e110c25b46ab8952129c046805f0d5637c412e86b88dfb201412e86fc8d671acc35dc7850f060bfc40846b385f212a4253858317de1aec6f8830b0d651e1618582fb0f09208e18f882319252fbe13e82f117de0bca693c19901cd05a620681689a4736c47258e349a3b07740fd4705811a1c12679c445096d330e74d852b060e1a4e349854c92df097c3fd408d895a02344174829875a173a046c8311986165425a85871052124c40d882d0a2a25bc0464cc5823e14b2277c68709de13c474246bb8d761122046c4730119330e2568eb289df145c08f85830b0e19042fd84ee99830eb405885ce89df0f9473683bf04e213ba651c4e10a151aae355844880bf017c64f805f095a328c653c25504ca1c32651cca3193e017a651c6f900be12b44304c9f8776132a630c57d0b06330a5d8c14d03012ebe27a854c975b049c711813d01ee05ea58dc0c7033d25be3458355023e25ba581c07f04252b8e27c88ac8c5b02cc2e7c11f0c5905a62a685cf02d12b1e27d88aa8c5b0d5428b862c958b32c46518367192d21c65638d0706d633d2026ce1d0099218612e880090070974401484190d621dc430885310e2108c2c785150cb91bce00b8015018d1b9642086e504c6095c37946e590821b9412a86e6908309a41328ebc8d7f047c1f244af8d7e12ba316c62d071d0236164808c906b2b1c67c483388060ff40a88dce901f105c2014809831e0e3a225cbad10822eba122c245158a112c12b880888cb03fc0cf433b88ca0cea3e2c157029e0f3a3b8cb1f162a0d9c58d470195a6318468246f58632158a157cf4317e5092607f82ae848b2b1422587c4843b3acc13387e88363203c41987c504d21c02068c35f0182092a02fc0d10ee2017c0d88245049201a40fb8bad0dea0874123858b1b6d087610e826704ca329a3b8c0d1048a092403481f7175a00b45d8802d1aea092a124c6a7048b06c40688249106a07ec56b8bad039609141338b7f043a09941618732843b1dc4581821d17b920d656b880e8ee308ac10f8ae2849306c4068805f193e116c01b81fb087210dc21a858b049212dc13388350ee23884092812703b932ce6a68cb3097e32c25d6c267106929465d68a9b03ca29425d6c1f103c62eb264fcae700bd2a7654e8cc098ff095443947c780f21f1a407c267101d06c609d81b0976302f40524b9183f21a9a562c26715892e360ab82f6958b098c12a87d28d7f02f435f480b89ee3bfa37ac1950dea092a35ecac515aa0d9c55c45f580a60d821b1c5f50d390abe173828883631af402f80d1086e10d41b182af15ae12dc0d88ae686c71174407883503ea12d41b1880a96ff09943934363886a0d8a41fc255109d20d613282550e29203e13282630ddd1ef62958e7886c712d42c5835f06c6004c3de44c18982203a35ec26701a10abe1db82ae836306c40fa86bc89872dbc5568b8e8983130c2608b8c901f2dfc25f8b7c90170ef41b647e58b1e13dc29147c98c5e1a2a3e3c17301411ef602984af1aee092a3b8c07902e602a2382c25f10010abe21b84350ee10626341868d0bee1854157818906651bd61748083095d0ac6174821481a3034441740d39dc6183a068c0d305621304068845b08ba017c04887050f7a06c43e386f500d22b5a37ac2cf086e10d464e8cb101be1bd454d84b7072a0da465247c78b0e203c658825f00d21fec37a8ad68f7b06cc6d9844b00623d02382c45b0f8e06c412f880b0172389403480e70deb10e406f824903f5118630a833281a7017c23081b103f207d404886bd086e10d406946bf80f6092a35ecb911c6d14b61aa83e688c306cc0188db315ae20ca225c25f04d61ef2068c2b108b6117425f80d1107a112c40b82cf08c214b403487e5153d14b625f82cf0e02097440484b50fca328454f806115820d9c6544461897e0dd43f28ca0889720f423c87c481a3017c15886f5036207e40fa84bf086e10d441e82d7103e14540688ad71722034e25b80bb076e039a068c5970dea07e425f881705821af435f845d05f2112c24f870104ba06944048333096a183c309860b106a1a1c2dc862f0846174438280d101a6033c1b88a3081a7120405880d3071a0e3c0398461092e198c31185c90a5a0dfa068c0b101a20dbc1c7470588b61f2429146f5897e1f140d98db3006209a456b87008563017c158870519821bd441e87bf859e205a37ac7051982116c2c38d3108761efc0d886f5101e0a4414e8c7f171a03dc7478e2502ee34d2407c8ab04be0b243fd8493101d1bd666086f5059e1c0a3dfccc1036600ec0188b8d15a60a740f687be8e0b1c140fc8ad31762205c41e845b1a6235842c1857d09ee20fc1b9855d084a348a3e4c5830afa13dc3e4883e97632ec438281f915ae2ec438281f915a607d40d88d61086e10d45c884b7193e0dcc6914c9f872a31861b48d1c9763116c698870317621bd613786f4976313e413786fc8e0b116c69884351e4e06cc6d98b8d001a00c458f8ad301962b5c37286f503c60a5c5e0895118fd0ac638282b117612a7664f837515392ec622d883d102e0b3c3f28cc495af)))) (q (q (ReplayFast.packedGroup 6 0x1cca0c5c25500ca161c37284ab088a027c04b818b05ae049c0e88833018e10ec741801a8317019411a86e509960ea425584450b06129c0328d9510b2202c04b8255093e08c474083630e6a062c3b487408317217c0c5433b90860cec27b8da30c1e1a1c420418b8e3e19740c5872a86c70a0c00a887e831713dc18685970a2a062c139852b13760d8c150418b83161cea39ac8ab10ba1d9c42f87350ede1cfc3b185290b2639e242ec25d034a22ac442885d10ce393444346d986160bec36c418b8a2a165c0c5873c8e6f165c39b875708821d9242cc4191c31210612e85971d0a2164291476984ba21dc18688408e830974423465d8b2e1cdc3ab87410ed2145421182fb0cb922ee01680a28dcb019445d880b088b095446686e5024e04cc22248cd806e028a45dc255111e09bc13f886b111a1d84459c4f70b1e06941678da3112f225c742488f84aa1d2c12a825f0e19222e137888a8fcb1a0c3f2488d84ba2232445c25d110122263ad825f0e2121ee137887a9067161c0e88e23018e20cc00e488584ba223a43fc0c71065040e08183ce909b105c2ae4849953e0da4650484390922134660884290e3097416782c91085217e42f82cf05921c6a42fce7d11550cee42f887f19822222021c04306751cce438873290fb13dc27c875e8f2b097443a46858f2a1a12371c6e3061a0c4c36b46e38dc60c2c39448598a2a2162414c25d1cee217443e8829110d21ee12e885a90e3097c384485390a61c1a435c26f1d95214e12f87268edb097443947198e32097c3b6476190a61d84389485384ba09bc442476184be1d8213fc27f1a6e0974445427f9a6e1daa00dc58704fe0aec00d8df0907f0034498425580d20952419c58b08cb03ec232480b8b0615f420e8edc900f160c2be850b0abd200e05d83b701c91eee0fc81f705791c5e04187168f73165c19947b78f660c043d347a98a16157200dc01b05111e4e66d84bf19b11e3605d83a080af02dc02b47178916085a382c01705111bde233835a8bdb324c5a4829718b5110628a818a84ff074413f427b85f60c2c18687a884ab019413d809d0b0e110404d834f04aa0ea407380b701762b041b6444185ae049c711813d01ee34d212ac70500ca09ec04d834f04aa0db4032827b013a327c222878d04aa162c1db80db084a1ae4220819f0dee019413d809d193e17b40d184450f1a22ac09c85830afa38ac11a8f0b029e158c38b825f10ce221c42e8e4d111d1c5e4818e3912111c16032827b01360d3c64f849f04aa1c141b683b70e2e097c4234717909e22cc059883e8e0b0954032827b013a11143c68c9f0e2e095404e844501360d3c04a82350f26097c1b68095013a162c2c1857d093e0edc06d842510c21ae4220819f1066158c7158705029e21023c9c36d0b0615f41db842510c21ae441985631e160f24382880b19ae337c67189cf199d1e3609e81fb096e005469a425588ce09541ad4717816e1bde0fa80568bdb1e4c12f87b88b9b053c2f6416783460c2c41a85cd02cd11160928135100509ee03285871c4a066405b80b501761bdc0d68441003a111416b8e2304f6350409e46858f160c4c42845ef86160bec3c644459c4a02dc07486f715ae111479f84b703f604e40bf82c100ca06b405d86b9075202d40cc80ad093e142c40384250f6e160c35c886108060f24220801d020a09c41d4849f0bde1a1438b4441888233ca382c7bb0e09201e2c1857d084a15823ddc25f0f2b0c2c18687948e2f20fc382c30b061a1eea25bc58b0b0615f438b44458dee389405d80b5016e066479f80e900ca160c0d6822f100e214c382813d096e111400e8e3b1dcd214e71280bb00ca08bc05682c105ae04e4429486189120e12429c2f90752160c24f842503020c8417b82710bde1ede3db825f10e91ede47f89070b9e23322f7c3a90bde1a1612f83a910d6214c2e7886e8bdf20fc2cb880b054217c42f7860f0d0a20d474287b6907f22cc45d85cf1129208e6818d2f06ce346a404cd1906d23402403ce2501761bdc35c8ad70a16318407448038e0a347237bc3bb01d11b962c586ad80f201dc0cf4645809e0d7a1f3c51306aa20241f3406580ca1bda230c2731cd9095605d839501cd0236041819e80cb1ab4046826700ca09943a5406580be200c02f86ad1a460b04046825504ce01a4372849f1116216c032883f0b2e14541d483b7061221ec442818b8b9e33140c584610c89200e05c8db11c491c5e6eb81dc8e0b11a40fd46ad811a017c2c384ab095a12a425387170dfa0d6c38282d7024e0aec13282550d5a1c3c389844906aa138c38382cf100632a2382c4ad0956099412a87050b2e1c2438787130a2a331431e86831d0a200e256871109f21c1a3c2c51319851c5e02f83bb00c91ab613286ac8e0b099416487088ba705b405444ef89de174a032c1bb1b62019407446ff89ee13d43ce46fd84aa099438b46fb8df608a410d8bdc8df72f6c10f8c9082870c2c0a146f780be06d2372c12705ae390a046c831011a1c141dd86e500d203a4359c05f1b611aae43086f8811b023438286fd09563b1427c86ab059e1bda355c7050dca023425586fd1d8a13e437d82cf0b0e388c0e88dc5011a3b1402f857d0dfe10ac3558d4509c6208c20e86b30f091bfe2c38e2303a237140468ec5084a1aac6a284e31e26) (q (ReplayFast.packedGroup 6 0x21fe03e801c90f701ec00e4679883e10841eb84d50c9619e41e143798846107c241837886f701cc1bd487390e627fc1b88a2490e700cc439892a88230584208487986f621de311864e90e70ddc512437f89060dfa01fc03f08ba06ea438cdf3086a3872437c0310092289a2ddc2690b3216ea431c087138d015602a886290d7004449a41dd9a760772433cbe717d20dbc533486388de0d7a42fc4f5158d139627484e50b19217647488a309ee239a42bc8d706aa238226fc58f0a5638fc6a7854c89bb137c26e858c90ab06942cb8897066d143622d850c90a714dc17b484980c6026c7a0484384de062a420c3b509561f4e2cf84ce8ddf15c426245bb894602bc2dd46e78dce1f4c12e86ee907b222c444483586b61bdc419c46b0b1914ce21b84430a6520a676f855c901f2124654480786d230da3f1c86b10a51b9e137825f0dcd1f8670b8251096a1bda3e4c3d107ba34b23d4c11b02320cac6fd819f029238ea299c5330f511ef600e8dfb009209423ddc6f104de1fda3cac1a506691d5623984a30eaa3a5206bc1a50b32035c19a42558b2a095233bc409078234aa105c4a10b2a11cc26286710cee1904105477d824e04f2397c72f16f91dce5ba8d1307be33b23b7cd0107aa33f23b4c76b04ca20f23b3c767102a0bec412476786120bf444d476588e614923b1c26716fd1d5e21f86448dbf1b7c6188c5307c62cea1d7c3df185d03561d780d48eab3aac2624753809601aa3a0cc3106ea29fa39fc99b133e26ba39ecc4b18660f6459e40d381a60cda372cc3118920f6459d42ad8c1e182c2fd86010dca0ab239dc5830af2132239bcd3f1839045e09382be8223045c00181108e6b1dcc12f877c8e6305840b28b308e5f2da41b38b728e5b313c61d836718611ca60f081ef17651c9675585208e432b141738c9d06ca32922e1c0270b850ad607d82b48e3b14d440741c188a607022ddc3b10b751a966088c0906ce302a163c6a5058e0b4c463471b88821f9a38bc39515811c4e135825f0f9d1c3e0258ac08e13095c439439b88ce0e6c79a4469809211a2383c40f0ca3194430d46e387b62c42277cd2d07b22e3a063c4ef018e378a36fc6df16820f7459946df87c20f7c61b46dd84ae09ac44046d985921f8a071c3b701c51abe5388c1103d62e5a352c7eb05921f8234eca2d06ea2bf2346cc1118120dd4538468b94660d9c51a465d86ea0da468f45fd87ba0f4456645f38fa2097c3f845ef96962d541eb8b4e88d311a40ec45d18ba20f8c1ec8cba8ba332841ed8c9889df13bc6f145cd966a2cec59989cf167113be1ed83e3185d12a625484ed94f631141ba8c2c895312a41b8837714e912a65408373186511de6938e6101ce3884322446188c22a0453b836714e91186744836f06ea30a2222cc9715320dd4658444188f211dc47b43e596de0dcc522410389da040a1dfc485044a01c4728808a81670efc0598c3306ca30f21dfcc2d18720d9c6224393979608946124221844234cc5e9433b8c02387a179c5991b92384a173cac506e20dac64a42a38b1609f607e83ca84ab11cc26241d197060f5c5b6418b8b320cda0c4c5150555031e3528b3881670dac1b88c2880370da458c40198316095403285830b0e0e4c25484ab06b600640d680b305ae049c71182170d2a06bc11b801b0f76005c09e8bad09963b946af8c61023a3554063818904ba21dc42388b310dd06263a4874f0e3e1d1420484f71045031e3ca874c816701941c9801904aa06bc38b80b30956127c12e81a510e20bcc421880b0bde1ee430786410bf61a1c063886f0a26097442084f9198a215a063c87910aa118443140b390be12ac032849f018e202c38f86d903121d1c73f844107ca13e405985cf0e5d06262cb873b0e1e1d4c396875104e6144c0c440c78b2e12ac24f80c70846074413e87650e7a17f4398427d9cfe127c2558597018e21f428985970a461a2c321820b8c5e0f9a0e8c49f0956165c06384230e521c6c38e86af0e4a14ac28a84ef1be1031e39087570e761d4c3de872c80330e4c255818b04aa01942c5858704160b5c0938e2303a209f400c80c7033e0bac17382368417082c1c984ab0e2e0a8c179c49f04ba0694438833a85471c5c105839303160954032885f0545082e1c984a909560d6c032818b0b06202c18b81af1bca08dc403869d035a082c22384e30cba37440fa81f9032a1732151ce7f0956162c2c1849f0e0e0efc2228315029621f434e817f05e6067c0838271015a0a8c2f9862f071e0d543a34445893e12ac38386e30e6e13dc220c59707ca110439886df0a2a1cfa220c59708890f962cb870908821c4a1dfc5970eae1d4c39684f70842144c08f8e850d161a0c34686430ba218541f28529106a0efc3aa86dd08323a42383c7210e361c1c31687248e2f0e4c255849f10521c5a0c6c31b1b25062627c85230a2a165c34181890bee180411d8d0f031a0b7a13ec27d0e6917f618685fc8e7f24dc41a4735835e37c22fec52b0bf91c5e12a874c8d3b06b40938123032608dc179820b050e111c6ac4393911e09bc3b6438189120e4c1c042178b16122c10b871700fe067a2fec515058a09cc34e85fd0c0e1cce68786e5831a0b8232ec5830afa157c2c584e305e606540a78d25003a01846f044a784de2232222c3551d0a1f24717436390f6) (ReplayFast.packedGroup 6 0xd041a18d011566191e1b78cee8bb303142ec45298a52361c2c784f50c8e1a4a413c4e90791207e01c8e0b0301201602588048f6f0c4c3db427b8f6e09ec75d47d3903e1f4a393c7270fd1207e018875301721f8240dce71158209423e9c04b0fa62016018806a900313941e747cf8f9e1baa3fec3151bfd1f7615e877988d6121a3bbc7790f0202343bb47d38b5a1c3c1dd87d28e1f12ac38747cb8fba097c3e547cf84ba1f3a3b5c6ad16351c9e13786ea8dd31ba43b587268dd309ac13786e88f8709943e147bb84d609a43a5476b84d21f723b4c7bb04d609a43b547038ed2099c38147f18eb609a43f847939a7e1e4a3fdc22f1615156e2ad850c8edb1db43a547e580960d0c016887a8faf07e475147cd845235e2388c25704d21c42104c44304111c5613582570e291e2e13482570e191c5613487148ecb02ec05a83848e6712b400c468984623c0a101c2dd124a080a302c0b904a117762cd8e008933049c24c422185f22b9434482208baf26044ba45a598b22bdc1128bd4841308243474305860a09cc6c786051cd911ee22d81b68387079425f8463089a192411d85dd0bae16940e182c908f51cc611c82008e27218c6bf838287d30fa4431470989c20fc41e746ef8a261d922f1c5e31b4d1986111849b1ac636ea324c23b040118fe1ee8f1c8643150c190463584e6316a2f7c29111551746079811d02623812162c5950c1e184434386730dde149206ac0b101a9023618282c480ff01fc04643f387e60f222e7c5d10bdd117e22f885c88d3161c23482bc8b870eac25085ce8b5b1c4c38487e8892f3cbc18882fd11a911f67328000867b115422884571a6109d672a817e841f0ed471e41c186520cac3fd82730ff9002e0e084ff137a266c005863513f20c9c2c5857f06520cac4fa84c9097e219442d8273109d0706005898b13f2266c31a82010c76198c242820f04323b0c4fa400b841e08644fc899b064e0cac4bf89e9067a120c13a893b0016125c0658917045e275423e89bd0382170a24bc20f092e08bc4ea4497892e002c13a893b13f218a4194832b08fa26f42d687cd1d6219222d6c20f04ea002c17c89f9127611f44de85c306560c9c4bf89e91236120c19e82190b5a022c0e089e48b5b002c4cd85ad0baa198431f45c385f224ec0cb832b12b605fc1498730892f266c31481e513e9002e4cd825d00150dfe013815f011d002e195832712fe27a44fc82751276120c1078219045e275423e89bd06fe279400589a713fa16cc3358da088fb0c9c19487d71d9e3b344f789fd0b86256a1bfc37f041e08bc4ea832b064e25fc4f489f909060cf410c847d0383125c4fe829509ae070224bc99b1c1207e431f447d86560c9c4bf89e913f209d449d8483041e08644cd895b004e269c2d9866b04be125a1bfc9f9089a27d2005c32b064e25fc4f489f904ea24ec48d833d041e086431481a7122e279402089a70b5a188c005837f01e203b41f489ef1d5e256a13ac231041d084640d82c91061083e3c5899b04be0c9c19587330422110c194820f002e0a2c4de89f90dc224ec1158dcb13d20cf423e8629034e162c2bf89f50992118c761844d103e209c13a86628f17266c4fc87330dc224ec115832b10011cce4fc899b064e0ca4195898b0c6a087c3ff87fd0e661fec73d827313791cce194832b0ffa0c9c3ff895b0e6626f413987fa8e670c9c194832b0fae3b3c4f789fd07b62012398c15f0f15198631481f9122e3be44fa4649854e272231fc32d139118d6314823b131518b6252862c82c71cc456c816315d918ce0d4807100150b1616282730a2a14ac3f285f70c021cca318c14d0832060a313c4090cb10fbe20583ee82ab192431f415182aa054229cc02d10fd05ae0b5854c807b14e401e859d0a1114e61d4842b0a72107c210841711d514f63318ed68a73142401e415182a200720abc1571c5912562ce84170855117e22f885f11f5117e27a8ae2876714e429e8448814312ac1d1403d807a1084470403d87660284442803d10e50f1e211842111b100f650c83dd07c227dc4b3803d1abd0ece20f842111d621cc20b842111c223c427d88a4873702141c340a191160e6c447887311120dc420f842108be24f405089eb076618c431b888d13e213541e183c707b603ac75a895c87670dc405089eb00fa242c25e842307520ecc1bb80c9123200b405181331c3605f40ba819f13ae0e742a388de81430dc448584bd089e108c1bc84950c4e188c1bb85470c66198c48c89d707662624016817d0192086405081330d59117e445888f10e622241b884bd089e108c1bb89190276117c4e5851f110211ec31a8660910307bc4ce46358c6a22041d9439b9116223c439888906e212f42278421075227cc2a2849513d60ddc48c839b11e223b42ce84c6912f086401f488f86e222141b5837713ce0d4448e488d883e10841f888ea911722141a64887910e24fc487843f090d22264428371069a27ea22fc04b08be0d82280c29d0a01125624183791aca125243bc37910ee1712442c45d11090dee211841f06f5221e4a18dd3125d171620f85c48787107c21084d50785221621a888506e60dc41b28923090e2812442c43513ee0dac1bb89e7090e2462440c0cf133918e609b895c881f107c21084d507a6103c31c83c2881f107c2a283d3081d))) (q (ReplayFast.packedGroup 6 0xf346f7447b806211ea2c7cd2502da067a0e8c1d10b1e2e1c1ee8b6a8b1f0f441e98b7083a307445c54501870a0e0c246840087db163c5d7414383460c2c1f68142895f02640498615013a0cac05c819f1d061adc0e684ae89b7014c1af40038012000c04544bd897a35ea0d5c4db035509de26b82a704ee35ac2804773846236ca3aac4d512ed1c9e21f850a8e2b0894778411381da044a1c4ceeb07111bbe28184311b411b9e228802b06951b0e6b7802b0d851b561698eb68027004c03546d387d60f5447146d1801a3b52367c3270b3a14dc36046cd869e0d340068d82894b02c4252825d048119ee09d86a48407135c2298547090a140c33d863b0bd6080a365c36106d9014e0298aba8d931adc0c046c7870e12342b140c3818600721e2c0ef0789174e03c85d28d8b0c6c0c346c188ce20ca055c0ab1ce9082605582088a7302ac29c43b381560eca0a8c0ab02a109d605582748d7f02ac3de46b78156395235ac0ab0f511ac60558e308d3302ac7874693815637d2347c0ab1e21196e0558e8c8cb302ac734464d81563a3a0e7c0ab039d190e0558e3a8c7f02ac6e34635815638aa315c0ab0d1d159e05585668c4f02ac6cb4129815604a230ac0ab1ab10076055801c889302ac224460988e63a52303c1970b19035e13780d68b97165437745bb834a16ea1f9c4e907e5153622b863e8a5b0694421452983ee21c2291c03d12bd145e01e89a48a2300f44f644f5807a284a26fc03d137d133e01e898c897300f44a044a1807a285224fc03d1411111e01e8a10887702ac6fd441789c235c20a1c1a30285102605d83a2880f0ed470d44058b3a391a1fec2fb058618d21fcc03d13b10fbe429831c82ab145c0aa43ed8b961834197438f81560e3c02e8e8b1c56397a1c7c0ab01d2039c05b8e2a86ab0d54315863d071e15c429643e7896a2182165c02b08ae0b2a1dcc0bb07710f060bc807d0a750eee70b87790cbd0d1e1ef83d9196d0d1618687b282c7058c6fc43438e2a1b9a1a0c341061a0c2c3da434191720c4c3ce43358fe209bc13586ec85c71eec393426184c22a841b78cca84c30da41b38aa6847b0dbc64a416b952e0d9c54d416986d20dd4652415786ea2fb20a2c4f9059e2152055c34106860d1c05586cb02ae0514363835519da34341b88d14828b02ac0ab8343068a21fc3c686cf0d621b441a3847307623482055c6d106820d1c1d480ab028a055c36486c70d961ac4439887f0d821b3c130859508e61d5467e83dd084a34a2055c0ab02af05a436440ab81560d5436540ab871605ac20b86d50da20d0c1a283471a16109468986c90156102c1f683bb05c502ae0558345068e1b140ab86cc82d71b24223843b0a0a1b441a0834302d61b4c27a881082d71b24223843b0a0a02ac368834106860d141a386c50da6055c27a86cd0812109441141699a8602ac1a2834702ae1b12067c5150592148a055c6d102d6163c2958447087602ac2828347019e216c36486cd09ea107c36585130cee189c3048425084e12e432d86cf093e133a067c0cf0d69055635f81550c4d033e05586d102d2033c0b583070d9a1b2429486ca82d702ac36940cf8156033c29586d282d31b4c20686c8819f0d0c1a2834702d2033c28885810b0e10141fe8195080e0e9c21284cd01561b4436986c90d8e1b3c2c784f5084612846614169868a0d1c2bc842707f9033e05586d1068a0d1c11e8e73080a101c2c180cf110a0bfc36986c90d8e13d426f81fd1c1e1b042528334819f101c0a08447087602ac28286d106820d0c1a386d30d921ac42c7830709ea15340d0869902d605a43438107018e1b2c21280cf0a2633e468883670a4108f60cb823d080e0fe42c6849f066b02ac36886d30d921b2c2c784f508421e1211ec447087602ac28286d30d92103434940ab882e1b44366841f0a5e02ac11e83bb066a1b242058343068e1b2c1e08355084a344a1ddc3a907761b3c25084b90c8618bc1f386ca866b08f41c580ab05c71b2435a841d0ee60ef211ec0ab07521b34297841f0da20514363887310fe1b0436786b1094609842ca847307de19ba0a2c3b70d8d02ae2ce842b1c361b34368840701561b2436786b51b121b040d182ff0d96165c0a2852f083e144c32c864d0c121854303865b066a08f417140ab8d92386c05586b489731654250865b07df144c36540ab8da21654366852f05fe02ac358826f07de1e52055c2ff0972101c36681450a5e1b4405580890d6e384c1f7c6130c121edc1f746b79b4a34f2055c2ff0b2a12e44968d3d04d602ac03486b68d7f0f0435f469386820d0c1a3869291132acc55f8367159d1cce39984c8910b0d0c1a288848dab108420f86d4910b02ec1d3453d88a212fc30b863b0a791ede20b8d4284f71edc13d44a18946128436088730d8d22062c0855e90ff0d0c1a284ab076a0e7a20bc417068a0d1c4e9485b8832216a439c4b506860d1406283a68d2721fc56488730d260f5c1b48d1290e70d041a1887290ff0d041a18823026e0d041a3887f19f60f6c5b6487f86860d1c43d83671a260f645bb487b9a520f645c448739a360da4681485d8b36158c2c184c88ee7083c42d885d026e0d041a183470d9a1b1c36583c106aa1dca42ec20f0d8e1b2c42d86cd06820d0c1a383c106aa33b455e83751a29216e0a68e728d27) (q (ReplayFast.packedGroup 6 0x2a6a43ec4351c0521ce247858c90e308640da485b999a2aa41ba8ce490a7006c0ab82250e0120861ba8a828ee3308c5398375182d1d966118a7303d62e621c9caeb182608b46034221844201441c98ae48ec7002c4898375135d1c8e1b38c168dfb2f34577822518691b0e228844d18691a8e02886a28b4b01442d246b580a22f24609822515d5196e32d8291053a2d1a32dcb81051e31ea322c2651c450ac604182b0857f099415f45d387c61b0a29fc14b063d146e03e83a68773349c115435f80f21f0a114c1db006a174a02fc0d9005a196c049822880a3014402f82190d4d017e02f806900a10abe29f8b8c84c7166c264422b8d5a02a2028c05100bf017c653420d89ca373a028c51b04320ee437e80e1007e01440da84350c8a098a028c2190dfa00fc115872304321bf479f851b10fe1ad45478aaf09960ee40288055055e1c5c1af8181099210d421f846b041a15e40dd831f00220bdc6e282868e47086401f86fd0a3603841dc805f160610f4322822a8dfb146c43f84cb0d6a0144049809902e618540ed46eb833a038235ac51b00a2086403284c90b360c92157ce4b02de0aba34ec05306c11a2e26e850b086a147228dc05f10a508ae380822b00350c8e6eb81dc843f10f43b2420d8aa6146a0edc0db033d017e02f81db041a1a5c6ea886e80bf0c8c106805f043206c410f8b268647083434b821f841a35fc02f821900aa36b410f42af886a136a131c72300371a74345837500350946029835c841b0944106805f04320aba106c05f0486098c12881db1c02166c19580510432018c106832305d3196c6db425183b638042cd857b00a208641288127064a0c7c17286fd1d05098e10c826284a3076c700859b095a017c028821904a2086402881db1c02166c02f876305d236b419582431aa21c8c163898f111d0ba6174831e84a309440cc80c1064a0b6435a813c84c7098c375476380a2017c57341db80be076a391c219045636b438046fd84860afa34ecb0f16260dbc518426787be074210ec1d107c637aa0eac37506de33b467a83d319dd017e37d821903aa017c34e821d0ec6086401f80651a7202f413382190d6700dc052469d80be02e470786b301c1087e0ab821f0e01017e01881f7049a017c0dd426784321c0c1678266843b07540fa8b27043912be21e821a84cf1a741158a9c83ab087402882190172099c25781d5063a389401b820c83ab0c6407081d51b7112be10c80b904ce0144257832484cf00c40fb826703751a261ec83e31639146e2ac858c8a3314641ef83e11941146664d83e3197d12661ee8b50891b12345b78a4506d22de2246c48d06ea0d9c520448d947e0dbc5b342658a361464224420d8656083417482298c2a067a113c48d0b19086e221851c83ab10dc78a41b78a3a1632094c87d0e45014610c821b0d4e014410c821b1b5a089c43882650d1210dc6cd40518432086c02882af045236b41328219043636ca028c2290432086c6d681b704ca086410d81b7025212b401b8cf700a202920dbc32b006221bc6ec81b70172075424c87a9086e017c69c8083042a053c35f41298452086410d81b100a204a237dc59f1c010abe01881b700be02ac12880151aa5099e02f82508453086c10c86a7044f086410d8dad1b66089a10dc2af043601a4653421b8436086401f8265044f08a41138266855f0abc10d8219007e226c37d803103ee06ec73884351e6a22e41b3885b0456339237dc21b055e086401f826591160992157c2270452086c58f82af043200fc37d81fb1ce200c40dd84351e6a1dc237dc21b0452089c10c803f162a07dc51b42af844e08a410d8219007e07e4133cb15146e2c7a10dc2191b623b8421b88cd1e060abc37d8267043621cc37e851f19d2087c5f2421b843608a44108bf284cf08646d88437119a3c0c01f88d910e6099c438837101be2f8246cc21b04522fcc5f5837106ea2f8406f8a6c855f08646d88437119a3c0c01f81f910e2086c11482ae919b08646d8805f006e33dc05282191b62017c67b8437006e181470781cd1e2a00740a7832b0c2a1ea245cccd304562c1a44dcccd04562c12447ca2d15fa0da457f4885833a039a23bc0e7033a11da43fc57f0b161322438c87104ce22141ba887e911b245400548679bfa0452380c701148e2adc1b38ac282af219c446815714d122361b3836914d5216e42d8b08911722141158b0906ea2c12442cce506ea33323e1c131033d098613087c3198d1a7634e8b0090ff087c5f1487397c6087c67248719552087c532426797be087c6664265955208ac517421d84ca099a0edc21904c60872094c21903b608ac5848129145d076e5548ce5025307c410e4051806e02e40de86291b3610d421b805f19ee383c054821502520144741412983b61adc094819e90c306540c1417582ea067a133c2670e95206e025805510351f0e668837515451bae3e186ea90b72f14582485384ce31fa421c4dd089120ce09988238d5a029240bc6b7033d1fc607b801c8f7b15142a58c268f77052c0c047b792de205a330c4850cc110361d9840282a7054c096c14f0039011e01a812d0d5a1034051816d008d12be05c84af01c11ed61948127033d1ece55580cd19b91ea605c819e8f3b08340a98e411a711e361728694881b1ab401a864301450fb620683ec8f0b) (ReplayFast.packedGroup 6 0x351c257826a9393066408280be938f00dc0dc483b83d6315a3abc75703e2079452d4311839639c2187c30f06212096032844b065616321f5cc4118a60fac626481d87ba0f446264815903a20e441d8815011a20924dfc1eb173d24e651581eb15b520fe1ea8c988fb32a9c0f18bb2825b0bbc49c812c8767163423883b28f8b04642b345fd98920f5c62945398f8a17f2245c7d906021f7a145c6911c4612da111c83f0a71020e041828a8407088c10142478916091a345c57b0d15163e01a858e921319ec23046c780fa1b1a394c7291211103620684391ba50246048882e8fd31fa44914247848e2c0a4d2c2d70ef9159e0de86290acd1ece4568301113117b64d287b289d313a45644291852217b24dec03b1a4926ee6038c15052a2fda4d2c9a516820a6461349a585360a74598499f91522546137871e8f67301c60a829f165d0a0e23282828eb71ecc58643a187460e8425883608e9f1d3c13788f88ea307ac59042498492060232cc75b07561d421edcc4916760f6c629440d9da2053420642d9839a196208bc11705b11a7e008894d087e254210bc217074d0f9e738869f07cd119e23384868a733b4c29c4807987e201c54242519c4209424a1c94315dd076e19381da9097097c42547e1876e0d6a38cc36715110dce6678cd506d22aaa061c0c306e20dcc56a44a7894e1c62068cd7f01a118ae3f080c1018a0d72140c62b0502266a3bfcb6916fa0dd452147418e82313a3abcacf03c62efa068c75700aa10d406847778eee1dfa4cdc43b049526360f281f114c1262e21281d0931330bc61b83d318611a7e07a869e930335fc43185d8875f1b941ea83ae84cb1224285411784ca045a4b8c425030110366e98ed1087e10323abcd7f00aa18ac3ab824a82070d0413d810303a125be5558ce706ea333a4b3c1bd0c51232e21d8d388c9b193407040c395720ddc68340bf817e030a08bc11705b10fce1f989670f460fd413e48278a6a209a416c01512a11f265528cc906ea33823e2c7c919fa0f4c68345fd9a5e34041eb8d2889d317f455883d315710bc64748301119d040e753810305e20bbc27487c48d7b040c753869481f703ec143465d8d7a197467a836f1a0d1b8e1ae81688db320b416782c311951a2634486e3162d1b5636a86d892cf06540ce87a292bf07ec4af82c703f6327c346844502d20ed41ae86f7001a005405586ec92bf3a4c32f494980ee1f0a416c8ab0592224a148c82d053a0a445a2482d96ca0a3c63444db872e136a415c2c7132d1d1e40988310df220b40a2882a847b03dc78b416b86b60d7421e894882d308f40b4816a82ab1d3c3a287390e561d1c0aa87488d570144355495b984e30942a28c20844f089c6c8494180a225024a1caf306ea28aa28dc0770a35250659f8b2b044a2b6228cc1790a75126628c8b4b09322d52439c6e110e63c5249fc5810d6108f664e823d152924ee0148e5a926f121472d49358a6e0c72498c09f012e1ac2497c6ad014524b627283c8925712b4055492580aa24921c9c051072524961ad8cf108d60af2491c4b5018a094a490c58d0d821472279c4f30b9124762328288922f0bec18688d4913b1a1c2e5489b98e631b41b38c788fd71fac1b0415182a20e0a427c3450f320c4c456434586160d123f5c5410d811fa64318d688c0b327c12280650c091f2e0b9819e84cf2cc4613829717f108762f981d1843a07441f0826684af095c3e547d196660f4459c41d783ae2c9a39acb3d18ae0a5c60044c384920a24175c2eb046d0a166a584e301f703fc07d889b0509110622087e908e61faa135c227070d095e1358256849f130c39a824e89131ae426e42278912089a3e7c3f107951aee35d802b00522b6212bc257109d1ea675f84870962102239ac4c3155a0f7c69746dd872225c479a46178c2e09ac39a42cb8dba30cc62b8b3d059630023c8c3e311390a2e175892105151b760f48b9517362c841658ba28be71b742f94789984e2cc41f18c168d772bbc0138b328c2f1cd412b8790849f341c1f08d0083af3a7402481d70172093a2d4c2650d6101d630b85a900e912f622684bc84ef0a7413b4203852a080a29ec0510a791a8602886a085fb0bf435d430986121e2217ec30905f9033e2cb80ce85970f8c16546098b2a1822104c4370411082e1d5820a8e2b00a438a479d80a23b0a3c5c03b122d02f605e879c8e230cac3d4470585ca10e411784370e0a08522ebc2250bad1bb63c587ce84bb1c44376825d0fa1246e64b8b4d07c632d2009c00f0025240e2718902859b246c16782cd0fd5246e16687da922f3c3477b426787aa099c67f49159a06346c1b48ad08db31b643f941db829e076a485cc8f180e07c454946af94a21aba394c729173207a461149099756301c0f28c8e920f026c750436586ca2eda10ecdeb043a37dc0e8481981ba067a3c1c7831031240e2708104870702141c140938126026400e48ff864a3a0c18f42cd859a0b4c455478386261e0a46fcebf00661c8246cc5830ac51e26186830b0f110cc62cb8330919b03f41e748b98f6a09246f743ef87de0c92157ce91079a0aba3d1c6c10d391e5e5e6837514c50c4618483110f450bf617e830f0f2d0e6e0a8839a8a0b1374282489b864e067a445c0351a491116222888b06ee0dcc64e488f9e4e04f2445ca9506e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b407280190176017413a831b0172327c05b80b2817702ec75f40b78fa617cc12b872110220a7427d872f0a52130407187f8815b006402b80dd05d1024e09d8057812602b402b8019013a3b1c23b40ad80ae024c01c836c812703a402bc093016e015c00c809d1b6210d43f04093816e0064056809d1b65015e09a80b70032036c4c781470126015c04e81f51b6502de05b80c881b315f42c1855e8193006479f8970816f006408c811b0c9902b600c868f00760464056864d024a024a056c0190232046c05682290c9902b600c809d0c99026e3c98736812b16742af407b8d820d82026c2db0641006600c80ad016e01340cd8103110a01ec4cb89cd0fa60b9a03dc329058d013605b80ad003201ec02680b9109236941a780e7071e02540998e6b0e2635a440d82cd0e41013607a803900f6026c00c80b7015a032402e813301b2067c1cd804d058e1c82026c04d08ca0e3a064c0f50072006405b80ad01ce02ec064844481eb006405b80ad01d204cc4018033026e237c1638c9f009a0f3407a41039c1600cc09e40fb93c60f8c4ac40e381661c840f781e106ca2ed2064c2c7124a0db205bc0ad0032327c05b8329024e032402e8063026e03746db83b7084a1a4c0a8827d059a038a07ac4410b5a1cf44f440c9816e0064056877d1c160edc4928c9f13a61df409383291e8202e42c740b7816e037409b8133193e006405683b7084a032419581d70d2603d413e82c701c7110465e8cab16a61b4c65c40c9876e02dc0568033026e04cc00c80c8816f006405680e3007201ec1db8095013602dc34c40e3876e02b400c8a8f027a382c05b40d18e361b542f98c108193037464f82c71d4637cc21c8e0d0d4a17cc30b82570216173c4ab80fa816f1a4416386e2816b2cf43a88a3a815b0064056807b120e02b400c813b1e823a84785845b0e4e003422184e303b2045a056c135015a04ec05b8039016a221442840b5816e00e409a80ad0e22327c00c8139076e109405a40b7993e04ec07480e3084a04e4334860701c202dc1ae8135015a1c4400c85f30c2e095c085848c815b327c00c8139027601ec3348f3f1cc208d411883b7085210942b28103015a032406882608193032410e41dd97a2315c6008c3318aa2cf41f1820283b7121418740c9832e065435c40b58b5a02b6220824f13d100660ed80b7016a06740cc819500f601a400c813d1c16094401d87f11aba02b40348199027a382c1b640ad835e02ec05c80b5033a06640ca8c9f01b610a42128265003605a428083ff193e032405685430aca37a411782bb07121b6401084e8815b117c4078915100e02b4167825f03ba229c33b88a4815b239c3d8840b11e900660ed819d03320654034801901d200e4428401985ae04e40ed80bb017206740cc8195015a01ec0348c9f01b610a421283bf0cd206bc0fa833d0c0e0064115892d09ca0ecc2c0851d043e100a115c1d111c2239446085c311ad077642588b683b701a403d80e10136025430a81db027a07ec4b3888a83b701ec03480e7084a0edc07082350136025430a8039045618d41ae81db048a20ac0ee424580f601a407383b704560d740708635046207d41258139084a10a411a8039193e03f419e81d10aca0d04130422b80f601a4070823103ea092c09c80e7084a08d404d80950c2a00e464f801500ae1f8421f87271b9e15940e881030ee2216c4b787c90a8a3ba20eec27b04c101ee5e1807a836f2c945dd83d91769055e5a68c9707b232b207dc693119901ee03d8db302ad01ee07d81fb037a18a40ab8037077203ec0fd8e17037a18a40ab803701b608ac098807a8153307c6108c17139e306a03dc037015201ec0de86290456049c0c986691b6210d421c81dd13b202f417e40fb82ae36c421a803f08da055c6d884391dc200fc01b82d701b603ec743813502ae08ac0cb857f064e16141f7855f13ad055e5478157111e03a421281570272038405d80b9193e00fc72e82450c0d055e07080b90dd603a40ab8b03048e10f421b8443091e122416b8429036d12265478e4282af038405b80b5151e3cfc0748429084a055c09e8e0b00763b7c3f8893507de0c24461415781c202ec05b835d01d2109421480b90dd6327c09c866902ae0cf62448f0a82af327c064860700a21edc4188701091a197400d833d09ee009c0ab46078dbe27a2176c60705da21ca35cc0fd0d7127b66458c9307ae3212345c68b0b1927a646b88e511c2082c473444d99360d1c5a8433d867a11342298d0693cb06f4314877d1bc2077249ac55d126a159235ccd710d720832393c4350e4d27663be8de101f60fba4c0c62b1301275e3b1888d00a23cba47fc09d02fa1f2c47f857f0b0a15724eac4850a8e0c3a4e9c5ad08c1272e56981e514bd248e19e89231a0e114c6824923889a113c68448c383f6385c13048bf98aa2b4c0f18bc090a309441b6482b8afe398a3d4cb3d06ea28ea3c1ca8506ea315a187c453093635cc6b7430986120c3a38bc71708c10bf617e826088db11dc1b6439b890e1ea421e839a861f0c3c3c1404d856e0aec236804c87f716b441542539c2e094c49186f6877f1bac79f825087131c0432e845302af1c0400d83bf02ad0216080808507f60e2212fc85104be22fa162c473058910560b084148107067c2328082895f033c461426b8292) (ReplayFast.packedGroup 6 0x4e404a8035008e36d4129895e84af04e404a8035008e07ec129c7c504ad080e04a804683ff25cc137876c82f305dc1a18119026e04e42b381fa82ef025429d807706bd02762bd85810b0e07fa04ac089060a21fc705800b09fe05dc04e817900320f0476d8585064e0cac04a8203094e20f413d87e309f6278a101c999136e26544c289b31342115c16e85470cc105e600c857f0112382c0bb83050b0a158404e8edb09fe002c43f8327065605e425382cd04f60c620bcc999136e26544d5898513660f74101409d826e21fc18281790112382c0bb84ff065e0b3412f8edb0c520c9c19589b704a6264c028823b05ba0bf404e87fe859b0224705817709fe21fc182832b1356006419087e284bf0cbc43f8305059a02247058edb09fe18a4195854904be26544c38051094e08ec04e880c84bf152412f8762865f382c0bb888c864700640534321943a270414a89dc8633278c2a289e082ef022470584ff046a05da12fc32b0632264c14a825e863318a4193832b04760b74434430785ba2112182c1371c1218a40de813903f50bf6193832b0e16219217cce0712bd05de370819702ee0fba176c327032a052c4de42e980523bea169c8e911c6233c460830511c10b165fd8b33052e30da15ec3150ffa379c04f861485771a6c32b4269921607bc0f68aa681a7165c169826901a50ae613087a705f61e62130c2ff0616226212bc019026224ba128c15f0f0d070e3bc82b881bf00b4035402184a6037c10c8235045e320c57c8c0517b212140e18a910042032c4c185b30cd61e7464041c384a6037c641822f17b2121411a8af9180a09446318c8103861e745d486630a5218ec39840df84a600fc638825715f200dc6dc8c8104c22a444e2837106ce31ec63b80df1c1a1f1c1cb8db684c300fc63883751901095e01f8c711902095c1ba8a9084af320401f8c7104a6094463189c51de61a9c0fb8435086e30146418ba903862f641b882b106ce31ec63b8f350bea39c440c86aa84a730146348251065a318a128cc8102762a441ba866918e1023e03885df0b5e19944ba808f060e2432124c4db0f950916189830d0ee908764c68afa83ff362c2c641dd80e635b47278e48831b24c46a482bc830b15ec4404015883a061400a818c83371b3402a895e80d31b640b44015802a08740c282510492101c64f819b083a07742a881ff0302098403441ff829a20c446988f511ba1d3443a81ff1c3e17942524069843a386c0c2845904a2101c64f819b0b3a10740c082650da21dac0938244802b005410e8e5c802b08740cd8069134a0052034ce1b0336107403380610d9209841324015843a066c20e80151dc2061a00ac185080e094470d83a9193e0874355841d033600544a7841b09e2092417c874700d20b3c19882c50c161ce43a4833b0e1909462ee8184802b004400a886b0d9107560ea886b051109262ce841d0a6e1bd20eac249030d06362ce873b0ab90616334819b083a386c0c68181028e05340cb8195027e061c17c86c5030a09441db859d0a660f2c15d82571a8e07541748ef504a60e5442942e98aba074429388e5119e21b4737874484a71c9c22d884283ab094c2ec418d84a2066c2ce841d059a0ba40c6831b1016027c0c185630d8e065435b83a706b20752130c41d04c220aa174c41d05d20374128819b0b3a060c72982ed1afe386c12883b710d6066c1748631083a16742b18531079e1b1c01c819b1c3610740c1814b0c6209441db844b0b9a02a41d7876685d33bb4166c2511c360edc0cd859d083a15947898de90aba0c6c18c826102e614d443582271e2e200416683970f9617d4173c4351b710b361d3803713910b160d2832f0c1e182c3438601058a215425742c591a623d44558d8f118d095e0cd841d06363c5412b42bb8df220bc137874684cb00b406f883284c3167420e85851dda157212bc2b10301094670d824780320ef2122cc9f06461dac09a895e84573abc6ed85310ab908a6328834a843f262440e85fc8337066c10ec31b03bb167420e81d78aca158c39381d588b6189a0cdc03b0b3a10740cd88290b0a17440ea8119017d07562ce841d1052386c00c873b0779066e76f841d0ac9054675c8e4f1219045e6cc83830301040e0ff889881f710e421a882d129903d619f875481d3321c6458c8d139e3212073c26f058a14b2072c4d701da219a071c5090aa21a2a058c0b10d520d542da40dd8afa2362035c01900d5036e14b8f328193004400a806a817713a40ea853881731f0445f40b78fb207c40f28a52815b1e0c61b4099904230d2049c83708e620e2034c89111422294316884680c7109436f405f8a921ef462c405d98a2151c62940578f522cca00cc05f026e018c00c80570c5206f41948eb1058e017404e8605132d018e03480570c5206f40fd813900bf015c31481bd032e006402f817f0112027437080630c0a266404980df0066268c00584ff08f60dc40ee409380ae18a40de8019032e017c0bf809d00c6181401c876280c7006402b819700be05fc04e80690b0a0c9c2bf83290cd23b84005855f0ec6014479780fb1029017e02f8057027601a464f832906560fea02fc01900ba026404e8b0b00ae066c0ce88ff0031017637580578032015c02f8057026e015c019805700d21a9c02b80691d46015c03180690126)) (q (ReplayFast.packedGroup 6 0x3c7a0dfcdbd0c4216cc012805b1305069e6de861b0cca18842d986190c76115402081a71362009419c8219045e2f441be85db090a080449b890d0c660b6c295823f037e1644075866f0b9213642698289180108ce2a38da1085a10c423a84fc83e702bc0ef8db506ea36fa0f3c0af03ce02d41f183d90422068411941e7815e08ec0f981e7174108ce4df8c4a815f077c6da8a7504662a1470480b5015e0f6453e81a189c23c2a057ca831502077c1198a851d4200dc49c8e5d0432007c70480b51b6a29d42288dbd0c32188430d863b0b6619941228765045e298c38a85db126e08044c1890d097a06840b0852b1b8202bc2db424583be36d453a8dbd0c4216cc2e38e5d043204b2119c1df150236d453a8245016a0f8c1198011006e24e45418dbd04be186c21884d309ae13543328a6f14fa0a2416d85db14c61e343b28261845a368212fca81048a02d411980371272077c5268db514ea0f8c228833908c6069c6de86190c3a186c2f589770b9219b43328a63090629e412f8dcb036a0b6c06d8a6f0e0a1d9414f829a84bf086412f423383be36d453a81b304322a0c1198a2b046208d453189d50ec908ce0ef8a4d15022a0c0d982191b6a29d41f1833908c636f430c861d0c3619b4332823312ee298c12fc22f0eca0a7c146423383be06cc5418db514ea36f430c861d0cda186c332823314fa086421884d71b4229bc3b28695045e0b6c2ed8a62848b293454081e9047704e4357423384322a042278a4d08c6135407a8a63045e1d942a384fd08ea10b2110c0351e4d0846542883b174507ae5ca8a6f03d6300207dc1f501f606e2041c25f042228f40418101803221ba041cb6316462cc40418b2d04762d8429e8b5b06ce2d641b8822107222d72041c00b1662084451e8b2316c20d9c5ac87d303f200c4025846316c612fc02881a708aa0ce41108e7106e22d740998391072e1f7403f8b5b033e020c00e8483048a04045a2866312da2d7a110c211147a2d841b38ebf16b108461ba8b608123014404841d38016074a0eec205050107061d683b111f9065e1378e4481a711e4069414f840a0bbc0ca82ba81c3311c21283ea817b081405e82f5029e06b400e81cd133502566228c0d188e3c1c59b400b8cd20254070800b032e0dd4489419781c2065c09b8952832f03840cb89970c5207047678995051e0a9c194809501c21cfc4558ebf08e6210444a41c181c2065c4cb80951e0e26da0cbc13b0ec6038600c832b0b1615fc26481fe812b002c0708095135e264476d894706560c9c4bf8a0d13be014450f81970a8609840ee419781c20c9c10989de812b07f407085850afe065c04a823704423b7c2af89af01c218a4193832b04761ffc406830113bd065e0fe80e10c520c9c19589af13be259411d8197011213fc4e18293060d065e02880e1064e065c195823702fe1ffc3c382ff13bd067603080670039038600581c1005226bc0288629064e03841178a1f1322115432485e10c7616c43318eb91d4a2432070c1c1011226bc028832901c208444e640e18b0a162c0ce857f0b122e4407084c9104907064d780510c520c9c19584ff128e270c1198991046a08ec0e087fe84ef0f8c13b42b79306022c0368240806b006401a429b845a0a32011c027004600ac518428d8a8e114c377426984d210c418742878dda1274171427f98ae135c60041778efe0f943bf837702ed09a622985030c3e36f212fc66916ad095e5228a8d01b62b52040c081017e0e12129c019008d091622a8d7c8407167410140ff81fe130a109c9170f65080e29a884c83a701fc1094179848a1f7c185878082ef29141b88a3e82cf16642c988f882a723dc16488c4827f0ec43a240cf896210246b4813f099612c41cf84091ad21d843f1827f08d611bc1a98dc506c620f471384f90c7a1a0c067413f89960d0a096c02706fe057c004810e825719a45b8812b14920dd45c7412b971e05dc5b8836716f604ac5a080c10fa504ae095812d035e2e3c09f837106a22dc209fc031025607e409681af170204fc5c7801910de059c5aa806116522d044b5813302ee2dc41b38b7b0fba0e5c1b1819f054e054c141802082ef04b409581af06a104fe5c78ebf027d059e315813f96f60d9c6af8b7082572d045c787d3025504b6353812d16822e3c0fc8b550032014438184730f7d04ae5bd8367025504b65a086a703f22d5464f886f00a23a4c6e28210825700cc5b840d9809207dc03540d580321bb2060c59f0e65017e0ca8d47074101764ad805f00b9025e09582b6808f04e409b817702da011c6d9809503f634ec4a48642808f04e40bb8035012a1f1402381fa806b04e4060803501ee08d4118878b138e10e4143811d006a025c74087c5127d030610182351c12095c1188095011204c435680c101aa0364096813f0a32159209fc27b09161f146f782c70d5d04b617682ee81b326ec146829b004103565398c071846309c0f9851f0fee1bc469f85991c2203543ea8d7f0fd9030609880950d5a080c11a8e0904ae08c401a8089020e05e43b480c104a609a409687c301e6092c69c813f02da00740e980d9058e1ba42cb81670eed04b6704843b1b6a1ba407c8335059e27b2060c12d01820aea129c23504ae05e47048231006a094c4cd824d0232036413d4253812a00d4129425784ae) (q (ReplayFast.packedGroup 6 0x81c064813d035a1852064c019013a032c1de409d815e18ac00c809d015e0e943a78509019209bc45488f7116623b2064c74b0e3e1d340668e9681730c2c17d87af1cae2342055c26f0e890276005809d015e00640488de11b9a38cc05a81af039e02ac2738493050502ae00c8091015e027471980b5035e073c2218de11b9a191405588a911ca2344462827307fa0b0c5a1831b019102ae00c8091015e027471980b5035e073c0d68de11b9a254405c8d7f096a081c1178231015618540bf890305720a4205cc019013a19a405a83bd06da01540fd409d8032024405a80af00ce02e406583bd12a2033406d8017024603540ca8dcd01fa03dc0d781f7020a082404e865b1965027600584e1013a112431f8ebf08e103f60e58209035e16a207bc03312f618ac46f872f053a204206dc06700c2007410381f71335035600580af006602e4065881b003203344a883bd08ca1c8444d828f0e5d03361d883ab0e85032e00c80b500ce02440578d7f096a081c35f86150016031473589808173002c05a803300ce006404880af1152239405c88db1afe12d418880c5040e081435f88c511a20b0c13980fd001622a42e78db7050a051c5a180c982161eba05cc8e5115200643a580b5006602bc1c583ad077a02e40e5878511ee0b3c0ab40b991ca22a446282c31236055c64b8b4d1b1a13841ef8c5d195e0a4c2ad8c8881570b6405540b5816a02de37d80ae816b006417140af815e030406a40af803207fa047c55d0a6a08aa007c39102d5000e00584168003077c00080310006003c00c80c91255003e0018e7100320ef400781df000200c400c87530cd202ca001c001006600040ef86a7000204dc0018235015e000401881df011e06e421c80ff00bb002c00c8d9e8007000c0ef80010062003c00c87530165000e00581df000202bc01880190006017409b808f05d6367a02ec00303be00040188013801600640998d9f029624ba001c00b03be000400c80310ea6000c39480af016a003c00980c9077a185405f82b9002a02dc11b804702ea018c02e8883120a16ec3af40b792fe085a05ac00303be000401880190ea63a4c32f82c7001e2422057c1df1d460002047c00f03be000400c82cb0ea62422045c00b104500d61528d8c801f00040ef8031003201ac0228286800704ec000c1df0006014405780350052023c05a800103ca003c05c84bf1b7a3a7c30c893714ae17ac525822f1e4e39740da8dcb1472087438282db01b6293a007c003000207940578451016a023c01a802900a2077c05b80b9097e36f449d8e9f0c32187430d89370862295c31b866d0cca292c119842d043a152c7048ea10eae28e4008870914b20fa41e24001816a023c01a80af0006003c4e580b714ba00a4044805103be36f430c86210baa171c2d9808b043a38247508a451bda00441bf8001000a002412c826d022a24ec149842f151a07241528d4a811736f430d86650c3a19b431085b30c321754014805103be0a3407b87cd1b420a54522826d04b610bc5468d9d011610e4002850f054a0722007c003016a29740478035015e077c05c8dbd0c3218ec2f5864914d608bc7938e5d036a06cc21b8705001e359c12b40b5811e02bc01a8029000601440ef81ed03e2032c0f186af019a087472e80b5045e2f045c98efd1b7902d60f881e3019602d45928051016e057c5e0847d1b79033600181f103c602bc01a808f019607b435780b5164a014406680b7178203de14f854704d103360148bc11b7a186431085eb0b66260c4d38b93177208bc6e582db05ca036c5d340b5801600a402881df007638246ce8f271782087421b8dbd0c42187430d85b30cda19944c18001134e2e4c5dc822f016e0a6c0b282950eae2e9c1fb80f7010204ba047c0af0006023c0f681f103c61abc05a8139164902d61a4810707c606dc0d0821c811f02bc001808f14ba07843578139148a0f8c1ec821d03422b2a047c0af000607bc0f286af011e04e451c408f87c60f6410e81a114b100d6057800303be023c01a80cd03ca02d451483e3006e3a8410e40cd806a02bc047800303be28d401b8ea1043a094c1f18a44806b00d4057c00303be02bc0f881e31b6a2ed2057c00303be02bc0f28db514a902be0ef8db51569023e00181df006a02bc05b808f016a28d41108a44816b000c0ef81e51452088451c40af8006077c05781e515ce28a2057c1df15ce28d2047c035000601440ef808f146a00dc05c8ea1043a1dcc2a381db14d5023e01a800300a2077c22881e50dce28a430d86650ee602e47608a4a806b000c02881df15be07c40f1803715ce2ecc5e081b31d421dcc10e8b930a8e121401a830f1649000e0ef80af1b6a36fc0f9800315e62b9c3b980371b6631543b28bd11d42086424282110a8e00d418780b4800707cc62a81a70eca02bc0f98ba1008226c40ef8db51b7e079c0128455045a36f430c86210c3a186c2ea85c70b6619b4332808f025a02d46ce8e09087208442a3829b1b4210b414a842f086211fc2408c0109fa143c2ca82a50392000c06685e2800716cc0008003056e022c0ad815d0bd2179c03681910aee144c09041a7811207cc5d080af03be36d46df81e718aa36f430c85eb034e07ac5e886a1037d07ae0ef81b3001e06d421b8f27016a39740f98705042a07ac13f873505b6) (ReplayFast.packedGroup 6 0x1a601c805f02e6052c02780be80bf045403a80ff010200641de84290172013c00a80cb017a1ed402f887d131601a208ac08100ea10940ca81810332006408a8037011504560408075084a06540c080cf846a218205cc0b9025a0e641de84ad019d03fe03a8081084a2ec43188015022a1094214801901fd045603a842501022ec411a863081ff21ac18f82af1d2238545fa80fe80eb0454019804f002a01d208ac04f01d319a41b640cf85461bcc1e540ab80aa02ca03ac50908be204202fc9e512bd013e00a804f08321094213805f00ea035425884cd00ea035421a834d002a21f402784250832109c02f80ab073a033c0a08081018e03a4079c2c101cd03a603a80d5009e109400a8419084e017c055839d019e10d41a6887d096211ac0a08e170102197c06384cd01a31b6407340ab80ea035421a834d009e109c00a841900a6045443e84251c2e017c3f481410102006474180bd01961ed415e895f0896031c050c1fb01a101d60278419002a109c040819302960454006804b027a01d41fb8147086e0b5c0dc40758102064c0278427002a10640a58115009604f4006834f084a017c0ca81410142015416080e70a12031a02fc16706b602bc0a58540809f013c02f8195072e059a02fc08100be060406a82e70305017e0278429002a052c0a6805f06b61504057405f8102064c0278429002a052c0a68115009604f4160800d069e02e41da8119009e10a400a814b029a04541ac83950102064c025813d058200341a780b91c2e017c22480f30156074415f815c80bf013c1ca83b50102064c21480150296053408a804b027a0b04006834f01720ea400c84391b56041416b850903a21c6c0b5404f80be013c366881f069e0d340ca8149029a003421b83870741017e040801901d204cc02584871d7e10f402f8181030600b411a808a809f0b04215857d1c7a020400a807500a6013c0a680b902360e8c6a381198a0e046208dc075009e014c0a680b9058238f4040801506b621f408c407586ba0d8421e805f002a0d8443e843f06ba04d4160842b0af238f40408075073a21641e4811983a2039e00c80e7027e2392074c42b0af2020409e8e331bc204942fa8ceb19e210f421f83a102ae10046c84081802a006409b81390236382c2848081032a05c40b6814b029205bc0a686b70172046470b895f01d210ac2bd845f04261ac43ad815481d3385c0b7814d029605c400a85090852003c1de8395025e025c22f821301d2338c66f8ccf07a21b6208cc08102de052c7058137017f00540af40818236046406680bf02ce02020afc50908be084c1b94081826e382c040842506d9020600c81190236033404080bf002a382c0bf8e3d0a12015422f821f02be311a0bfc0190232046c06680bf027204dc1de819b02eb382c09b805508c102066e9840d088602020b5c509049e039a04ec06700c20272073c8e711ca039c3a2416780a60d72069c1a501a5057616988a282570f6c0ae8b3907a604aa0b2c4b31a71057e0e0865882bb0f6c1ea83e11899002e005824880ff002c03f40e38016038a0adc00b04c901ee005807a82af002c6b8414f801626f20a3c00b04d5050600583f2825f002c11e412d801624b2090c00b044d045600587ea820b002c49040ff8016083207ec00b123903de00587ca81e7002c28240db80161e8a06ac00b0d39033600587c28197002c6db40538016014a064c00b100102f6005898e8173002c13e40b780161ab205ac00b09b902be00588348157002c2754091801603ca046c00b0b1901d6005819e80ab02dc02a80190121015605780551c02167c02ac05500320b0406d899f0156023430785f100ea1d3c05e80b9016a033205cc0550032267c03a874f017a02ac046860f0be2036c160872b016b03241504075802a01d2055c0af00ea006417d830d0e9e395c05c408d80ea005405a805501b602bc00c82c102ce0ccc0d2874d0e9e1d2c4a8872b011a02ac39c40b9817209bc39c40c980ea02bc138827301960c540a74075803202dc4cf80750191032e06a8738815707d40d781ad03b901d603a85430a1201d402a8543027202aa05ec4f7019609bc3a640ab88be02ac085812a80eb02d405780f700ea0c5c29b80bc80eb006407b8075015e1ce413785dd11a103de07b8075109e235447d81a30f72183c2fd80fd00321d3a07ec0af040a02d434b8d85037a072c0ca88c9031209c417b85791c01035613788d080eb035403a80af0032036c39585dd019903de160805480eb068c161801904e60c0c0a080af0472014407b80fd0e9a145468787b91d320ab40c786130c1606f42b7852f0c5e1804738874905be1d0c03a838d0752125207ec141060603dc13980af01fa182c30082df1b1e0b840fe856d055606f434b824d04960f9c0ca826f0e3a23ca07ec27302820c0c07b8e6d0f7223ba07bc2730bf217dc301860b05c215a419940d591f6068c18181410b2e0b3c199860f0c1617ec30080d51192036e05a82d700a9035605782731d320b7c0de81fd00321a5c3a740cd84de2312064c7af04de1b6a04ec00b102d015605a80c10192027409b8019077a382c066805506d903360fd80b4815702ac47240cb98ce22a2064c09d015e006404880b5001639c40e68d7f040e190c06281ad1a49027600c8091016a02bc04e83bd1afe)))) (q (q (ReplayFast.packedGroup 6 0x4dc59b8c451e0e303203ecb9d188a0b040de81fb17fa01f46238277006630b203ec2c1037a07ec03e8bfd054e0a3c7548c2d06ce30e40e1889280fb116c7548c2d07b2328c621400f801e179c120407583f2041c0278094805f00bc08e4073889a0d1c41f4067876223da02fc055165d01761f18c32801717d4005405b8a9e1554046405980d21ec402c877b0f5a144c64f80d30db501663d8859700b61eb4289805500321b6c0d283370c1e184c32086870b7201a4292805f00b2019c3d2811f1c52389c02e87ab06a60dac1d283570f1d019e02f82d70776019c02d8055069e242202fc7b10b2e016c3d6851300aa006436d81a5066e183c34380690a4a1904039836f1c4e017a039c7b100d2015402d859700321b6c0d283370c1e1904039805f8f4a0b5c4d2805f1c16385c0b440738f5a047c713805d06a603a2034c05500b61ec42cb80190db6069419b860f0d0e1eb42e587ae80b7016c3d8405f8efa382c4af405d993e1b6c02a83a9076a02c43d5405b859e1e62029c0271175013e22d8da88087377c6ee88610139003e00785a0807b0dd4537402d875e1f44372400b82e6002a014c0131175009e03b80790195009675f83970005003e01483c7041e015400784f1007a15d42b9856b084223b447784730e4a095200ec0130d21003e3348027009e00a400c800f003a24f44f983e1008e257200ec00f003200a4013804f07ba016c0238944801f00a4016801d004a0da4021804f001e017c02a89b4801f027c50d8053001e282a021c04f1402017c503402d809e027c4fd802913e621dc4f5801d010a003c4f3401d803200a404f8027009e107c00e893d13f627cc48c8545005a21dc4f5807d0dba088c4f381590826193c2d1804310de25e2016c01d123200a44f9804f07c218e200ec029009e00741ee805d00b5007603480190052007448f802d008e258a016c0291436027c0158053141601f436e8a0106ce286200ec069009e01cc015805f124e013c015805f144200b4027802b00be0d9c503804b026604ec05b89d1003a0a7407585d280e70064034804700aa2552034c04f003200a4013894b128a243c1ee840f0b8a01a4327802b0b4621bc4998043110d017e22b805e80d3013c22b80271296251402fc2290b89014e77783788053109404f402780a6013c250802909ea15140348511004e382c29140278a8a01a428883e1082a194c3338ec9099e009c14f803f045e0fe2013c3e100e6127c2a284150ca6199c76484cf010e124432a867f02c2009c229868101ca10c426f867504c208644ed83f88053014c02784a100ea017c01484470112107c210834907c602041f8890080eb014c02784a10052111c22984230a4603e403a83f9045a151c13c87cf093d01d607c817a805300a402fc6690a2100a6014867880a7013c03a80a9005219e4050804f00ea022c054802908a60d2c30e86530b8a18642d1805f00a6109450083690086247c080897c80bf00a4229834b0c3a194c2e2805f084a282a054c6690151028602a89a88087108c21080428117022c21280a08117013c1ee83d307c2022c4f88e0b12c1022e03a804f0a8a19a4210895d1da2080c478408586de27da039c0730846107c042407580ea19a44fd408590f2022a03ac04f08ae02e450380bd142e014c507805f00ea0f744b48dd314363b4421f83f501a9014e1c8835d010a014a05ec04f07ae0f0c2d384250c3a153450d40b986ce2882054c0551339028602a89ac813f015428b408b883e1042040c4b9093e144422b807587c6017a034c41f0a9a0f74383405f86f6189478e405d826e247a02dc3dd07c6258a027c0551371012674180fc802719a402f80150102013c03a8019085203fc05c805b076a01a404580a10efa049c2128013019e0272009c05f002a02040278075003210a407f80b900b60ed4034808b01421df404f842500ba037c0098173009206346f785871e31028600c813b05ae14244c5833508c1022e034805f00ea016c1da8019085203fc05c8425010200540c087fd0a12262c04583811e3203cc04080190efa21bc6f7408b810201d400c842901fe02e400a84250a12262c0c0819500d2049c02d83b5009e17641d380f30efa0274234406980ea016c1da8019085203fc05c8081002a14244c580d080bf00540408075084a017c0c3853f0301017e03a805b076a0064027808100be049c05b8add134a06c4230405f80321b4402d807500d20e6402f8133013a037a02fc07500b60ed400c804f085203fc02f80b90102112c2128069070217341d786d1096e00dc0458135014101a602d8019009e146c359405f818a17644318d910242059410d405b803201d41de805b0852380202dc075084a03fc0408019077a10a405c801500be06040a58069058204ec284805b134a0574060812a80b7005404080750032142421480ff0172016c334898a80b701a409d808100ea109407f81170032097400c8075085203fc05c83a9002a02a405e805b0fb61fcc3fa88b30fdd02f628487590eba04a407040a98a12117c5424069810201d4212805f19d6060408a80ff003210a405c804f002a3784019809d0a12262c284845f10ae1f9c47388a305a232a202fc11500ea109407f8081022e006421480b9002a00e402f8193029605cc034809d0a12262c178825d0151) (q (ReplayFast.packedGroup 6 0xa5c39a803d0589002e00080d31b7210d400540398cd20004056401d845e007200bc0550042011401c82531aae00b401c823508b6244400a80dd0b3a101400b80c8808b00e46ab8425000212a201cc03704a6015401080450072031c0318427028202ca022c34f0dbd010e334800101323152019c0c10cd20154009803300ca08d401b8231014e1cec052807905ea09ec3b840338cd221042cf873b0026002406080af003500be2128740803b0b940444019824e04f4004c139026e004c004859f0cd2022c70b802f004202ac32e842508be023c05d40098012004c0ba8019029d002600e8e0b026e01f4010800901861c9c3654009805213e40338008803702ac246801b084a01640b080bc805f1424019802f0122021413140339dbe0be434885090b361c9c0198e0103b100ce2cd8e0104c606b4784809e806319a4254402b819625041f185a48053001c1d888a8804f1b640a9848d016e02541478eac804b00040fd401980320232007c0190da1002600c874c800f006438f400580321d22000c055000a00043348137084a109c010800710fa121c0554007818e05040554005800210940008669000a154c2ac807b015500160028669027604dc02a80330155001600c80270051000602a80c10012314409b80010012313c09d8c0f000a00c4030866900861b24022837100ea001c01680250e59001e2288af116761b9c310861b0cca001c58587fb04322f3c2ed804d1219001e59d816318420a640034009800a010c02281370202012403483df00621fec0258bd115c205840158009001d012e0188b0b04320f7c19c81a900962bcc56d8af508a21b9c23184850c32186c2e4866509a6126c2a1850c80970f7c0b080710e2a003c62a4049800a00c40218137008a116c0808ad9167a2cfc590846300921fec595843309a6142a024c137008601a2007c451018a0ba2002c031000201843348043026e1b240228c31026e00045998aef02c230cc35d81330062003c00280eb01de03b403f8c2f0d7a2fea007c7fb179a30d436185d7009a0272002c13716662bbc0b0813b18121aec60b8299021a16f42e085bf0baa16bc2ff8d81000204dc599813b1812305c14c8c3302022e6c2318aef03be006477a80b10dae086423981a506fe30d416a800500de01b425d82a9001e0712021c045000204ec09b803100323bb40138043014500ae015810f09a21874373864b18a9011609b866901a10006080800100aa00c40dc84391d4601ac0228019100a04cc09d810100960b1c04b865f117201240c28179017d012e6da8019100a19ea019c0330062012c13a8053090e119c235809b0d9e016c15c87890041026e265887d109e17b404d88a880a7132c03480a10086014a050c019100900ee01d80a0810f2e4401f845b1406021a053c4cb084a217464f8015014d02de05b8c6f18d60dbc54340d38032029e11a80a68017118400584a8808f08d400c80a700323bb411a8047007e01540be80d18dbe0082067c05118062ba41128bc68197014437e40c584323bd2060c6690182167c263870f0155017e24c894f00bd030609b803300aa00840318425006604dc01080550182253c01640c18b3e0ed42128033026e008402a8c9f1c021bcc001802c801b07d400640bf8cd2308c3918c18817b222440483750c8d02e607881aa8163004c3d040738b4a147c350405f80e6017a054c4a30b2a131200bc011002e029600c80a28143004c784407b809601ea010c02111ce228c16780e680430084473805504c6210445186f7059e19a4484402191ce23a464f8745114622cc47040078152171c08883e3005624a40508021021a03ac00383d90b5604044a78c7d174a1f5c0188c5f03d202c2050c04f0b8e044405280b90056171c0868009022216cc05080bd1b650286083834900aa028402a83e31c9231642d2878d184e2bdc1168e48817b08c411a86bc814b041c1a480a4817300ac2e3810d01d6001c004811107b20f8c49485b30b56041c1a481df015202e401083cd09de07dc0638bbd08c63b645f8805107b20f8c1a480bd1a2e1f947248688817b0f8c083836709dd02e605481df0056171c086800702220f6449485ab03f207dc018804f034202c663e8bff174a317c2318ed917ae1fec1968c6480ff01fc0ce40a98b8e04440158929021a02a407583d9009e253c05840b7816e1c6454640b786d20dd463a40b195160dd463e40a987b20f8c0838021079a13bc1ba8acc814b0154063402f802600ba006c0fb001a1a7a050cad915ee0f8c577405d98ae017459e408d872e0ef2045c66912bd01de116825080cb327c0538055006e327c2658065008e00540dd8ee1036610e439d886b1aea02944658077011a05f478d80f702b6022a046cf39092e0a245e582670119019633480648117022c79d82b5056607ea032cc9f0da2132c032815b010d021664f8084813f161c145409d844a054204ac09517122dbc1e88b84812b1dbc1ef887a811b211c081881281173bdc0ea406980aa058c0c3806881130c7c00a831c80a7006402940878e2e12a2042c4ad09561bca040c055184501f602a807580ea19a42764075827600cc6068137166e30b4622803100ea2ff403e8c4704ee03645ce407d981a04dc59b807508b600c40dc8f0500f901d609b8b370102311c03a8ea28103) (ReplayFast.packedGroup 5 0x4600188ad001a1664003826f000a00443ca860f0c221a1c339847304aa15c4010885f0a4100461898007001a09bc002800308e6004c184827b1cce1a1405486710d0e1e7c37f8608800b0ec4003400380221094001859d03ad000e001801504060064160802100b2068c00e80048007167400c813b0272004400a8023008e116400d8459072a0e5c00180e3134a008401c80948033000400486690b3a00646f08e33027a048c00f8551009e000c06d802700be008200fc0090cd2167400f8020804700d4008401f8aba209c0e8401d80aa00740a1860f001a22ac44e88a4803b015444f818b005d001602a800511d623d40a288a68023000400a80090cd2008402c8177021600a403e400f8432003c1298011027204c41c986b51c963c9c21b80250562012c0664011801e04dc008800f04a6041c00f4011801e225c1298051008600ac1168770801f086401f801104323b8477a80510086003c00e80130065003e0088219001e39747708ef500460b5c0288daf01121eec19285570aa2021c48480b50209008e028868c8023000410c803f00a200c402880630041003e00880470002004401b80510062109410c8323001e1adc0c140118022008c015c0510cd20122011c0510086000411686690ee100760288083045a2b62008c0010046007c02882c1002219a400e805d018e00ac3c6803b10e207ec1ba836f1c2e30a201dc04d14e9008e000801f08b61174028801d00ba3c1c056401f8002086400f8edf0021007e00082190582007c7258f27007604c4009843703f6053c02580730b4a17bc067401f80a219a40008056803b007c02880230d460074026402380a219a4011801f0086014c6de86210b8e044c1ba86a1003a3002029caf31e0e2bda026ca6f0f222a1200fc0510cd230cc0658c37003a147c2f78bfa8023014410c845b161636bc01f804f0022007c016804d01962bbc5998c3117f60a3c07681130b7a17ac3118637129e30bc51180b918560b6c6e5402d994600b2026c051043200fc02b805100860864585801f0c9618842e3804f022629bc1ba8c008097090c0e940498002250a019c0510432250c03b8770805300cc01440278066009a022c03300d1010601980e6807b00cc04940398066110201ac033048d00be01988f6801b00cc454400b8072000402b84a9053a0a7c34687710086248c00586bb128600f400e800d008229d45e68c33173600d43318ec9005d00d623185d501ea071c01a8c2e8083250c19c8d6f0c3218842d9804515021a845d08bd100823ae40848632808b35bc30c833900860dd43cb8a4d0d4606a40ed848508c613ca01ec03900ae))) (q (ReplayFast.packedGroup 2 0x6bc6d7802d05820102006c00500221164027800103f6385c00640118012001402a8669001500362468169051e02da003c0030a1100164558013001a001400a800708e60044137801904161e6c189819705e618342b7867d07da22ba00cc00711621e7c18980d6802b0044003800d04de000c45a820b1179) (q (ReplayFast.packedGroup 1 0x42c005400180020c92005c0010079001e3c38001800e00240008db5000a01540054001801201540068017000200c42128044801b01540088459001a) (ReplayFast.packedGroup 0 0x28013000600041a28081000a004c0018345000200240078083000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20638 : (runProg 6 (evenMask 217) (s20638,get4 s20638 0) p20638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h38 h76 h82 h88 h90 h96 h100 h102 h108 h112 h116 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u106 := (R u112 (R u108 (R u76 Z2281 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s20638 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5318 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z6587,Z1046,Z1046⟩,⟨(R Z2344 u111 111),(R (R Z7498 u88 88) u116 116),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3589⟩,⟨⟨(R u65 Z233 65),(R Z5491 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1280,(R (R Z6803 u88 88) u116 116),Z1280,Z1280⟩,⟨(R u49 Z2705 49),(R Z7631 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3854⟩,⟨⟨(R u65 Z450 65),(R (R Z5838 u106 106) u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1504 32),(R Z6979 u116 116),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2989,(R Z7763 u116 116),Z2989,Z2989⟩,Z4796⟩,⟨⟨(R Z719 u80 80),(R Z6286 u118 118),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1918 u102 102),Z7157,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3253 127),Z5072⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5350 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1084,(R (R Z6703 u116 116) u118 118),Z1084,Z1084⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7518 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3641⟩,⟨⟨Z294,(R (R (R Z5551 u38 38) u90 90) u102 102),Z294,Z294⟩,⟨(R Z1310 u18 18),Z6829,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u63 Z2814 63),Z7651,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3882⟩,⟨⟨(R Z536 u12 12),(R Z6018 u116 116),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z7054 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z3092 u44 44),(R Z7820 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4818 u90 90)⟩,⟨⟨(R u15 Z760 15),(R Z6370 u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2025 u111 111),(R (R Z7317 u88 88) u116 116),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3317,(R Z5112 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5417 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u31 31),Z6739,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u113 Z2532 113),(R Z7545 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3719⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1394,(R Z6853 u116 116),Z1394,Z1394⟩,⟨Z2875,(R (R Z7685 u116 116) u118 118),Z2875,Z2875⟩,(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u15 Z621 15),Z6075,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7094 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3175,Z4848⟩,⟨⟨Z935,Z6434,Z935,Z935⟩,⟨Z2084,(R (R Z7395 u116 116) u118 118),Z2084,Z2084⟩,Z3415,Z5196⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z5445 u38 38) u102 102),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1192,Z6778,Z1192,Z1192⟩,⟨(R u49 Z2597 49),(R Z7575 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3799⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R (R Z5796 u38 38) u102 102) u106 106) u107 107),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1470 u31 31),(R Z6932 u88 88),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2946 113),(R Z7727 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4765⟩,⟨⟨Z689,Z6147,Z689,Z689⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7125 u116 116),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z3226,(R Z4891 u107 107)⟩,⟨⟨Z975,(R Z6526 u118 118),Z975,Z975⟩,⟨Z2155,Z7437,Z2155,Z2155⟩,Z3524,(R (R Z5238 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5324,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1053,Z6603,Z1053,Z1053⟩,⟨Z2354,(R Z7502 u88 88),Z2354,Z2354⟩,Z3613⟩,⟨⟨Z247,(R Z5498 u107 107),Z247,Z247⟩,⟨(R (R Z1286 u81 81) u90 90),Z6809,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u113 Z2738 113),Z7636,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3861⟩,⟨⟨Z465,(R Z5872 u124 124),Z465,Z465⟩,⟨(R u32 Z1511 32),(R Z6989 u116 116),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z7768 u118 118),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩,Z4800⟩,⟨⟨(R u15 Z727 15),Z6306,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z7167 u116 116),Z1923,Z1923⟩,(R u127 Z3259 127),Z5087⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5382 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,Z6715,Z1091,Z1091⟩,⟨(R u112 (R u108 Z2497 108) 112),(R Z7522 u88 88),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,Z3668⟩,⟨⟨(R Z298 u102 102),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1349,(R Z6837 u118 118),Z1349,Z1349⟩,⟨(R u127 Z2837 127),Z7659,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3886⟩,⟨⟨(R u79 Z550 79),Z6026,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7067,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z3127 63),(R Z7837 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4825 u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6379 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2030,Z7331,Z2030,Z2030⟩,Z3326,Z5137⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5423 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,Z6747,Z1174,Z1174⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z7553 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3735⟩,⟨⟨Z353,(R (R Z5624 u38 38) u102 102),Z353,Z353⟩,⟨(R u32 Z1401 32),Z6870,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7693,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,(R (R (R Z4596 u38 38) u102 102) u106 106)⟩,⟨⟨(R u79 Z646 79),(R Z6094 u118 118),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,Z7107,Z1712,Z1712⟩,Z3196,(R (R Z4871 u38 38) u102 102)⟩,⟨⟨Z943,Z6454,Z943,Z943⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z7399 u88 88),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,Z3430,Z5207⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5453,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u32 Z1199 32),Z6784,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u113 Z2633 113),Z7587,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3816⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z5801 u38 38) u102 102) u106 106),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1481,(R Z6946 u88 88),Z1481,Z1481⟩,⟨(R u113 Z2955 113),(R Z7732 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4770 u90 90)⟩,⟨⟨Z694,(R Z6163 u118 118),Z694,Z694⟩,⟨(R u36 Z1822 36),Z7130,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u63 Z3232 63),Z4897⟩,⟨⟨Z979,Z6538,Z979,Z979⟩,⟨Z2295,(R Z7450 u116 116),Z2295,Z2295⟩,Z3542,(R (R Z5282 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5328 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1071 u81 81),Z6631,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z7509 u88 88) u116 116),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3617⟩,⟨⟨(R Z273 u38 38),(R (R (R Z5512 u38 38) u90 90) u102 102),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1292,Z6817,Z1292,Z1292⟩,⟨(R u113 Z2745 113),(R Z7641 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3868⟩,⟨⟨(R Z482 u12 12),Z5966,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u32 Z1515 32),Z6995,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z3018,Z7781,Z3018,Z3018⟩,(R Z4806 u106 106)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z6338 u116 116),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2004,Z7296,Z2004,Z2004⟩,(R u63 Z3266 63),Z5099⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1108 82),Z6721,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u49 Z2518 49),(R Z7527 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3689⟩,⟨⟨(R u15 Z309 15),(R (R Z5560 u90 90) u107 107),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1369,Z6842,Z1369,Z1369⟩,⟨(R u127 Z2849 127),(R Z7670 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4016 u38 38) u102 102)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z6038,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z7084 u88 88),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u127 Z3151 127),(R (R Z7852 u116 116) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4832 u107 107)⟩,⟨⟨(R u82 Z906 82),(R (R Z6391 u88 88) u116 116),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u36 Z2049 36),Z7346,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3378,(R (R (R Z5163 u38 38) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5430 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),Z6767,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2544 49),(R (R Z7562 u88 88) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3745⟩,⟨⟨Z372,(R (R Z5677 u38 38) u102 102),Z372,Z372⟩,⟨Z1409,Z6880,Z1409,Z1409⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7702 u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,(R (R (R Z4616 u38 38) u102 102) u124 124)⟩,⟨⟨(R u79 Z657 79),Z6110,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7114,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3210,(R Z4876 u106 106)⟩,⟨⟨Z951,(R Z6487 u118 118),Z951,Z951⟩,⟨Z2141,(R (R Z7408 u88 88) u116 116),Z2141,Z2141⟩,Z3464,(R Z5215 u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5476 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R Z6794 u88 88),Z1235,Z1235⟩,⟨(R Z2645 u116 116),Z7596,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3828⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5806 u38 38) u102 102) u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1495,(R Z6955 u88 88),Z1495,Z1495⟩,⟨Z2965,(R Z7738 u116 116),Z2965,Z2965⟩,(R Z4782 u124 124)⟩,⟨⟨Z704,Z6242,Z704,Z704⟩,⟨(R u36 Z1830 36),Z7136,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u63 Z3241 63),Z5057⟩,⟨⟨Z989,Z6547,Z989,Z989⟩,⟨Z2326,Z7478,Z2326,Z2326⟩,Z3566,(R Z5295 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5339 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R Z6691 u116 116),Z1076,Z1076⟩,⟨(R u112 Z2378 112),(R Z7513 u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3632⟩,⟨⟨Z284,(R (R (R Z5523 u38 38) u90 90) u102 102),Z284,Z284⟩,⟨Z1300,Z6822,Z1300,Z1300⟩,⟨(R Z2777 u38 38),Z7646,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3876⟩,⟨⟨(R u76 Z486 76),Z5991,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1536,(R Z7006 u116 116),Z1536,Z1536⟩,⟨(R u127 Z3057 127),(R Z7791 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4812⟩,⟨⟨(R u79 Z751 79),(R Z6358 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2013,(R Z7309 u88 88),Z2013,Z2013⟩,(R u63 (R u32 Z3273 32) 63),(R (R (R Z5106 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5401 u106 106) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,Z6732,Z1129,Z1129⟩,⟨(R u113 Z2527 113),(R Z7532 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3701⟩,⟨⟨(R u79 Z334 79),(R (R Z5571 u90 90) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1389,Z6847,Z1389,Z1389⟩,⟨Z2859,(R Z7675 u116 116),Z2859,Z2859⟩,Z4256⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z6054,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7089 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3162 127),(R (R Z4840 u38 38) u102 102)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z6399 u88 88),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2066,(R Z7374 u116 116),Z2066,Z2066⟩,Z3397,(R Z5190 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5437 u107 107),Z141,Z141⟩,⟨Z1188,Z6773,Z1188,Z1188⟩,⟨(R u113 Z2575 113),(R (R Z7566 u88 88) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3763⟩,⟨⟨Z380,(R (R (R Z5790 u38 38) u102 102) u107 107),Z380,Z380⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z6887 u88 88),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u49 Z2927 49),(R Z7715 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z4756⟩,⟨⟨Z671,Z6126,Z671,Z671⟩,⟨Z1810,Z7119,Z1810,Z1810⟩,Z3219,(R Z4884 u106 106)⟩,⟨⟨(R Z966 u81 81),Z6507,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2145,Z7422,Z2145,Z2145⟩,Z3506,(R Z5223 u90 90)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5482 u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,(R Z6798 u88 88),Z1260,Z1260⟩,⟨(R u36 Z2667 36),(R Z7615 u116 116),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3832⟩,⟨⟨(R u65 Z441 65),(R (R Z5815 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1500,Z6970,Z1500,Z1500⟩,⟨Z2981,Z7753,Z2981,Z2981⟩,(R (R Z4790 u38 38) u102 102)⟩,⟨⟨Z715,Z6255,Z715,Z715⟩,⟨(R Z1892 u38 38),(R Z7142 u116 116),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u127 Z3248 127),Z5061⟩,⟨⟨(R u82 Z1010 82),(R Z6562 u118 118),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2331,(R Z7490 u88 88),Z2331,Z2331⟩,Z3574,Z5311⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1048,(R Z6590 u116 116),Z1048,Z1048⟩,⟨(R Z2345 u111 111),(R (R Z7499 u88 88) u118 118),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3591⟩,⟨⟨(R u65 Z237 65),(R Z5493 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6804 u88 88) u118 118),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u49 Z2706 49),(R Z7632 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3858⟩,⟨⟨(R u65 Z452 65),(R (R Z5850 u106 106) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1506,(R Z6980 u118 118),Z1506,Z1506⟩,⟨Z2990,Z7765,Z2990,Z2990⟩,(R Z4797 u124 124)⟩,⟨⟨(R Z720 u80 80),Z6290,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1919 u102 102),Z7159,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3254 127),(R Z5074 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5354 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1085,(R Z6706 u116 116),Z1085,Z1085⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7519 u88 88) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3642⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z5552 u38 38) u90 90) u102 102) u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1312 u18 18),Z6830,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u63 Z2815 63),Z7653,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3883⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z6019 u116 116),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1550 u96 96),Z7057,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z3094 u44 44),(R (R Z7830 u116 116) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R (R Z4819 u90 90) u106 106)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z6374 u88 88),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z2027 u111 111),(R Z7319 u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3318,(R Z5114 u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5418 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z6741,Z1167,Z1167⟩,⟨(R u113 Z2534 113),(R Z7546 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3722⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5619 u38 38) u102 102) u107 107),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1395 32),(R Z6854 u118 118),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2878,(R Z7686 u116 116),Z2878,Z2878⟩,(R Z4419 u90 90)⟩,⟨⟨(R u15 Z622 15),Z6079,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7095,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3177,(R (R Z4868 u38 38) u102 102)⟩,⟨⟨Z939,(R Z6438 u116 116),Z939,Z939⟩,⟨Z2104,(R Z7396 u116 116),Z2104,Z2104⟩,Z3417,(R (R Z5199 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5446,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u32 Z1193 32),(R Z6779 u88 88),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u49 Z2598 49),Z7577,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3810⟩,⟨⟨(R Z401 u80 80),(R (R (R Z5797 u38 38) u102 102) u106 106),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1471 u31 31),Z6934,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2947 113),Z7729,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4767⟩,⟨⟨Z690,Z6155,Z690,Z690⟩,⟨(R Z1817 u107 107),(R Z7126 u118 118),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R Z3227 u118 118),(R (R Z4892 u107 107) u124 124)⟩,⟨⟨Z976,Z6530,Z976,Z976⟩,⟨Z2156,(R Z7441 u116 116),Z2156,Z2156⟩,Z3536,(R Z5240 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5325 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1057,Z6615,Z1057,Z1057⟩,⟨Z2355,(R Z7503 u88 88),Z2355,Z2355⟩,Z3614⟩,⟨⟨(R Z270 u38 38),(R Z5506 u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1287 u81 81),Z6812,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2739 113),Z7637,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3863⟩,⟨⟨Z478,Z5915,Z478,Z478⟩,⟨(R u32 Z1512 32),(R Z6990 u118 118),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z7770,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩,Z4801⟩,⟨⟨(R u15 Z728 15),Z6310,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1977,Z7169,Z1977,Z1977⟩,(R u127 Z3261 127),(R Z5088 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5383 u38 38) u102 102) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1092,(R Z6717 u88 88),Z1092,Z1092⟩,⟨(R u112 (R (R Z2504 u80 80) u111 111) 112),(R Z7523 u88 88),(R u112 (R (R Z2504 u80 80) u111 111) 112),(R u112 (R (R Z2504 u80 80) u111 111) 112)⟩,Z3680⟩,⟨⟨(R Z299 u102 102),(R (R (R (R Z5557 u38 38) u90 90) u102 102) u124 124),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1363 u31 31),Z6838,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u127 Z2840 127),(R Z7664 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3988⟩,⟨⟨(R u79 Z555 79),Z6027,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7068 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z3128 63),Z7839,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4829 u38 38) u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6386 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z2036 36),Z7332,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3328,(R (R Z5157 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5424 u90 90) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),Z6764,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2541,(R (R Z7554 u88 88) u116 116),Z2541,Z2541⟩,Z3739⟩,⟨⟨Z365,(R (R Z5636 u106 106) u124 124),Z365,Z365⟩,⟨Z1403,(R Z6871 u116 116),Z1403,Z1403⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7694 u116 116),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,(R (R (R Z4600 u38 38) u102 102) u107 107)⟩,⟨⟨(R u79 Z647 79),(R Z6095 u118 118),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1737 u38 38),Z7108,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3197,(R (R Z4873 u38 38) u102 102)⟩,⟨⟨Z948,Z6455,Z948,Z948⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7400 u88 88),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3452,(R Z5208 u90 90)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5473 u38 38) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u32 Z1200 32),(R Z6790 u116 116),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u113 Z2634 113),Z7588,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3817⟩,⟨⟨Z406,(R (R (R Z5802 u38 38) u102 102) u107 107),Z406,Z406⟩,⟨Z1490,(R Z6947 u88 88),Z1490,Z1490⟩,⟨(R u113 Z2956 113),Z7734,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4775 u38 38) u102 102)⟩,⟨⟨Z695,Z6166,Z695,Z695⟩,⟨(R u36 Z1824 36),Z7131,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u63 Z3235 63),(R Z4901 u124 124)⟩,⟨⟨Z980,Z6539,Z980,Z980⟩,⟨Z2300,(R Z7451 u118 118),Z2300,Z2300⟩,Z3553,(R (R (R Z5283 u38 38) u102 102) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5331 u38 38) u90 90) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1072 u81 81),Z6639,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2371 u48 48),(R (R Z7510 u88 88) u118 118),(R Z2371 u48 48),(R Z2371 u48 48)⟩,Z3618⟩,⟨⟨Z275,(R (R Z5514 u90 90) u106 106),Z275,Z275⟩,⟨Z1294,Z6818,Z1294,Z1294⟩,⟨Z2768,Z7642,Z2768,Z2768⟩,Z3873⟩,⟨⟨(R Z483 u12 12),(R Z5974 u88 88),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u32 Z1516 32),(R Z6998 u116 116),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 Z3024 63),Z7783,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4807 u107 107)⟩,⟨⟨(R u79 Z747 79),Z6346,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2006,(R Z7304 u116 116),Z2006,Z2006⟩,(R u63 (R u32 Z3268 32) 63),(R Z5100 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5389 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,Z6722,Z1110,Z1110⟩,⟨(R u49 Z2524 49),(R (R Z7528 u88 88) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3690⟩,⟨⟨(R u15 Z320 15),(R Z5563 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1370,Z6844,Z1370,Z1370⟩,⟨(R u127 Z2850 127),(R Z7671 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4128⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z6039,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z7085 u88 88),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u127 Z3152 127),Z4835⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z6394 u88 88) u118 118),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z7350 u116 116),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,Z3380,(R (R Z5164 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5434 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,Z6768,Z1181,Z1181⟩,⟨(R u49 Z2546 49),(R Z7563 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3746⟩,⟨⟨Z375,(R (R (R Z5678 u38 38) u102 102) u124 124),Z375,Z375⟩,⟨(R u32 Z1412 32),(R (R Z6881 u116 116) u118 118),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2912,(R Z7703 u118 118),Z2912,Z2912⟩,(R (R Z4620 u38 38) u102 102)⟩,⟨⟨(R u79 Z658 79),(R Z6114 u88 88),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R Z7115 u116 116),Z1765,Z1765⟩,Z3213,(R Z4877 u107 107)⟩,⟨⟨Z960,Z6490,Z960,Z960⟩,⟨Z2142,(R (R Z7409 u88 88) u118 118),Z2142,Z2142⟩,Z3465,Z5219⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5478 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R Z6795 u88 88),Z1236,Z1236⟩,⟨(R u36 Z2664 36),Z7598,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3829⟩,⟨⟨(R u65 Z434 65),(R (R Z5808 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1496,(R (R Z6956 u88 88) u116 116),Z1496,Z1496⟩,⟨Z2972,(R Z7739 u118 118),Z2972,Z2972⟩,Z4784⟩,⟨⟨Z705,Z6246,Z705,Z705⟩,⟨(R u36 Z1831 36),Z7138,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u63 Z3242 63),Z5058⟩,⟨⟨Z990,Z6555,Z990,Z990⟩,⟨Z2327,(R (R Z7486 u116 116) u118 118),Z2327,Z2327⟩,Z3569,(R (R Z5296 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5343 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1078,(R Z6695 u118 118),Z1078,Z1078⟩,⟨Z2384,(R Z7514 u88 88),Z2384,Z2384⟩,Z3635⟩,⟨⟨Z285,(R (R Z5525 u90 90) u106 106),Z285,Z285⟩,⟨Z1301,(R Z6826 u116 116),Z1301,Z1301⟩,⟨(R Z2778 u38 38),Z7648,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3879⟩,⟨⟨(R u76 Z496 76),Z5994,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1546,(R Z7007 u118 118),Z1546,Z1546⟩,⟨(R u127 Z3062 127),Z7793,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4813 u90 90)⟩,⟨⟨(R u79 Z752 79),(R Z6362 u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2015,(R Z7310 u88 88),Z2015,Z2015⟩,(R u127 Z3292 127),(R Z5107 u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5402 u106 106),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1130,(R Z6734 u88 88),Z1130,Z1130⟩,⟨(R u113 Z2528 113),(R Z7535 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3703⟩,⟨⟨(R u79 Z335 79),(R (R Z5574 u90 90) u107 107),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1390,Z6849,Z1390,Z1390⟩,⟨Z2860,Z7677,Z2860,Z2860⟩,(R Z4260 u90 90)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z6062,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7091 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3163 127),Z4841⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z6407,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u112 Z2076 112),(R Z7385 u116 116),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3399,Z5191⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5440,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1189,Z6775,Z1189,Z1189⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7567,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3765⟩,⟨⟨Z383,(R (R Z5793 u38 38) u102 102),Z383,Z383⟩,⟨Z1447,(R Z6918 u88 88),Z1447,Z1447⟩,⟨(R u49 Z2932 49),(R Z7716 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4759 u38 38) u102 102)⟩,⟨⟨Z679,Z6130,Z679,Z679⟩,⟨(R (R Z1812 u100 100) u107 107),Z7120,(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,Z3222,(R Z4886 u106 106)⟩,⟨⟨(R Z967 u81 81),Z6510,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2146,Z7423,Z2146,Z2146⟩,Z3517,(R (R (R Z5226 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5485,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1273,(R Z6799 u88 88),Z1273,Z1273⟩,⟨Z2669,Z7617,Z2669,Z2669⟩,Z3842⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1501 32),Z6971,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2984,Z7755,Z2984,Z2984⟩,Z4791⟩,⟨⟨Z716,Z6278,Z716,Z716⟩,⟨(R Z1893 u38 38),Z7144,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3249 127),(R (R Z5064 u38 38) u102 102)⟩,⟨⟨(R (R Z1021 u88 88) u116 116),(R Z6563 u118 118),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2339,(R Z7491 u88 88),Z2339,Z2339⟩,Z3575,(R Z5313 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5320 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1051,(R Z6591 u116 116),Z1051,Z1051⟩,⟨(R Z2347 u111 111),(R Z7500 u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3593⟩,⟨⟨(R u65 Z238 65),(R Z5496 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z6805 u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u49 Z2707 49),Z7633,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3859⟩,⟨⟨Z455,(R Z5851 u106 106),Z455,Z455⟩,⟨Z1507,Z6982,Z1507,Z1507⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7766 u116 116) u118 118),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,Z4798⟩,⟨⟨(R Z721 u80 80),(R Z6294 u88 88),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1920 u102 102),(R Z7160 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3256 127),Z5076⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5356 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1086,(R Z6707 u116 116),Z1086,Z1086⟩,⟨(R u112 (R u108 Z2491 108) 112),(R (R Z7520 u88 88) u118 118),(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3661⟩,⟨⟨(R Z296 u102 102),(R (R (R (R Z5553 u38 38) u90 90) u102 102) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1341,Z6835,Z1341,Z1341⟩,⟨(R u63 Z2826 63),(R Z7657 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3884⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z6022 u118 118),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z7065 u116 116),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R Z3096 u44 44),(R Z7831 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4820 u90 90) u107 107)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z6375 u88 88),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z2028 u111 111),Z7326,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3320,(R (R Z5118 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5419 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R Z6745 u116 116),Z1168,Z1168⟩,⟨(R u113 Z2535 113),(R (R Z7549 u88 88) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3724⟩,⟨⟨(R u79 Z346 79),(R (R Z5622 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1398,Z6855,Z1398,Z1398⟩,⟨Z2884,(R Z7687 u118 118),Z2884,Z2884⟩,(R (R Z4480 u38 38) u102 102)⟩,⟨⟨(R u15 Z634 15),Z6087,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7096,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3194,(R (R (R Z4869 u38 38) u102 102) u106 106)⟩,⟨⟨Z940,Z6446,Z940,Z940⟩,⟨Z2108,(R Z7397 u118 118),Z2108,Z2108⟩,Z3418,Z5205⟩⟩,⟨⟨⟨Z179,Z5451,Z179,Z179⟩,⟨(R u32 Z1196 32),Z6782,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u49 Z2610 49),Z7582,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3813⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z5799 u38 38) u102 102) u106 106),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1478,Z6935,Z1478,Z1478⟩,⟨(R u113 Z2952 113),(R (R Z7730 u116 116) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4768⟩,⟨⟨Z691,(R Z6158 u116 116),Z691,Z691⟩,⟨(R u36 Z1819 36),Z7127,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z3228 u118 118),(R Z4893 u107 107)⟩,⟨⟨Z977,Z6534,Z977,Z977⟩,⟨(R Z2212 u44 44),Z7443,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3538,Z5244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1063,(R Z6618 u116 116),Z1063,Z1063⟩,⟨Z2367,(R Z7505 u88 88),Z2367,Z2367⟩,Z3615⟩,⟨⟨(R Z271 u38 38),Z5507,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1289,(R Z6815 u116 116),Z1289,Z1289⟩,⟨(R u113 Z2743 113),Z7639,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3864⟩,⟨⟨(R Z480 u12 12),Z5954,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u32 Z1513 32),Z6991,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7776,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R (R Z4804 u38 38) u102 102)⟩,⟨⟨(R u15 Z731 15),Z6323,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2001,(R (R Z7170 u116 116) u118 118),Z2001,Z2001⟩,(R u127 (R Z3263 u111 111) 127),Z5090⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5384 u38 38) u102 102) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,Z6719,Z1096,Z1096⟩,⟨(R u49 Z2510 49),(R Z7524 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3683⟩,⟨⟨Z300,(R (R (R Z5558 u38 38) u90 90) u102 102),Z300,Z300⟩,⟨(R Z1364 u31 31),Z6839,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u127 Z2841 127),Z7667,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3992⟩,⟨⟨(R u76 Z593 76),Z6030,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u32 Z1617 32),Z7071,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u63 Z3136 63),(R Z7841 u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4830⟩,⟨⟨(R u82 Z902 82),(R Z6387 u88 88),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u36 Z2037 36),(R Z7340 u116 116),(R u36 Z2037 36),(R u36 Z2037 36)⟩,Z3372,(R (R (R Z5159 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5425 u90 90) u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z6765 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2542 49),(R Z7556 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3741⟩,⟨⟨Z366,(R Z5650 u124 124),Z366,Z366⟩,⟨(R u32 Z1405 32),Z6873,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7695 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R (R Z4604 u38 38) u102 102)⟩,⟨⟨(R u79 Z648 79),Z6098,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z7111,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,Z3200,(R (R (R Z4874 u38 38) u102 102) u124 124)⟩,⟨⟨Z949,(R Z6482 u116 116),Z949,Z949⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z7401 u88 88),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3456,Z5209⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,(R Z6791 u118 118),Z1201,Z1201⟩,⟨(R u113 Z2635 113),Z7590,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3823⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5804 u38 38) u102 102) u107 107),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1493,(R Z6948 u88 88),Z1493,Z1493⟩,⟨(R u113 Z2958 113),Z7735,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4777 u106 106)⟩,⟨⟨Z702,Z6234,Z702,Z702⟩,⟨(R u36 Z1825 36),Z7133,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u63 Z3237 63),Z4902⟩,⟨⟨Z987,Z6543,Z987,Z987⟩,⟨Z2303,(R Z7458 u116 116),Z2303,Z2303⟩,Z3560,(R Z5290 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5333 u90 90) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1074 u81 81),(R Z6647 u118 118),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z7511 u88 88),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3619⟩,⟨⟨Z276,(R Z5518 u90 90),Z276,Z276⟩,⟨Z1295,Z6819,Z1295,Z1295⟩,⟨(R Z2774 u38 38),Z7643,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3874⟩,⟨⟨Z484,Z5986,Z484,Z484⟩,⟨Z1534,(R Z6999 u118 118),Z1534,Z1534⟩,⟨(R u63 Z3025 63),(R Z7784 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4810⟩,⟨⟨(R u79 Z748 79),(R Z6350 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2009,(R Z7307 u88 88),Z2009,Z2009⟩,(R u63 Z3269 63),Z5101⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5394,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1119 82),(R Z6728 u116 116),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u113 Z2525 113),(R (R Z7529 u88 88) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3694⟩,⟨⟨(R u79 Z328 79),(R Z5565 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1381,(R Z6845 u116 116),Z1381,Z1381⟩,⟨(R u127 Z2852 127),Z7672,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z6042,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z7087 u88 88),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,(R u127 Z3153 127),(R Z4836 u124 124)⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z6395 u88 88) u118 118),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u112 Z2064 112),(R Z7359 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3392,(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5435,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1184 32),Z6769,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u49 Z2547 49),(R (R (R Z7564 u88 88) u116 116) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3747⟩,⟨⟨Z377,(R (R Z5679 u38 38) u102 102),Z377,Z377⟩,⟨(R Z1418 u12 12),(R Z6882 u116 116),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2920 49),Z7704,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4676 u107 107)⟩,⟨⟨(R u79 Z659 79),(R Z6115 u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1770 36),Z7117,(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z3215,Z4878⟩,⟨⟨Z961,Z6494,Z961,Z961⟩,⟨Z2143,(R Z7410 u88 88),Z2143,Z2143⟩,Z3498,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1248,(R Z6796 u88 88),Z1248,Z1248⟩,⟨Z2665,(R Z7602 u116 116),Z2665,Z2665⟩,Z3830⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1497,(R (R Z6957 u88 88) u118 118),Z1497,Z1497⟩,⟨Z2977,Z7740,Z2977,Z2977⟩,(R Z4785 u90 90)⟩,⟨⟨Z706,Z6250,Z706,Z706⟩,⟨(R u36 Z1834 36),Z7139,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u63 Z3244 63),(R Z5059 u90 90)⟩,⟨⟨(R u82 Z998 82),(R Z6558 u116 116),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2328,(R Z7488 u118 118),Z2328,Z2328⟩,Z3570,(R Z5297 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5345 u106 106),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1079,Z6698,Z1079,Z1079⟩,⟨(R u112 Z2390 112),(R Z7515 u88 88),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3637⟩,⟨⟨Z287,(R Z5529 u90 90),Z287,Z287⟩,⟨Z1304,(R Z6827 u118 118),Z1304,Z1304⟩,⟨(R Z2779 u38 38),(R Z7649 u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3880⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5995,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1547 u90 90) u96 96),Z7026,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7794 u116 116) u118 118),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R Z4814 u90 90)⟩,⟨⟨(R u79 Z754 79),(R Z6363 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2016,(R Z7313 u88 88),Z2016,Z2016⟩,(R u127 (R u112 Z3293 112) 127),(R (R Z5108 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5415 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1133,Z6737,Z1133,Z1133⟩,⟨(R u113 Z2530 113),(R (R Z7536 u88 88) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3716⟩,⟨⟨(R u79 Z340 79),(R (R Z5576 u90 90) u107 107),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1392,Z6850,Z1392,Z1392⟩,⟨Z2871,(R Z7682 u116 116),Z2871,Z2871⟩,Z4301⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z6063,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7092 u88 88) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3164 127),(R Z4843 u107 107)⟩,⟨⟨Z917,Z6410,Z917,Z917⟩,⟨(R (R Z2079 u100 100) u102 102),Z7387,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,Z3412,Z5193⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z5441 u124 124),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u32 Z1190 32),(R Z6776 u116 116),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7571,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3769⟩,⟨⟨Z386,(R (R (R Z5794 u38 38) u102 102) u124 124),Z386,Z386⟩,⟨Z1452,Z6921,Z1452,Z1452⟩,⟨(R u113 Z2940 113),Z7717,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4760⟩,⟨⟨Z685,Z6131,Z685,Z685⟩,⟨(R (R Z1813 u100 100) u107 107),Z7121,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R Z3224 u118 118),(R (R Z4887 u106 106) u124 124)⟩,⟨⟨(R Z969 u81 81),Z6518,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2153,(R Z7432 u118 118),Z2153,Z2153⟩,Z3519,(R Z5232 u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5486 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1274,(R Z6800 u88 88),Z1274,Z1274⟩,⟨Z2700,(R Z7620 u116 116),Z2700,Z2700⟩,Z3847⟩,⟨⟨(R u65 Z447 65),(R Z5820 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1502 32),Z6972,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2986,(R Z7756 u116 116),Z2986,Z2986⟩,(R Z4792 u106 106)⟩,⟨⟨Z717,Z6279,Z717,Z717⟩,⟨(R Z1894 u38 38),(R Z7155 u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3250 127),Z5070⟩,⟨⟨Z1023,Z6566,Z1023,Z1023⟩,⟨(R Z2342 u111 111),(R Z7494 u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3579,Z5314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5321 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1052,(R Z6595 u118 118),Z1052,Z1052⟩,⟨Z2348,(R Z7501 u88 88),Z2348,Z2348⟩,Z3596⟩,⟨⟨(R u65 Z239 65),(R (R Z5497 u107 107) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6808,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u49 Z2719 49),Z7635,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3860⟩,⟨⟨Z459,(R (R Z5860 u107 107) u124 124),Z459,Z459⟩,⟨Z1510,Z6983,Z1510,Z1510⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z7767 u116 116),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩,(R Z4799 u90 90)⟩,⟨⟨(R Z723 u80 80),Z6298,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R Z1922 u102 102),Z7162,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3257 127),(R (R Z5079 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5360,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1090,(R Z6710 u118 118),Z1090,Z1090⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z7521 u88 88),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,Z3663⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1343,(R Z6836 u116 116),Z1343,Z1343⟩,⟨(R u127 Z2834 127),(R Z7658 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3885⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6023 u118 118),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7066 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z3124,(R Z7832 u118 118),Z3124,Z3124⟩,(R Z4823 u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6378 u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2029 u111 111),(R Z7329 u116 116),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3324,(R (R Z5129 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1171,(R Z6746 u118 118),Z1171,Z1171⟩,⟨(R u113 Z2537 113),(R Z7551 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3733⟩,⟨⟨Z349,(R (R (R Z5623 u38 38) u102 102) u124 124),Z349,Z349⟩,⟨(R u32 Z1399 32),(R Z6866 u116 116),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2906 u116 116) u118 118),Z7688,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,(R (R Z4592 u38 38) u102 102)⟩,⟨⟨(R u79 Z645 79),(R Z6090 u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7100,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3195,(R (R (R Z4870 u38 38) u102 102) u107 107)⟩,⟨⟨Z941,Z6450,Z941,Z941⟩,⟨Z2109,(R Z7398 u88 88),Z2109,Z2109⟩,Z3420,(R Z5206 u124 124)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5452 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u32 Z1197 32),Z6783,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u113 Z2632 113),(R Z7586 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3814⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1479,(R Z6944 u118 118),Z1479,Z1479⟩,⟨(R u113 Z2953 113),(R Z7731 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4769⟩,⟨⟨Z692,(R Z6159 u116 116),Z692,Z692⟩,⟨(R u36 Z1821 36),Z7128,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R Z3229 u118 118),(R Z4896 u124 124)⟩,⟨⟨Z978,Z6535,Z978,Z978⟩,⟨(R Z2214 u44 44),Z7444,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3540,(R (R (R Z5278 u38 38) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5327 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u81 81),(R Z6623 u118 118),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z7508 u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,Z3616⟩,⟨⟨(R Z272 u38 38),(R Z5508 u124 124),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1291,(R Z6816 u118 118),Z1291,Z1291⟩,⟨(R u113 Z2744 113),(R Z7640 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3866⟩,⟨⟨(R Z481 u12 12),Z5955,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u32 Z1514 32),Z6992,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),(R Z7779 u116 116),(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩,Z4805⟩,⟨⟨(R u15 Z735 15),Z6326,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2002,(R Z7171 u116 116),Z2002,Z2002⟩,(R u63 Z3265 63),(R (R Z5093 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5387 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1107 82),Z6720,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u49 Z2514 49),(R Z7525 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3686⟩,⟨⟨(R u15 Z308 15),(R (R Z5559 u90 90) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1366 u31 31),Z6841,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u127 Z2847 127),Z7669,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z3996 u90 90)⟩,⟨⟨(R u76 Z594 76),Z6031,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z7083 u88 88),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u63 Z3140 63),(R Z7850 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4831 u106 106)⟩,⟨⟨(R u82 Z903 82),(R (R Z6390 u88 88) u116 116),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2040,(R Z7341 u118 118),Z2040,Z2040⟩,Z3375,(R (R Z5162 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5428 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),Z6766,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2543 49),(R (R Z7561 u88 88) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3742⟩,⟨⟨Z369,(R (R (R Z5673 u38 38) u102 102) u106 106),Z369,Z369⟩,⟨(R u32 Z1407 32),(R Z6878 u116 116),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2910 u88 88) u116 116),Z7696,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,(R (R Z4612 u38 38) u102 102)⟩,⟨⟨(R u79 Z656 79),Z6106,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7112,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3209,(R (R Z4875 u38 38) u102 102)⟩,⟨⟨Z950,(R Z6486 u118 118),Z950,Z950⟩,⟨(R Z2134 u106 106),(R Z7407 u88 88),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3458,(R (R Z5213 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z5475 u38 38) u102 102) u107 107),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1202 32),(R Z6793 u88 88),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u113 Z2636 113),(R Z7594 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3826⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1494,(R Z6949 u88 88),Z1494,Z1494⟩,⟨Z2961,Z7737,Z2961,Z2961⟩,Z4781⟩,⟨⟨Z703,(R Z6238 u88 88),Z703,Z703⟩,⟨(R u36 Z1828 36),(R Z7134 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u63 Z3238 63),(R Z4903 u124 124)⟩,⟨⟨Z988,Z6546,Z988,Z988⟩,⟨Z2318,(R Z7472 u118 118),Z2318,Z2318⟩,Z3564,(R (R Z5292 u106 106) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5337 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1075 u81 81),(R Z6667 u118 118),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u112 Z2377 112),(R Z7512 u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3620⟩,⟨⟨Z281,(R Z5520 u90 90),Z281,Z281⟩,⟨Z1298,Z6820,Z1298,Z1298⟩,⟨(R Z2776 u38 38),Z7645,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3875⟩,⟨⟨(R Z485 u12 12),Z5990,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1535,Z7000,Z1535,Z1535⟩,⟨(R u63 Z3037 63),Z7786,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4811 u124 124)⟩,⟨⟨(R u79 Z749 79),(R Z6354 u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2010,(R Z7308 u88 88),Z2010,Z2010⟩,(R u63 (R u32 Z3271 32) 63),(R Z5103 u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5400 u106 106),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z6729 u118 118),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u113 Z2526 113),(R Z7530 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3697⟩,⟨⟨(R u79 Z331 79),(R (R Z5569 u90 90) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1388,(R Z6846 u118 118),Z1388,Z1388⟩,⟨Z2855,Z7674,Z2855,Z2855⟩,(R (R Z4220 u38 38) u102 102)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z6046 u88 88),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z7088 u88 88),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,(R u127 Z3154 127),Z4837⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z6398 u88 88),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u112 Z2065 112),(R Z7367 u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3393,(R Z5180 u107 107)⟩⟩,⟨⟨⟨Z139,(R Z5436 u106 106),Z139,Z139⟩,⟨(R u32 Z1187 32),Z6771,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u49 Z2549 49),(R (R Z7565 u88 88) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3756⟩,⟨⟨Z378,(R (R (R Z5789 u38 38) u102 102) u106 106),Z378,Z378⟩,⟨(R u76 Z1428 76),(R Z6883 u118 118),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2921 49),Z7711,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4754 u90 90)⟩,⟨⟨(R u79 Z660 79),Z6122,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,Z7118,Z1791,Z1791⟩,Z3216,Z4882⟩,⟨⟨(R Z964 u81 81),Z6495,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2144,Z7417,Z2144,Z2144⟩,Z3500,(R Z5222 u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5480 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1259,(R Z6797 u88 88),Z1259,Z1259⟩,⟨(R u36 Z2666 36),Z7604,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3831⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1499,(R Z6958 u88 88),Z1499,Z1499⟩,⟨Z2978,(R Z7751 u116 116),Z2978,Z2978⟩,Z4786⟩,⟨⟨Z714,Z6254,Z714,Z714⟩,⟨(R u36 Z1837 36),Z7141,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u63 (R Z3247 u31 31) 63),Z5060⟩,⟨⟨(R u82 Z999 82),(R Z6559 u116 116),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2330,(R Z7489 u88 88),Z2330,Z2330⟩,Z3572,(R Z5310 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5349,Z35,Z35⟩,⟨Z1080,(R (R Z6702 u116 116) u118 118),Z1080,Z1080⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7516 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3639⟩,⟨⟨Z290,(R Z5531 u90 90),Z290,Z290⟩,⟨Z1307,Z6828,Z1307,Z1307⟩,⟨Z2806,(R Z7650 u118 118),Z2806,Z2806⟩,Z3881⟩,⟨⟨(R u15 Z531 15),Z6015,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z7034 u116 116) u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z3086,(R Z7795 u116 116),Z3086,Z3086⟩,(R (R (R Z4817 u38 38) u90 90) u102 102)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z6366 u88 88),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z2024 u111 111),(R Z7314 u88 88),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u127 (R u112 Z3298 112) 127),(R (R Z5109 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5416,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1142,Z6738,Z1142,Z1142⟩,⟨(R u113 Z2531 113),(R Z7538 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3718⟩,⟨⟨(R u79 Z341 79),(R Z5585 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1393,Z6852,Z1393,Z1393⟩,⟨Z2872,Z7684,Z2872,Z2872⟩,Z4303⟩,⟨⟨Z618,Z6067,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7093 u88 88) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3166 127),(R Z4847 u124 124)⟩,⟨⟨Z924,Z6423,Z924,Z924⟩,⟨Z2083,(R Z7392 u116 116),Z2083,Z2083⟩,Z3413,(R Z5194 u90 90)⟩⟩,⟨⟨⟨Z173,Z5442,Z173,Z173⟩,⟨(R u32 Z1191 32),(R Z6777 u118 118),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2594,Z7572,Z2594,Z2594⟩,Z3794⟩,⟨⟨Z392,(R (R Z5795 u38 38) u102 102),Z392,Z392⟩,⟨(R Z1468 u31 31),(R Z6929 u116 116),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u113 Z2943 113),Z7722,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4762 u107 107)⟩,⟨⟨Z688,Z6143,Z688,Z688⟩,⟨(R Z1814 u100 100),Z7122,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z3225 u118 118),(R Z4888 u106 106)⟩,⟨⟨Z970,(R Z6522 u116 116),Z970,Z970⟩,⟨Z2154,Z7434,Z2154,Z2154⟩,Z3521,(R Z5234 u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5487,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1277,(R Z6802 u88 88),Z1277,Z1277⟩,⟨(R u49 Z2701 49),(R (R Z7630 u116 116) u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3848⟩,⟨⟨(R u65 Z449 65),(R Z5835 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1503 32),Z6973,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2987,Z7758,Z2987,Z2987⟩,(R Z4793 u107 107)⟩,⟨⟨(R Z718 u80 80),(R Z6282 u116 116),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1896 u38 38),(R Z7156 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3252 127),(R Z5071 u124 124)⟩,⟨⟨Z1025,Z6567,Z1025,Z1025⟩,⟨(R Z2343 u111 111),(R Z7495 u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3582,Z5315⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20638 ok20638)
