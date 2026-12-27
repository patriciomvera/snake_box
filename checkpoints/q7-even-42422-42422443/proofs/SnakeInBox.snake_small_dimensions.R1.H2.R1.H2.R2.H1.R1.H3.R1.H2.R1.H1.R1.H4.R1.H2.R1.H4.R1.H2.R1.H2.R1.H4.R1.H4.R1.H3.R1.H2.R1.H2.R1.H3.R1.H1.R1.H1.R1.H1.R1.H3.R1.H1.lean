import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 119856431841296) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513262256791076880) (lf 6375440392) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129722695761) (lf 93463857414180) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740957888517) (lf 3359067) (lf 24740957888517) (lf 24740957888517)) (node (lf 96218744414351) (lf 981870486714220572) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549304248486510676) (lf 6376063012) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16577781975) (lf 129753781469226) (lf 16577781975) (lf 16577781975))) (node (node (lf 1499287) (lf 774708755769425936) (lf 1499287) (lf 1499287)) (node (lf 138001260109979) (lf 1134999473396383784) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 1004423676470984774) (lf 1892515) (lf 1892515)) (node (lf 139105067245789) (lf 15838576728) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778255) (lf 102265520914490) (lf 778255) (lf 778255)) (node (lf 1459212463387459588) (lf 16643981396) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9150666052579048063144) (lf 81366276538380) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3187075))) (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 127555698237606) (lf 9298086833846011674640) (lf 127555698237606) (lf 127555698237606)) (node (lf 1089988771729391762) (lf 6376062984) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679251) (lf 16375513124) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222791) (lf 3539297) (lf 11745222791) (lf 11745222791)) (node (lf 837769598262853778) (lf 7600833269868454576168) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956933029675210) (lf 891817740988891178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955257345633878072) (lf 108863999754296) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959660571) (lf 927831143905607708) (lf 3959660571) (lf 3959660571)) (node (lf 68723570745373) (lf 819749696624312364) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 122609640079442) (lf 6778560549) (lf 6778560549)) (node (lf 9445872513900345131196) (lf 7748515319844572790844) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627507527822) (lf 117658683703382) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15637995717) (lf 7600923349557583544374) (lf 15637995717) (lf 15637995717)) (node (lf 9224444023324234301610) (lf 13153894412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195149))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 6862972516324592599178) (lf 92369446043676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327403610181) (lf 122609640030220) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 120952453791780) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 117659019165736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441861204) (lf 1564752) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 129754989428796) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069837) (lf 94568939520044) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671898615964) (lf 11677630510) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16040927463) (lf 81366276538376) (lf 16040927463) (lf 16040927463)) (node (lf 2105583) (lf 1062964968028831826) (lf 2105583) (lf 2105583))) (node (node (lf 319523) (lf 8855139796094808195088) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 1080969471202164800) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 129749620555788) (lf 15906726061) (lf 15906726061)) (lf 3391773))) (node (node (node (lf 1188972292932182020) (lf 3227987) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 11068532865973856059428) (lf 10469769244) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 103367511432038939215151174) (lf 1004418175557320724) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 138555110105316) (lf 129753513033766) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 136902151184553) (lf 927833888658145320) (lf 136902151184553) (lf 136902151184553)) (node (lf 106390194929471084095537184) (lf 16376127604) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 68727732084845) (lf 120959835799626) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 846764701413228692) (lf 16107044899) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197728441) (lf 113262583201856) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803303) (lf 11945787400) (lf 136905372803303) (lf 136905372803303)) (lf 8658067553)) (node (node (lf 100617059377319) (lf 6862963493724590800912) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523139655) (lf 981902372551442516) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 9932832788) (lf 7584210991) (lf 7584210991)) (lf 3326247)))) (node (node (node (node (lf 155655) (lf 3178809) (lf 155655) (lf 155655)) (node (lf 57728185999397) (lf 138548129792016) (lf 57728185999397) (lf 57728185999397)) (node (lf 63228026216531) (lf 14965571592) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323209296) (lf 11945787428) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9887652997285959254020) (lf 3490139) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 1134992876326518812) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398278219) (lf 12819152934) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 8117414162626811232298) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 837759150552727568) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150619963546) (lf 783720899605282860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 1004418179181199434) (lf 1990819) (lf 1990819)) (node (lf 139105067049149) (lf 134155183489116) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1319055) (lf 963875884313002048) (lf 1319055) (lf 1319055)) (node (lf 1876165) (lf 136353804124246) (lf 1876165) (lf 1876165)) (node (lf 7315742795) (lf 294924) (lf 7315742795) (lf 7315742795)) (lf 3285391))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 1080943082922999824) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933972369477) (lf 129749620613128) (lf 48933972369477) (lf 48933972369477)) (node (lf 7718199347) (lf 1044936275599491108) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 3342691) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 774711501327269928) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 14966734898) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283625) (lf 120958627840056) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107389979) (lf 774711505823563816) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472891) (lf 864785692092792876) (lf 139101174472891) (lf 139101174472891)) (node (lf 16443613413) (lf 1099000918718709842) (lf 16443613413) (lf 16443613413)) (node (lf 9445872510601273245884) (lf 1098981670956761148) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6509830173) (lf 1135026963804553306) (lf 6509830173) (lf 6509830173)) (node (lf 15570878660) (lf 864793388674187322) (lf 15570878660) (lf 15570878660)) (node (lf 68727060930661) (lf 14764703756) (lf 68727060930661) (lf 68727060930661)) (lf 3326221))) (node (node (node (lf 4765048839) (lf 3244363) (lf 4765048839) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 7895963154052764991516) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995510293) (lf 134155384815628) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389332) (lf 1044956066809085988) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 3482023) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 138549740404776) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 14966997074) (lf 14832853149) (lf 14832853149)) (node (lf 8255135803) (lf 13154058308) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 1135001675037114412) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 105565330604086) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 294920) (lf 16040911047) (lf 16040911047)) (node (lf 2056431) (lf 1098999263142838360) (lf 2056431) (lf 2056431))) (node (node (lf 1400995) (lf 6715371526736136437776) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 981897974504915022) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 828743699055018004) (lf 16980517101) (lf 16980517101)) (lf 3522845))) (node (node (node (lf 2885902347) (lf 3375445) (lf 2885902347) (lf 2885902347)) (node (lf 12617883818) (lf 7084387479601361141788) (lf 12617883818) (lf 12617883818)) (node (lf 118211661586583) (lf 1099000914557960212) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 8560136018197622521894) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243039678521843730) (lf 3441021) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1531963) (lf 981877083783987240) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 1004410481660166204) (lf 876645) (lf 876645)) (node (lf 70926889492573) (lf 720976) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 990895282651873428) (lf 16644333688) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151776) (lf 12885688384) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835915945) (lf 655368) (lf 136904835915945) (lf 136904835915945)) (lf 8658034753)) (node (node (lf 127005875314855) (lf 8043555114444149587984) (lf 127005875314855) (lf 127005875314855)) (node (lf 113813078204559) (lf 1117012562409111636) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194343) (lf 134150351650836) (lf 16175194343) (lf 16175194343)) (lf 3244331)))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 1138821) (lf 1138821)) (node (lf 10920940896786378440740) (lf 7600923328666862616592) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 102158438002440724053245970) (lf 1826824) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 13288128548) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301739535) (lf 3277149) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 1080949679992864796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357961290) (lf 1004418176765280294) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528306077785) (lf 9003001993354556440618) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416458901) (lf 981874338628845584) (lf 12416458901) (lf 12416458901)) (node (lf 35738222026781) (lf 113261241024556) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 1004423676739420234) (lf 7852597349) (lf 7852597349)) (node (lf 141304224653533) (lf 846777890921480248) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269903) (lf 1116998271643877440) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 136354072559706) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 120952453365772) (lf 16846266603) (lf 16846266603)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 9150548910053085855760) (lf 102816082665643) (lf 102816082665643)) (node (lf 64327672045651) (lf 105014769303564) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 103359999082532) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389081661512728588) (lf 3178857) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407757334) (lf 95668786282536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 14966816828) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284712) (lf 107764756545596) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698127515) (lf 1080956280485314600) (lf 14698127515) (lf 14698127515)) (node (lf 106115557073053) (lf 8855364991469339918380) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449944167) (lf 129757338239064) (lf 7449944167) (lf 7449944167)) (node (lf 1056863) (lf 8117513256112264724548) (lf 1056863) (lf 1056863))) (node (node (lf 1319069) (lf 1135039058432458864) (lf 1319069) (lf 1319069)) (node (lf 58829979639883) (lf 8855365002464456196160) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314407980) (lf 101160975794188) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3490065))) (node (node (node (lf 13355901063) (lf 3490127) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964965) (lf 9297915703657241051164) (lf 59926403964965) (lf 59926403964965)) (node (lf 102762089264516544363790356) (lf 14966489108) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936103172250566740) (lf 101166210285606) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013707411) (lf 3309941) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 7084387486198430908456) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 14764728412) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 134153572876356) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 12886237248) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 136351656640566) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 120952453365768) (lf 15503777959) (lf 15503777959)) (lf 2023647)) (node (node (lf 10773348923201055662114) (lf 756683907872915472) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15906611403) (lf 1135020364117213262) (lf 15906611403) (lf 15906611403)) (node (lf 139104127590573) (lf 990873288056274964) (lf 139104127590573) (lf 139104127590573)) (lf 3178789))) (node (node (node (lf 13624270987) (lf 3359063) (lf 13624270987) (lf 13624270987)) (node (lf 129754989961386) (lf 864776896805077020) (lf 129754989961386) (lf 129754989961386)) (node (lf 1108007568553853078) (lf 122607492284452) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798647) (lf 103365502009386) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 3383707) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 1134999473396285480) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 107758515585092) (lf 942187) (lf 942187)) (node (lf 68726792364093) (lf 16375513168) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270351) (lf 864791194952532022) (lf 270351) (lf 270351)) (node (lf 614467) (lf 13825114190) (lf 614467) (lf 614467)) (node (lf 132506789388457) (lf 15838576648) (lf 132506789388457) (lf 132506789388457)) (lf 17249050873)) (node (node (lf 8486322024707362447522) (lf 9297933711458680799248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998050958) (lf 138546787385428) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 8117513229723985657876) (lf 16040943791) (lf 16040943791)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3178813) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 9150449830861283524624) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605092909203) (lf 122609103093768) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663541480) (lf 720932) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745239183) (lf 3440993) (lf 11745239183) (lf 11745239183)) (node (lf 11289920815357025861650) (lf 94569274638376) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439179) (lf 1099000915765919782) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943320) (lf 120958225186866) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12349259924) (lf 774708756574732316) (lf 12349259924) (lf 12349259924)) (node (lf 68723570860061) (lf 11543511084) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 122610311200848) (lf 7315693637) (lf 7315693637)) (node (lf 139104664527037) (lf 1062950674377670712) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564823) (lf 113260637192270) (lf 1564823) (lf 1564823)) (node (lf 13893165191) (lf 16912449632) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 990885382684229644) (lf 16040943787) (lf 16040943787)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 129205167038635) (lf 1134986279256850448) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158293) (lf 122608700391436) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 107758045659172) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187982) (lf 3178861) (lf 1187982) (lf 1187982)) (node (lf 101717107859607) (lf 102265856147496) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 13289119814) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315186360) (lf 115461338054716) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698111115) (lf 864785697394393132) (lf 14698111115) (lf 14698111115)) (node (lf 864795044787617948) (lf 8855401020266358947884) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7986798663) (lf 1099008066416705644) (lf 7986798663) (lf 7986798663)) (node (lf 909407) (lf 115454627168336) (lf 909407) (lf 909407))) (node (node (lf 1581217) (lf 7600761199080276983824) (lf 1581217) (lf 1581217)) (node (lf 12175328513094792527882) (lf 105559559405632) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 1098986069003108364) (lf 16175177963) (lf 16175177963)) (lf 3227925))) (node (node (node (lf 1188959098322862084) (lf 3244369) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538124849165) (lf 102265050841116) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106587207) (lf 891794096455729172) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863588) (lf 115459861659686) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 12416639145) (lf 864783493874843688) (lf 12416639145) (lf 12416639145)) (node (lf 1827035) (lf 15571083368) (lf 1827035) (lf 1827035)) (node (lf 16846250171) (lf 129755660517446) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506572230805) (lf 688195) (lf 121506572230805) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 12483035194) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 846767993437601800) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 9445859000902036996286)) (node (node (lf 1368103) (lf 8855193839290336739344) (lf 1368103) (lf 1368103)) (node (lf 15839346884) (lf 1117005965339394126) (lf 15839346884) (lf 15839346884)) (node (lf 1957999) (lf 103364025614356) (lf 1957999) (lf 1957999)) (lf 3309861))) (node (node (node (lf 909820593553129611) (lf 3178841) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 11142112669538808283150) (lf 927827291588378652) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 66526963769431) (lf 122608834625572) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 11409162282) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 3539327) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393267) (lf 9150548923247225389096) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 1099000917779185732) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672121417788) (lf 129756465823826) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 1080963977066709046) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 14362001492) (lf 1663171) (lf 1663171)) (node (lf 16712081641) (lf 1044938474622779400) (lf 16712081641) (lf 16712081641)) (lf 17249018049)) (node (node (lf 1384489) (lf 105562780467216) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 1135026961187078234) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855513644349823500462) (lf 846767993437601828) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457327))))) (node (node (node (node (node (lf 90117) (lf 3326259) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 9664462864) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271052884099088) (lf 81370235961352) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13577380161132323242088) (lf 945849385739436068) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887580933094851559428) (lf 3391835) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 85768350105628) (lf 131403384971431) (lf 131403384971431)) (node (lf 1549304248956297302) (lf 14965997604) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781943) (lf 134151828045866) (lf 16577781943) (lf 16577781943))) (node (node (lf 1761431) (lf 9663963152) (lf 1761431) (lf 1761431)) (node (lf 7010609527555859234970) (lf 9150666016837537234984) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 1062972120894373958) (lf 1990891) (lf 1990891)) (node (lf 139105067245757) (lf 16375513176) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614215221262) (lf 1080966176089964602) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 16912449620) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 9932275724) (lf 1925227) (lf 1925227)) (lf 3195139))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15570763945) (lf 963849490866536464) (lf 15570763945) (lf 15570763945)) (node (lf 1089990970752647314) (lf 14965997576) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7852679219) (lf 846774590507466788) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706439) (lf 3162467) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322978) (lf 774711500521963560) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191345281055680184474) (lf 105014769614890) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 111063023042616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 981874339434151964) (lf 6107144219) (lf 6107144219)) (node (lf 11658900734477227884572) (lf 7084387488397454164012) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906709733) (lf 1004423677276291154) (lf 15906709733) (lf 15906709733)) (node (lf 9445872513900345000124) (lf 990895278289190972) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 1080981569252753494) (lf 1318945) (lf 1318945)) (node (lf 15570878660) (lf 864791190456238134) (lf 15570878660) (lf 15570878660)) (node (lf 1941613) (lf 655372) (lf 1941613) (lf 1941613)) (lf 3244301))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 8633913991695816810658) (lf 6715371533333206204444) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 48933972254741) (lf 6376062988) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867109) (lf 127550328864804) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 11275075624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492372788973043740) (lf 778320) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8255332443) (lf 134153036005436) (lf 8255332443) (lf 8255332443))) (node (node (lf 33537050976269) (lf 1080958479508570156) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 11677728814) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 9932275720) (lf 16577798375) (lf 16577798375)) (node (lf 2105567) (lf 1098993765584666706) (lf 2105567) (lf 2105567))) (node (node (lf 352291) (lf 9297861653864642740240) (lf 352291) (lf 352291)) (node (lf 15772377291) (lf 1116998268757999680) (lf 15772377291) (lf 15772377291)) (node (lf 139104396091621) (lf 134148203937804) (lf 139104396091621) (lf 139104396091621)) (lf 3440925))) (node (node (node (lf 1138699) (lf 3277139) (lf 1138699) (lf 1138699)) (node (lf 11068532865973856059404) (lf 131951865233436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 103367511432038939215151126) (lf 122605479329812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 134151559610406) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 3375485) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711688377) (lf 8855364989270316662824) (lf 16711688377) (lf 16711688377)) (node (lf 106390194929471084095471648) (lf 16375513183) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727732084829) (lf 129755928952906) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 990879889489084564) (lf 16107462768) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 869299194305118368) (lf 12885590080) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175145191) (lf 12348489736) (lf 16175145191) (lf 16175145191)) (lf 8658067521)) (node (node (lf 96218610196615) (lf 7084324422609508073488) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 117654187327572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927727) (lf 120956211920916) (lf 7449927727) (lf 7449927727)) (lf 3375401)))) (node (node (node (node (lf 155659) (lf 3211577) (lf 155659) (lf 155659)) (node (lf 57727112224777) (lf 7084369458605781860368) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618214931) (lf 122606686879752) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132188991568) (lf 12348489764) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9887652997286160605188) (lf 3539291) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071961176664260774) (lf 963856088607408156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 67626206978131) (lf 14966636582) (lf 67626206978131) (lf 67626206978131)) (node (lf 66528440393817) (lf 1062942977796210730) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14429642887) (lf 864780748316999696) (lf 14429642887) (lf 14429642887)) (node (lf 9224227823600260169882) (lf 100067101294636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 111057050468426) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224719085) (lf 129757942218856) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564833) (lf 981890282822516800) (lf 1564833) (lf 1564833)) (node (lf 1613957) (lf 138552827412566) (lf 1613957) (lf 1613957)) (node (lf 7315742763) (lf 97859890610188) (lf 7315742763) (lf 7315742763)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 58827831894059) (lf 1116971880478834704) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327403610195) (lf 129757338238984) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 1098979471933243428) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898509) (lf 3424615) (lf 44531361898509) (lf 44531361898509)) (node (lf 30239992635415) (lf 8855211866882985787432) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810525) (lf 12819300408) (lf 1810525) (lf 1810525)) (node (lf 141303956283577) (lf 127555697705016) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361555) (lf 11275624488) (lf 10537361555) (lf 10537361555)) (node (lf 103916399599773) (lf 864785692898099244) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676933) (lf 120952655151192) (lf 15906676933) (lf 15906676933)) (node (lf 1056891) (lf 8560280145480326545468) (lf 1056891) (lf 1056891))) (node (node (lf 4362346513) (lf 131952334995552) (lf 4362346513) (lf 4362346513)) (node (lf 1900742) (lf 9298023806540972556346) (lf 1900742) (lf 1900742)) (node (lf 62129722662957) (lf 15570108428) (lf 62129722662957) (lf 62129722662957)) (lf 3375377))) (node (node (node (lf 11208351879) (lf 3293515) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 8043537106642709839900) (lf 1417261) (lf 1417261)) (node (lf 64327672045589) (lf 122605478903828) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936103172250681428) (lf 1098999263142838308) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 82814444134824463330082835) (lf 3506545) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558569) (lf 7600878305864728363048) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766813) (lf 1564760) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599027) (lf 120959433146436) (lf 16980599027) (lf 16980599027))) (node (node (lf 85835946946058649289785356) (lf 11678277678) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1581247) (lf 12214501430) (lf 1581247) (lf 1581247)) (node (lf 16040911015) (lf 101158828146696) (lf 16040911015) (lf 16040911015)) (node (lf 2056415) (lf 1062977062656868440) (lf 2056415) (lf 2056415))) (node (node (lf 1466531) (lf 6862945479326081286160) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 113256140800078) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091565) (lf 846758097832935444) (lf 139104396091565) (lf 139104396091565)) (lf 3359007))) (node (node (node (lf 5033517067) (lf 3391829) (lf 5033517067) (lf 5033517067)) (node (lf 129754989961386) (lf 9297996768450533867548) (lf 129754989961386) (lf 129754989961386)) (node (lf 1108007568553951430) (lf 122606686879780) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 9002956955159259398182) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678052057092) (lf 3506557) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 33539064487979) (lf 92365419872296) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 1004413780731969604) (lf 942181) (lf 942181)) (node (lf 68727329366109) (lf 14764703824) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853224596) (lf 16643981379) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1153027620231119008) (lf 131954281152576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257833) (lf 720904) (lf 15638257833) (lf 15638257833)) (lf 8657969249)) (node (node (lf 127005875364007) (lf 774698307187736592) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 1135026961187029076) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 7748515297854340235284) (lf 16175194319) (lf 16175194319)) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 10920940888539839889416) (lf 864770298930003984) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 102158438020455122562727954) (lf 105015708942344) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153054011731837160) (lf 13556596772) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5301985295) (lf 3318163) (lf 5301985295) (lf 5301985295)) (node (lf 11289668611578869858322) (lf 1116978477548699676) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 104575551798932480008470554) (lf 122606687289382) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528306077753) (lf 101167015591986) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101165808402580) (lf 89619862126608) (lf 101165808402580) (lf 101165808402580)) (node (lf 68723839311931) (lf 11543412780) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 1099000918181838922) (lf 7047258181) (lf 7047258181)) (node (lf 141304224653501) (lf 8117414170323392626744) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1564827) (lf 1135012670153392192) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 138553095848026) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 11140382732) (lf 15906726091) (lf 15906726091)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 96218878664843) (lf 981863890047156240) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995624981) (lf 1564684) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 990895278289027108) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512728584) (lf 3211625) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107957927) (lf 7600842277067709333544) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 13154902084) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360888) (lf 108864268189756) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 11544059948) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472877) (lf 9150512896649229615148) (lf 139101174472877) (lf 139101174472877)) (node (lf 7986815079) (lf 134155384815704) (lf 7986815079) (lf 7986815079)) (node (lf 1007727) (lf 9003074065242245660740) (lf 1007727) (lf 1007727))) (node (node (lf 10805813393) (lf 6198808649475800924176) (lf 10805813393) (lf 10805813393)) (node (lf 50033081278475) (lf 9150512907644345892928) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590572) (lf 1098979471933243404) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522833))) (node (node (node (lf 13356032135) (lf 3539279) (lf 13356032135) (lf 13356032135)) (node (lf 33538124898317) (lf 94568469331996) (lf 33538124898317) (lf 33538124898317)) (node (lf 102762974726248130400632852) (lf 801722103908155412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028083) (lf 103365233573926) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 3342709) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058262908968) (lf 837761895305265192) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 778331) (lf 14967079004) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 13288210502) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663780156267462668) (lf 13825761358) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 105565599039546) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 127550328438792) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 2023615)) (node (node (lf 88255274378863047984037892) (lf 7895963147455695224848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906611397) (lf 9150548944137946316878) (lf 15906611397) (lf 15906611397)) (node (lf 15906676909) (lf 91269397528596) (lf 15906676909) (lf 15906676909)) (lf 3195173))) (node (node (node (lf 11476885643) (lf 3408215) (lf 11476885643) (lf 11476885643)) (node (lf 15839232173) (lf 9298023790048298139676) (lf 15839232173) (lf 15839232173)) (node (lf 9076798001593970114710) (lf 105015708942372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 107763548586026) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 3408255) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 8043744278822639026216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106994141370981130044981282) (lf 122608700555332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672658419804) (lf 14093582418) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778273) (lf 927841589735833654) (lf 778273) (lf 778273)) (node (lf 680003) (lf 13825212494) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 16375513096) (lf 16712016101) (lf 16712016101)) (lf 17249050865)) (node (node (lf 8486285992611741450374) (lf 95667175669776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998018190) (lf 1117024657037197396) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 990873288056700948) (lf 16040911055) (lf 16040911055)) (lf 3359023)))) (node (node (node (node (lf 1204359) (lf 3277117) (lf 1204359) (lf 1204359)) (node (lf 12349415590) (lf 9298023783451228373008) (lf 12349415590) (lf 12349415590)) (node (lf 133605361344659) (lf 14965932040) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753663525096) (lf 14764703780) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13892722831) (lf 3473761) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 6715389554328785485864) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 12819185706) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950812216) (lf 127555295051826) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12349341846) (lf 10940022812) (lf 12349341846) (lf 12349341846)) (node (lf 35738221912093) (lf 131952938975276) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693605) (lf 129757338239056) (lf 7315693605) (lf 7315693605)) (node (lf 139104664395965) (lf 9003002001051137835064) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826967) (lf 1080977171206242382) (lf 1826967) (lf 1826967)) (node (lf 15503909063) (lf 136355548954736) (lf 15503909063) (lf 15503909063)) (node (lf 16846250187) (lf 11945787404) (lf 16846250187) (lf 16846250187)) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649227) (lf 9150666003643397701648) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076869) (lf 111057050353676) (lf 51133264076869) (lf 51133264076869)) (node (lf 16309182643) (lf 990899676335603748) (lf 16309182643) (lf 16309182643))) (node (node (lf 10738606222) (lf 3195245) (lf 10738606222) (lf 10738606222)) (node (lf 135802102669479) (lf 105564391079976) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 14966898758) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058410180968632) (lf 12617187388) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698373275) (lf 927836092177694764) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730668) (lf 8855419034664868462636) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7986798631) (lf 81365202731016) (lf 7986798631) (lf 7986798631)) (node (lf 115457138689183988937637950) (lf 120952453791824) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12953329809) (lf 702640712344371216) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519691862294538) (lf 1116998268757901376) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507057873069) (lf 129749620490252) (lf 132507057873069) (lf 132507057873069)) (lf 3277077))) (node (node (node (lf 9740061023700435124228) (lf 3260753) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59927477723173) (lf 105563585773596) (lf 59927477723173) (lf 59927477723173)) (node (lf 65426915254355) (lf 1004411578487455764) (lf 65426915254355) (lf 65426915254355)) (node (lf 138555110105330) (lf 11140792358) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297257) (lf 8855301938875533361192) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827031) (lf 15839256684) (lf 1827031) (lf 1827031)) (node (lf 16846119099) (lf 134153707094086) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638229) (lf 14362632278) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601568) (lf 131953878499386) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004648) (lf 990883183660941320) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 2105473)) (node (node (lf 30239724216359) (lf 9150341744470226436112) (lf 30239724216359) (lf 30239724216359)) (node (lf 15839494346) (lf 1135020364117311566) (lf 15839494346) (lf 15839494346)) (node (lf 7584211051) (lf 107762072190996) (lf 7584211051) (lf 7584211051)) (lf 3326245))) (node (node (node (lf 15944059559947) (lf 3211609) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594852390) (lf 8855364982673246896156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 66526963769429) (lf 122609103093796) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 11409227818) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838921751) (lf 92369916026920) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 981877084186689576) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 122608834707526) (lf 1876131) (lf 1876131)) (node (lf 114852565098911132447113276) (lf 134154512400466) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 188431) (lf 864793393975787578) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 14630469716) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 1098993765584617480) (lf 136905372803241) (lf 136905372803241)) (lf 17248952513)) (node (node (lf 31338833174565) (lf 113259361976336) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843434513) (lf 1117024657037197408) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 990883183660941348) (lf 1974385) (lf 1974385)) (lf 3506479))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 131951059927056) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 12818087944) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 93464394285092) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9887652990688889487364) (lf 3440987) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 1080949679992766492) (lf 131403384971407) (lf 131403384971407)) (node (lf 1549304248956297300) (lf 122610311200804) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16577650871) (lf 9002839863767970807850) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 10939924496) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 9298275998224501112872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 1099000917913403462) (lf 1925283) (lf 1925283)) (node (lf 139105067180253) (lf 127558113624156) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319067) (lf 1135009371618508858) (lf 1319067) (lf 1319067)) (node (lf 11953940565910645915652) (lf 14362083414) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449976939) (lf 990873288056143884) (lf 7449976939) (lf 7449976939)) (lf 3219847))) (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 981863889644453904) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 120952655151112) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986896947) (lf 101160975794212) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892968591) (lf 3228003) (lf 13892968591) (lf 13892968591)) (node (lf 1089971177395601554) (lf 7895981175048344272936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9224371956933029675162) (lf 1062972119015325738) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554745) (lf 12348686392) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644179) (lf 89620667432988) (lf 3959644179) (lf 3959644179)) (node (lf 106115557187757) (lf 9297996777246626889772) (lf 106115557187757) (lf 106115557187757)) (node (lf 16443580645) (lf 1044950569250971730) (lf 16443580645) (lf 16443580645)) (node (lf 9445872513899808129212) (lf 990895278289256508) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2214830097) (lf 119857706958938) (lf 2214830097) (lf 2214830097)) (node (lf 1622212) (lf 9150512902146787754038) (lf 1622212) (lf 1622212)) (node (lf 68727060930667) (lf 14093533196) (lf 68727060930667) (lf 68727060930667)) (lf 3260685))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 7084306414808068325404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610133) (lf 14965997580) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867093) (lf 129749620555812) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570207763) (lf 3375473) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 131952670539816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839492374438441811996) (lf 1826896) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8255332411) (lf 13153992772) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237020685) (lf 1116987276527599660) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 131953073193006) (lf 516155) (lf 516155)) (node (lf 15638257863) (lf 81369229328392) (lf 15638257863) (lf 15638257863)) (node (lf 2105535) (lf 9003002015344788996178) (lf 2105535) (lf 2105535))) (node (node (lf 417827) (lf 6346436645261274316816) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 1135012667535917120) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 1098999263142838284) (lf 16175177957) (lf 16175177957)) (lf 3473693))) (node (node (node (lf 2885787659) (lf 3293523) (lf 2885787659) (lf 2885787659)) (node (lf 11068532865973856010252) (lf 136349911810076) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 103367511432038939215052822) (lf 1004423673115541524) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147507) (lf 8560118003799113007142) (lf 8121147507) (lf 8121147507))) (node (node (lf 1243008891726479364) (lf 3391869) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16711622825) (lf 9150512894450206359592) (lf 16711622825) (lf 16711622825)) (node (lf 106390194929471083827036192) (lf 16376389748) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 68727732019293) (lf 134153975529546) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8117414157133615939732) (lf 16107044931) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231151800) (lf 117660629778496) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789404841) (lf 12616957960) (lf 132506789404841) (lf 132506789404841)) (lf 8658034801)) (node (node (lf 127005338443943) (lf 774698306382430224) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 119853210615892) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449731119) (lf 127553281785876) (lf 7449731119) (lf 7449731119)) (lf 3424553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 819734302656217104) (lf 57728185999369) (lf 57728185999369)) (node (lf 63227757748243) (lf 105014769303560) (lf 63227757748243) (lf 63227757748243)) (node (lf 132507192107241) (lf 12616957988) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 3178845) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 981870487116922908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 67626206978123) (lf 860288695038050342) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440295513) (lf 990885382684606506) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429905047) (lf 927831143100301328) (lf 14429905047) (lf 14429905047)) (node (lf 1548349) (lf 102266124582956) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 122609103208522) (lf 1876069) (lf 1876069)) (node (lf 141304224719069) (lf 134155988795496) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826977) (lf 105564055797824) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 14630518874) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 5369004044) (lf 7181262891) (lf 7181262891)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 1134986279256752144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972369429) (lf 6375637004) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 103359462211620) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361882121) (lf 3506535) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 9150359772062875484200) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 14966784056) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238713) (lf 129754720993336) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361547) (lf 864783498371137576) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021037) (lf 9298023798844391161900) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443547845) (lf 122610311200856) (lf 16443547845) (lf 16443547845)) (node (lf 1056887) (lf 8707854098070271393852) (lf 1056887) (lf 1056887))) (node (node (lf 6509830161) (lf 136350381572192) (lf 6509830161) (lf 6509830161)) (node (lf 1900740) (lf 927847081992372288) (lf 1900740) (lf 1900740)) (node (lf 68727060930605) (lf 15838576652) (lf 68727060930605) (lf 68727060930605)) (lf 3408145))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898341) (lf 756690505747988508) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135043605) (lf 747678908379611156) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 93469628776486) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10134659219) (lf 3539313) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 819747497601056808) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 778328) (lf 16980353181) (lf 16980353181)) (node (lf 16980599019) (lf 127556503011396) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127537679366701088780) (lf 12215148598) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 12214599734) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 103358119837704) (lf 16577781959) (lf 16577781959)) (node (lf 2056383) (lf 1099008059235991640) (lf 2056383) (lf 2056383))) (node (node (lf 55528357437477) (lf 7084306408210998558736) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832722117) (lf 1080977167783460942) (lf 14832722117) (lf 14832722117)) (node (lf 16175177901) (lf 81369229459476) (lf 16175177901) (lf 16175177901)) (lf 3473695))) (node (node (node (lf 80396297311661228071944203) (lf 3424597) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15839109290) (lf 864776895999770652) (lf 15839109290) (lf 15839109290)) (node (lf 999917328870719638) (lf 1564708) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896983) (lf 8560280133385698639910) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182981046450943836164) (lf 3539325) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 1080956277062533160) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 945863680263340100) (lf 876647) (lf 876647)) (node (lf 68727329366077) (lf 15570108496) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 16644595832) (lf 270363) (lf 270363)) (node (lf 565315) (lf 136352327729216) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 14764703752) (lf 136905372803301) (lf 136905372803301)) (lf 8657969217)) (node (node (lf 127005875298439) (lf 8855211853688846254096) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071978770998051014) (lf 131948912312404) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 8117450179329202356244) (lf 16175194287) (lf 16175194287)) (lf 3326251)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378440712) (lf 864770299735310352) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 133605361377491) (lf 122608834625544) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507124990184) (lf 655396) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731956875) (lf 3375457) (lf 9731956875) (lf 9731956875)) (node (lf 11289920815357227327522) (lf 1134992876326617116) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 104576584825608357357961242) (lf 1004423674323501094) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 11946033202) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10738647188) (lf 1080953530431176720) (lf 10738647188) (lf 10738647188)) (node (lf 33539064438813) (lf 117659287601196) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 122609640030288) (lf 7047258149) (lf 7047258149)) (node (lf 141304224522429) (lf 8560136028093227171896) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826971) (lf 113260637093966) (lf 1826971) (lf 1826971)) (node (lf 14430101703) (lf 16107044960) (lf 14430101703) (lf 14430101703)) (node (lf 15906726059) (lf 11408850956) (lf 15906726059) (lf 15906726059)) (lf 3211529))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 129204361732267) (lf 9298140877041540218896) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327135158341) (lf 778252) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 1044938474622779428) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512712200) (lf 3309929) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107957911) (lf 783718699776720936) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 13154115652) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315284664) (lf 111063291478076) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111123) (lf 819749701120606252) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472861) (lf 94564443127852) (lf 139101174472861) (lf 139101174472861)) (node (lf 7047274567) (lf 1098999263142838335) (lf 7047274567) (lf 7047274567)) (node (lf 1007711) (lf 9003002008747719229510) (lf 1007711) (lf 1007711))) (node (node (lf 12953329821) (lf 85771570872336) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 9298086860234290741312) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 103359462211596) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3490067))) (node (node (node (lf 891803995751956615) (lf 3178833) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59927477723179) (lf 6862963500321660567580) (lf 59927477723179) (lf 59927477723179)) (node (lf 102762974726248130400518164) (lf 828743701672427540) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028069) (lf 107763280150566) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 1405189058732695592) (lf 7600923341861002149928) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 778327) (lf 15570821224) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 13288276038) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736230924) (lf 688163) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806208975238779568160) (lf 12482936890) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1908841) (lf 11140382728) (lf 1908841) (lf 1908841)) (lf 1958111)) (node (node (lf 10773348921001831055364) (lf 8043537100045640073232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129757137682628) (lf 981897974907617358) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980484269) (lf 93468420816916) (lf 16980484269) (lf 16980484269)) (lf 3227941))) (node (node (node (lf 13624369291) (lf 3424599) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 927827290783072284) (lf 1433647) (lf 1433647)) (node (lf 53332287348821) (lf 122608163455012) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130803) (lf 108863060230186) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771907383428) (lf 3441023) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648939) (lf 963862685677174824) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 990899676537126980) (lf 1892581) (lf 1892581)) (node (lf 114852675792889672658419772) (lf 120960372670546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 100066497560630) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 131955220676686) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 1044936275599491080) (lf 136904835899561) (lf 136904835899561)) (lf 17249050817)) (node (node (lf 8486322021408760414342) (lf 100065222246416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 981902372954128470) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 11140382756) (lf 16040911023) (lf 16040911023)) (lf 3408175)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 127555698237606) (lf 927820693713305616) (lf 127555698237606) (lf 127555698237606)) (node (lf 1089990970954113218) (lf 115455096930312) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1990771) (lf 15570108452) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 3490145) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 6862963506918730334248) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 14966669354) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643491687329514818043960) (lf 103366441533496) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12349341844) (lf 837759151358033948) (lf 12349341844) (lf 12349341844)) (node (lf 68723839311917) (lf 136350985551916) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564549) (lf 134155384815696) (lf 7852564549) (lf 7852564549)) (node (lf 139104127525053) (lf 8707908139066776682552) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1564815) (lf 1135020366734786638) (lf 1564815) (lf 1564815)) (node (lf 14430036103) (lf 138554572243056) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 12348489740) (lf 16846250155) (lf 16846250155)) (lf 3440907))) (node (node (node (lf 13154549893) (lf 3227975) (lf 13154549893) (lf 13154549893)) (node (lf 129205167055019) (lf 9298239956233342550032) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672078421) (lf 14965932044) (lf 64327672078421) (lf 64327672078421)) (node (lf 9224480056519836713138) (lf 129749620490276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10738606222) (lf 3244397) (lf 10738606222) (lf 10738606222)) (node (lf 135801968418983) (lf 113260972589096) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 14966931530) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056315) (lf 120958896275516) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 963864889196724268) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671898730652) (lf 1080958476085887020) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6912794663) (lf 2416017416) (lf 6912794663) (lf 6912794663)) (node (lf 2105595) (lf 134148203937872) (lf 2105595) (lf 2105595))) (node (node (lf 1335331) (lf 8043483056850111528976) (lf 1335331) (lf 1335331)) (node (lf 14698537163) (lf 963875879816708160) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 120952453791756) (lf 16980484331) (lf 16980484331)) (lf 3293461))) (node (node (node (lf 1188972292462395396) (lf 3342673) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926403915789) (lf 113260167282716) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426915254343) (lf 1004413777510744084) (lf 65426915254343) (lf 65426915254343)) (node (lf 136355885498596) (lf 120957419880486) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14161436819) (lf 3539321) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 9150449844055423057960) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 15838576735) (lf 1827023) (lf 1827023)) (node (lf 9298289549712696230074) (lf 13556645962) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506840682645) (lf 14631067738) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705568800) (lf 136351925076026) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860044840) (lf 1044926379994693640) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 8658067577)) (node (node (lf 56628003282983) (lf 9297915697060171284496) (lf 56628003282983) (lf 56628003282983)) (node (lf 15839494340) (lf 9150666037728258162766) (lf 15839494340) (lf 15839494340)) (node (lf 7584211047) (lf 9932767252) (lf 7584211047) (lf 7584211047)) (lf 3227943))) (node (node (node (lf 24740152582149) (lf 3227993) (lf 24740152582149) (lf 24740152582149)) (node (lf 11142328850567594852366) (lf 9298086840443081441308) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12691900407449987498068) (lf 14965932068) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577880279) (lf 120957688315946) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237139) (lf 1335363) (lf 1237139) (lf 1237139)) (node (lf 138001394393259) (lf 1080956277062631464) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 1004418178912763974) (lf 1925351) (lf 1925351)) (node (lf 114852675792886373586534460) (lf 14764703832) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778263) (lf 927843788759089210) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 786516) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 1044956066809085960) (lf 16175145129) (lf 16175145129)) (lf 1157563659344281792)) (node (node (lf 22542605918217) (lf 9664364560) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 1135039055815114848) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 1044926379994693668) (lf 62129856946257) (lf 62129856946257)) (lf 3522863))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 90119) (lf 90119)) (node (lf 31338833158153) (lf 136349106503696) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618231379) (lf 6375637000) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242064) (lf 990885382684229668) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887652997286160605194) (lf 3473755) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 131403384938639) (lf 1116978477548601372) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 134155384815652) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 846770193803214890) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 9664225296) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 95669054717996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 122609103142986) (lf 1990851) (lf 1990851)) (node (lf 139105067180221) (lf 129757136912476) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319063) (lf 927847087293972544) (lf 1319063) (lf 1319063)) (node (lf 11953940565910645915652) (lf 131955757547606) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 1098959680723648524) (lf 8255283307) (lf 8255283307)) (lf 3260675))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 32438747504683) (lf 79171280338960) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133264076883) (lf 122610311200776) (lf 51133264076883) (lf 51133264076883)) (node (lf 8255332403) (lf 990893079265738788) (lf 8255332403) (lf 8255332403))) (node (node (lf 7600842263877932630150) (lf 3309923) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 8043555127638289121320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029609626) (lf 12819251250) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456441) (lf 12348751928) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107127827) (lf 1134996726765027356) (lf 6107127827) (lf 6107127827)) (node (lf 106115557187741) (lf 7600923344060025405484) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241477) (lf 1062972121699680338) (lf 15638241477) (lf 15638241477)) (node (lf 9335178535360133824700) (lf 1044938474623008828) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362346525) (lf 1080983768276009050) (lf 4362346525) (lf 4362346525)) (node (lf 15570878660) (lf 1116992771199860790) (lf 15570878660) (lf 15570878660)) (node (lf 62129722712109) (lf 720908) (lf 62129722712109) (lf 62129722712109)) (lf 3293453))) (node (node (node (lf 4764803079) (lf 3195211) (lf 4764803079) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 756690504942682140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045637) (lf 120952655151116) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329300565) (lf 134148203937828) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3422740499) (lf 3457393) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 136350717116456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 14094426194) (lf 16980353243) (lf 16980353243)) (node (lf 8255266907) (lf 115461874925636) (lf 8255266907) (lf 8255266907))) (node (node (lf 51131384569877) (lf 1116999921515298860) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 136351119769646) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 91262015537160) (lf 15638257831) (lf 15638257831)) (node (lf 2056439) (lf 1062970465587003480) (lf 2056439) (lf 2056439))) (node (node (lf 1368227) (lf 92368640737296) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 963883575726997582) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 9932406804) (lf 132507057823917) (lf 132507057823917)) (lf 3490077))) (node (node (node (lf 5033271307) (lf 3342675) (lf 5033271307) (lf 5033271307)) (node (lf 130304812884139) (lf 138548935098396) (lf 130304812884139) (lf 130304812884139)) (node (lf 135804116164807) (lf 1044916484390510612) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147495) (lf 9002839861568947552294) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120780456) (lf 963862685006069800) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843877) (lf 1004410480989077554) (lf 843877) (lf 843877)) (node (lf 70926889558109) (lf 14093533264) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 990895282853224602) (lf 16643981347) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9445602264933595545760) (lf 119859653066816) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016103) (lf 13153894408) (lf 16712016103) (lf 16712016103)) (lf 8658034785)) (node (node (lf 100616656707719) (lf 7895981161854204739600) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717255) (lf 1080983764853276756) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194347) (lf 129752305074196) (lf 16175194347) (lf 16175194347)) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1106053) (lf 1106053)) (node (lf 10920724715757726105608) (lf 9150404794865009737744) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 102158438020456222141603906) (lf 1564680) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419347177) (lf 13153894436) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3154255887) (lf 3244381) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 9298140883638609985564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398212635) (lf 122606687223846) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621122649) (lf 1062942977796276266) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12416376981) (lf 89619862028304) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026797) (lf 105564659515436) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315726437) (lf 990902975072010314) (lf 7315726437) (lf 7315726437)) (node (lf 141304224719037) (lf 134156257230956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269911) (lf 1080969474624847936) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 131956025983066) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 5905874956) (lf 16040960235) (lf 16040960235)) (lf 3326211))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532266470469812234) (lf 963849491537641488) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995625029) (lf 14965571596) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 945859281344233508) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389073414974177288) (lf 3539303) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424633159703) (lf 9297933724652820332584) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057755) (lf 12819333180) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 134152767569976) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550643867) (lf 92369916264488) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 927836086876094508) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 127550328922200) (lf 1892455) (lf 1892455)) (node (lf 1056879) (lf 9003056046445689634876) (lf 1056879) (lf 1056879))) (node (node (lf 6510092321) (lf 138549404860512) (lf 6510092321) (lf 6510092321)) (node (lf 1663051) (lf 927847082797678656) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 16375513100) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3457297))) (node (node (node (lf 11208417415) (lf 3359055) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 9150341751067296202780) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726248130400632900) (lf 12819005460) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781798484) (lf 97867675353126) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10403094675) (lf 3277173) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 8855256902879259574312) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553297944732) (lf 14765514844) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599003) (lf 129755526299716) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 12483584058) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 131953610063926) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 5369004040) (lf 16577781927) (lf 16577781927)) (node (lf 2023663) (lf 9003074085033454960744) (lf 2023663) (lf 2023663))) (node (node (lf 10773096719422698307588) (lf 7600815242275805528080) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906463941) (lf 1117005965339295822) (lf 15906463941) (lf 15906463941)) (node (lf 16980484325) (lf 81369766330388) (lf 16980484325) (lf 16980484325)) (lf 3490079))) (node (node (node (lf 11476787339) (lf 3490133) (lf 11476787339) (lf 11476787339)) (node (lf 129754989961386) (lf 8043645193033766928412) (lf 129754989961386) (lf 129754989961386)) (node (lf 1108007568553951382) (lf 1826852) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896951) (lf 101166478721066) (lf 7986896951) (lf 7986896951))) (node (node (lf 1243039678521843716) (lf 3359103) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 67623924949035) (lf 1116985074618368040) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 1004418178778546244) (lf 942183) (lf 942183)) (node (lf 68727329235005) (lf 15838576720) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 270359) (lf 16912769148) (lf 270359) (lf 270359)) (node (lf 581699) (lf 138551351017536) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 15570108424) (lf 16175145189) (lf 16175145189)) (lf 8657838145)) (node (node (lf 6715398561535624495238) (lf 9150359758868735950864) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 999912930287337614) (lf 136347495694420) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 945837291514511380) (lf 16040943823) (lf 16040943823)) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378424328) (lf 8855301925681393827856) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 120410953375891) (lf 111057050353672) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541484) (lf 14093533220) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956871) (lf 3408225) (lf 9731956871) (lf 9731956871)) (node (lf 11289920813158002606098) (lf 6420241649148895789096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 104576584825608357357895706) (lf 1062972118746890278) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 11946098738) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101165808402580) (lf 1134996725959720976) (lf 101165808402580) (lf 101165808402580)) (node (lf 68723570860077) (lf 119858310889516) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 14965997648) (lf 7852630117) (lf 7852630117)) (node (lf 139104664527069) (lf 9002857885863061717048) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237135) (lf 981897979403911246) (lf 1237135) (lf 1237135)) (node (lf 15503843527) (lf 16643981408) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 93464394285068) (lf 16040943819) (lf 16040943819)) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431499) (lf 1116971880478933008) (lf 102815948431499) (lf 102815948431499)) (node (lf 46734814781461) (lf 1826828) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 1098981670956531748) (lf 16846315731) (lf 16846315731))) (node (node (lf 10738606222) (lf 3342697) (lf 10738606222) (lf 10738606222)) (node (lf 135802102669491) (lf 100066832859176) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605853) (lf 14966882372) (lf 68725718605853) (lf 68725718605853)) (node (lf 1121531563521933496) (lf 12617121852) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12550627467) (lf 837764099630121004) (lf 12550627467) (lf 12550627467)) (node (lf 139100905906333) (lf 1080958476085788716) (lf 139100905906333) (lf 139100905906333)) (node (lf 7047274535) (lf 1099000919389798492) (lf 7047274535) (lf 7047274535)) (node (lf 974943) (lf 9003002010946742485066) (lf 974943) (lf 974943))) (node (node (lf 1319057) (lf 7084252365015470014480) (lf 1319057) (lf 1319057)) (node (lf 12175256455500754599946) (lf 981890277923520576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 990895278289027084) (lf 139104396091627) (lf 139104396091627)) (lf 3178773))) (node (node (node (lf 22541129293831) (lf 3211601) (lf 22541129293831) (lf 22541129293831)) (node (lf 59926403964941) (lf 8043555121041219354652) (lf 59926403964941) (lf 59926403964941)) (node (lf 1761367) (lf 1004410478975811604) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 11140726822) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 864783493069537320) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 15570108511) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 120959567364166) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186389) (lf 1335380) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601592) (lf 117660227125306) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642281) (lf 828753594659684360) (lf 66528037642281) (lf 66528037642281)) (lf 1958079)) (node (node (lf 10773348923200854310916) (lf 756683908678221840) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14765605060) (lf 9298140911126400680014) (lf 14765605060) (lf 14765605060)) (node (lf 9298240007368016167084) (lf 101165002326036) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260709))) (node (node (node (lf 13624500363) (lf 3490135) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810471) (lf 8043708243428550230044) (lf 61026049810471) (lf 61026049810471)) (node (lf 66526426882133) (lf 122608700391460) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 111062083518506) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 8855401018067335692328) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 1098986069003108415) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658288700) (lf 127557442535506) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221199) (lf 963870386754863158) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 136353267253326) (lf 1630403) (lf 1630403)) (node (lf 15638241449) (lf 990895278289027080) (lf 15638241449) (lf 15638241449)) (lf 17249018097)) (node (node (lf 8486322024707295297670) (lf 102264245534736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 1080983764853325914) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 828753594659684388) (lf 16040714415) (lf 16040714415)) (lf 3440943)))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 15570641062) (lf 9150512881256066826256) (lf 15570641062) (lf 15570641062)) (node (lf 981902380672499858) (lf 122609640030216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986913395) (lf 15838576676) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892706443) (lf 3514795) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 7084324435803647606824) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 1004410480452206634) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445145505848) (lf 107764488110136) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1269787) (lf 864780749122306076) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 138550008840236) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 115455096979538) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513900345131228) (lf 9003074058645175894072) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826959) (lf 10939531348) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 138555109113976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772246187) (lf 12616957964) (lf 15772246187) (lf 15772246187)) (lf 3178765))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 129205167022219) (lf 6346436651858344083484) (lf 129205167022219) (lf 129205167022219)) (node (lf 51133264076821) (lf 115455096930316) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007157) (lf 1098993765584617508) (lf 2007157) (lf 2007157))) (node (node (lf 1310865) (lf 3309933) (lf 1310865) (lf 1310865)) (node (lf 7010591510958326464662) (lf 11274977320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 655423) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 127555966140476) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 981879287706239020) (lf 1286173) (lf 1286173)) (node (lf 1135011022429847708) (lf 1116987273641721900) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 108203214782563847118569510) (lf 98312) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 2105591) (lf 990907372917162066) (lf 2105591) (lf 2105591))) (node (node (lf 303139) (lf 702640713149677584) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 981890278326222912) (lf 15772278987) (lf 15772278987)) (node (lf 139104127639725) (lf 127550328864780) (lf 139104127639725) (lf 139104127639725)) (lf 3326229))) (node (node (node (lf 1188972292932182022) (lf 3162451) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 59927477723149) (lf 10469670940) (lf 59927477723149) (lf 59927477723149)) (node (lf 48934106488855) (lf 122605479264276) (lf 48934106488855) (lf 48934106488855)) (node (lf 138554908754148) (lf 127554489745446) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526441) (lf 9298023796645367906344) (lf 12953526441) (lf 12953526441)) (node (lf 53332555800657) (lf 15839518828) (lf 53332555800657) (lf 53332555800657)) (node (lf 2072701) (lf 13556711498) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 1335392) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557171361) (lf 138550948364346) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282196226605860028456) (lf 11408850952) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 8658067569)) (node (node (lf 88859811120682653817520134) (lf 94567664025616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 9298239990318203011150) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 115458653700116) (lf 7584211023) (lf 7584211023)) (lf 3309863))) (node (node (node (lf 24740957921293) (lf 3277145) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 963856087936303132) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549291054346977364) (lf 122609640030244) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577880247) (lf 127554758180906) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237127) (lf 734172510832263184) (lf 1237127) (lf 1237127)) (node (lf 102816351084699) (lf 1116985074618466344) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 122608834773062) (lf 1990887) (lf 1990887)) (node (lf 139105067245805) (lf 15570108504) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 516111) (lf 102265520816186) (lf 516111) (lf 516111)) (node (lf 1459221260487139394) (lf 16107044948) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16712016041) (lf 1098999263142838280) (lf 16712016041) (lf 16712016041)) (lf 3162371)) (node (node (lf 57727112241189) (lf 117657408552976) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513271053890756686) (lf 9298276037806919712880) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129856913489) (lf 11408850980) (lf 62129856913489) (lf 62129856913489)) (lf 3162419))))))
set_option maxRecDepth 524288 in
private def p30195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x234284cc0c320dd1f8e7fa87e2a12f06e41b450958f7a2342849c04b211e07ca717c4711c62412c2158e2e850f1d6414381a0a123014c2a8839ea11f028404e8022870b0db41c2508d869e19ec08082c2a11713443b784e0a113378c75e81431b51421e83d8610a0d30dec83450858976419a835c10320d5420e0d383110242053a0b7c76709aa41fc2038881110623c4473889510e61f740b78462a10306a4450814f0f9320ac3e45067835e419a83fc1290d92101c24a507d8da20c125dec47b08ee2ef2272c4d109c92bd623d847715e941ee2f485e70a1541e61a78101057d41de44c88d791b2235a83ac4d1035212ec27050738a8e1602838c73f0e8e1c7a837c36d006e03ac80e8384a0d318ec834506d8ee6172c390506b89b61a041cd84709df73b446f484371df541a606e8420a0cf13443b784e11faa0d6a832c123080e124a831c3790b3e142a183c34d060d41860c2818f02251fb640e87eca0bf034c211505d885a320a642cc8518fe109c641505b89b2136c20e50598a9e152c3ac505784620c1214bc1c5052d41560d88112a0a7097c6c4505186f6034c210504f8da20c1a7e5c7731f9541363ba8366a0970dec21050498a6a011c2ad805d116b22d43ccc8930f31411e0db811aa08b3b6c77283e11de13e060e3854703e11fce7c087f2a087023c13f46258a76189415684f303be1e444544309869a0c22820c34d0da20c2281fc12f02cd40f62cf8077048d40ee0d980ba851f0d441475039869606d41b15037851640d62fa85f10a15120622c848087030db41c050338386019411750319ac602b46ce502f8e8e1cf435c502d8ebe1bda815c10308dd40a61a6862d0c620c2a7bec3710b1a3df48115027830a063c08a5025869a18b43188304a047070c035822e870f14641c34835912620d2810c185031e046a3dec8930f79407e38d865aa03b20dc3dfc81d0f7d3dae2a88f6a914b1d243a5839507d91fa629185471fd11f7623d84e08f5f1dd439240f987fa06b43b584d10bc20d2404782e9112a226c47888c90f961fcc47787af118e406c13f80b10166181c30482250a6e011403280270b16143c11787eb0fd2224c46a878b114a1f7400684f303be03e433781830e76047c35e8308a03717841a4808f04f9406604c80baa02f0cd43ba8368a02b17842d68606a0271d8c1ac501189a21dac1fe84e2a01f06ec1b4500d86da14641c1500b80ca3eba804c51b0b16070c0328fa9045a1f9c3e850078c46111406180eb052e02fc3db50059fd21dc43ac500386ee137426d839e8fff1a9c3578758817f237c3ff40b9817e062405c5001813602da08ece0f03fa395208cc119030e0472212c0dd08493ffe016838300b21e563ca882e9fa30d0c7e84ffd805a0e0a7fdc377009a02941cf4ff985663daa7e9c3430ed63f4c7ec8ff7903e3fd647887f29fe7225c3e0c8e70f813fc60dc8fef8206046a7f6c76b09a2177c1f286091fd73e044274fe98d9a1b2c2854fe79c2a395c0fe8d689fcb165c2fc41f3838e07ca7b5c1c71ed53f8e1a5836a9fc3149435685809fbf05dc0584fdd8246125a7edc5e10c113f662f081db04fd0fc626e80a507e13f5e26881af1fa2138c7eac827113b227c44e4fd3868e0b2c7e8c1af06b93f3e08081b905ae046a7e6c34d0db23f2e2f387589f9318ec06e82a49f8f18ac285816b8cee19720b4c169030a05aa7d5c4f31f5616ca7e2c44d018603b27e1c51503a93f0629e804907253efe0e98fbd80b63eee3e9879591c21e527dcc5ed0c2d3ede12d81d68d77014c1d446b78d761cfc35b4fb58ee61c7a7d9c8bd0fa93ec610581d29f5f009c05680849f5b13cc7d5c8b911be228a7d4c1bf006209740eb4fa784ba3e9630085890b5d3e8e2c582570b5d3e8617d81a09f3f0e0c2d98831117b235445e47898f12233c3274f9d8d0a04341614845908a237c3e84f9b8a3a00dc22683869f3310e406280ec9f2f147c0eb4f958d0a04342374f938fae1eee46187ba9f23022442288df0f3d3e3e35186a90eb13e362f586168c3717b414745b58d9e12922d8c54704320ae402781f489d316d427485b08c2b18543a0861a9f1716242d94f8989da1562066c0cf019a06821f8c5f707e13e1e1a8828c8e5313742fb83f48e4f1c9c39e87289ebb072c7ae47e189ba0fc23c8c7910fc13e163ef8841912621027c1c73b0c1223bc7c0c8f1118920e646f88448f031e0441c47e791be1f9a41dc83b108d3dfe08181a090c71e2443148b38ab61e163c288b289df156c277864890771e1441d4f7d87721e343f5484b908a237c45c428986a20a223c6c78d1095200640088d50fd13dee06980f49ef3226c7bbc8c90f5d3dd6083810b00450416084810500453dce07f80fd00450da61a583689ee31b3c09884a49edf023c0594f6d8c2e148c30c4f6b80a607d27b4c4d9077a0fc20bfc17f02ee1b0417986f91ecf203447888e286b70d0c1ad466181a20a9232dc66109f2196a7b2cd9504ba3a027b1cd891c3e095c6ff4f6184ba36ba7afca2b144e11e45114f5d81a218c41524f5b830e063c0b34f5983623d5e080811a9eab06240c8816683a706fc0e94d818e8a1d0c6a0c04b009e068269ec429087637c269dcd3d1a76009c0158d809a7734f46a080311a7534f6014802f006a34f27a9c25504b637fa7a8c1af06b1) (ReplayFast.packedGroup 6 0x401a7bec36d1ffd3dbe26990648fbb1d9c3ee4f518ebe405247cc3431fad23de1fb8fec91eb06d480c48f389a641fa478c6cd1f9523be0358f7c91cf096c82948e58692410a470c35120ad1fa60e387e8870f0db41c348df84ba402246cc36d1ff9235612b900a919f1dec30b48c989a63f72463c0351f2d227e0df8fc2912700dc7e24293838a0a4a0e7c1bf039d0d761a1835c84fb0d2413e422f838608ba116c1c3045922260d58f6e89c71344271439386de0e4a158c3470561077e0e081de84ff0d2413f4279869209e21dcc371077109ee1a4827a83ab06fc0ea41d1837e07420ebc1bf03ad0a660e28298852b071414a482b86863d421acc34306b10d5e1a1835686ab0d0c1aa438386da0e0a1bfc36d06fd10461b98410871f0dbc1c7439186de0e42207c373081d124e2698492892f134c24b43e389ae0f8a248c4d3092120a64158828902f20ac40b48079056201a3fec82b0ff91ece41587b28307227c0c140cb913e032a437c89f10dd1f1e44f87c690a3227c428481d913e22223d8c89f0f61003640e800c8fb720743ed47a9903a1ea23cdc81d0f35200e40e88028f17224c3c547a791261e9a432c89310c9230e46488c68ff323243fc47f191921fc23e7c8d90f9d21b646c886c90eb236443a48af91ce2392441c8e7110521ae473886a901f239c40747ef91ce1fba451c8f111451e3e478878e910323c4440487191e221c2427c8f1109d2036478880c915b230c46748919186224243fc8c310fd206e461881a911f2354447485991aa2162424c8d510911e8e46a87a290f7238443d485791c2215a405c8e1101513ce46f84f28eff237c3bf485f91be217a39dc8f90e7522ae479873a915323dc39d48a791ea1cea451c8ef0e7514fe457853e8f9f22ac29f47cd915a14fa279c8a309e51f2e45484f28f6b229c27941838f9e060a3cec7cd03051e3e3e5818281971ed4065406d8f3a01b2006c78f00191e2e3c5800c8f0f1e1c00647838f0600323bfc77f00193ede0df85171f6d0bc61a282f085e70d14179449589a61252230c4d508c1118e26a846288cb135423243e589ae0f921dbc371076d0eee1b883ba876b0dc41da441386e6104a270c4d109c134f62218d3ca11706bc845507d869a41f22dac4d90b6941361a5904ca057136c81550638392418a827c34d209d417e1bd905e9ff315447fc5011835a40427e8c76f1fa1408e2c69022a15706ec80c44258c7610927cdc36d1f353ea628d8fa89f830dbc7e0461b86a2186a7b8c4cb1ee10a2e1a8828a85230d4414843f589ba0fd2120c1c9048109160e482448487072412144a189b212821e5c379079519860e5866087df13741f743ed89ba0fb21f9c4dd07e50b061a782c0858b0d3c16242c7869e0b1a20ec37b08390c2e1a6830a860b0d341824303869a0c0a0fac1c703e907c60e381f083ef071c0fb42478392091a150c1cb05410a960e582a4883f0dec20f41ef838e07ba239c4db08e511c626d847088df136c23742bf869e0afa161c34f05850a8e0e582a2854f072c1534249839209221cfc377073d108e1bd842288d7136c235446d89b611b21b2c34b06c90d9e1a5836686c70d2c1b150a98bd63da2254c4d90951129626c84a48947136425144a789b2129a848c3772121423616e908ca0b70dec82d503d839240f280bc1b5202d3e5626d8f949f93072c7e44f9d869e3e722d8c1c70b6119065cf865b170219047104c758a4a1962210c5ed0c310dae05e804b03e5083e107834b03720dac1078c7505ae42a40dc8df51ed638444b68969022a386471180ff01fa2e240fa845909fe108470b50a9973e424c532815f1c362e0425c8b96851b07bc0fa854b0519427e7b581f50a8e0ea2849cb9f1a92386485790830cb62e048558e210882387c1e98e0ea10742a470d4805a13e383a3f2cb6d173e1d8c186834306ae208c46c8805068206c43f28f5902363fbc5a880f7171219cc15847e586820cec09781b105ce040408a80f301e22e046fa8c6f0fca3862107ce0b041e31d23f2c101069e25b44b481a1172e424c23a906b1711083e5638b6d173e1d8c186834306ae208c46c87e5042215541078df505ce04045cf8b6d0ec60d0c6c49083022a371c0db81b1140e29945cb80ad028a3f5a841c2e71c3225b44b490af215a420c32d8b8107a6388421e8e1aa1070ea42a89082a15b42b470f50af8076383c32d909f1c4142b670c90ab973e196c5c08e210dd610ac70d8e1702be3dea841c34f0222043c35d82bb03e6400c80980f52126055c0d0501381a603348158ffa9c6f00dc1c24e31897a2992717c5250b0213fc32c4c758cb62e7c63a8df49b9723643f24c759c1631d484b8dca9c47040c08a4877913e21da6e5cac716da0b9c3b182a905660ae46e5831f214a29926e5c34312ce38dc6e583571c46208c46c87e5041e00a48038e3098eb382c08883690222043c070896d12d22db4173834f05660aec8098a6501e603c45c08c75063a0c4c58e8b5d025e0c0c18382370e96008c02581a098eb38dc63a8e31087a38cc0ac81a1212613fc2a88e2ea0270d0c18f81a72026209c44f87c7215612ac841814f16ba047c09183070db62e42855ce33215312f45cb509f8882427a853c5ed0c2542960d88114a14706dc05e50a1825e058284fc02d213b19341c2909b906a)) (q (ReplayFast.packedGroup 6 0x2054406889d103a238c270849508561bda882cb910db644627b6c8f5172e02e450383f916ee17ac5cf877b06961d84186896d12d23e347b686190b9a16e42b1850b220a0c9c5ae910b206e447e6b680ad1b51442e36085a3095613241e886f917222e041f688eb072a20744798b88a20b2c7426e8b9f14ca0cfc25e807f0daa1d6431a910507a236a2882c7e107e2064404f82450615404e80984e2a16f2e5c0d68761061a12f4271889711361f047bb8fdf00fe42da7efcfdf02a143c62a381f291eb0c345cd88f516da2e5c0d7910b0eb60d6c413889d224223d45cb910b220a1df41978b5d066e06cc87848f5a20a2e5c8858b9b061a1dd4198832711ea2e7a88ec131094d44165cb8b9b220a44261868a6516da06a488e510594ca2e5c8858775173e12f40d4875b173644142719109223d125e09184b70d7e125a88fc30d21e5442e1868b9b218e442c19a832f066e2db43b68b97035e0d6c413881f113a3fd488f9121940e0ff480884e5170211d421d843d084e12b45c48ec51de23b9c5c88389082a197288fcb9b163a2d74877c1b321dd442e5cd830d14ca442c5b681a7172e447687e911ba1a6438288cc3bd094d43f61fe90fd140d445e28d825d1f5244567d985b2a2172994863830d06660ca45cb910522162e6c5ae8121140e2c7403f90d30fe1444e5a382432223089c73c47f183521fc2885c30d158e083c5cd90c706662c741948b5d172e434c0d4876b0242138c44b889d0f82054412e824f221544168828b9a817b0fdc05e510b8ff6205446582f30e6642ac3018b4703fe09ea87fc4c7077a0f6a863c30d173e43fc5cb90c716da06bc885910fa06e4382885cb9b20030ff41fb8a0716ee06cc80050e3878201e2863cb9b173e43fc5cb830d06620c9c47acb1d16ba16b487190c7168e23d45039037221544361de83f0a2171d7c8799010a18f1b047a885e1044e23147fa880d218e09f2871c1b507fa0fdc8718a0682ff1b0437c817f11c63fd413e50ff97362e7c3af830d14ca43fc5cb84bd0352138c87090f316da44262d690b7a16e2c72883c8cb0c1144165cb83fd07ee281c05ec0bd16ed440e09d86db094d02f604d81bb017944061ca83eea1ff2e6c87f860b140d43fe5cb90fd87ee43ee5bb81b7200143e61ca83f30e5f1d3c238460b87fa2e5a302c60b0e5e181287bc1a909c543d60d38264a1e7225c44d88af11861be4399860684cb1db41ad420f84ca281c1078b9721d63852132c20f04ca0cd419b8b1d099a2e5c1978b5d036643c42e483db207a3d8a878cb6d061a06bc58e876f06b6207c7fa8b9b21df02ec0468099168e1784113827ca1db1ec441350d58ede0d6a132c26514ca434c5cb426594ca2e5c10780b904ca281a3f8d0110f8b3fcc0a8426583520c3487590e116da0ccc1948b1d16ba01fc09081510f8a1f047bb87f1112e02c413290110122168c86a50eb87f20ff45cd8b7721d317247c650e789c622743fd50e587ee438e8008b76a1c31dbc86d835aa1bf046486ec10105cd436e7ea84e2a1b302441f150d79186182286acb9b1f1a2dda869c4bb1701434684d8650a19f1b3c25350cd90522332865cea708823a7a864d0bf09c9431e0bb82f2a18b048c35f90c3880e1252860c4e3217f227446550bd8bda3e1a85dc5f71f0d42e62f2827ea16f225c4578895101a0c341928b5d02421b0417986f9044a168c13650b59ad6359c2208d72a16702cc821d0430c1142c67bb87c4a15f218c41950ad8d7e125283fc1970235404e37c8f57915e225a713d0110c833de4059420f8c82083a6e4c2051c39083e5cf820f20fe2db47ab8b97206e2b1c5cf8763035e0c341ad8827113a422c6e482cb1eb22d426e4ce270cb62e040af8e2b088a37227abcb9f20fe2db43b1820f061a29940d38f5703122e5c25e81b706b6281c413889d103a40442718b9b07f22ddc2f590a920261f823f6c7ed0f953d5e5638e0b05963d5c5a8509f9146225284ec1311721424e0da8fe28f171e2c3da50838a46160283fc20f20cb06e47f15057830622a2829c0b10c0e410e3d988cc9c7717ac1f946478a3a42721afc52320e5083e563835f16da0c341648b9f0ec60d5c413889d05ce083c71d8646a06f12e45c04e3b83622e7c0808763022a057c32d8b81172e06bc25c84e11aa2392c23a820508822e247248e3b0d0a0e84238464796da0b2408083410c8e299280cc5eb0c2140561ca8470a0272e441d787e58d7e2322323cb9f0ec6420c25587e50c8d402e04880b29c6317ac30c4647822a191c84947e5836e2e5c50388f907f20ff45bb8b9b042317347c6420f958e0d7c5b6830d05922e7c3b18357104222bc4118dcb041e08443f285110a1e1bf437a86c116ba2e5c1958e3086bf0d7c70c865b1702388421e84451c36057c6e3435f8c8e0d7a804ce0f0a3a38827fec761097a1382402c4351bb50d7e5638ffd05ae2d440ed8b4714ca07641af8e191a92424c10281151c3a065c147861b0bea3f842c08e210a4e2012803c5ed0515205e40b88a09fff037431d82a69ffb0b24323820e9fdb17b44674647973e196c5c086471c413f76007801b01e93f5e37b85170df103e61a680f89f970d44809428786a20a1a7cfc36d1f3d13be28884ee851b071c1464fc5838e427a0b7c66902dd18960e086249f870d4481b4f97838a) (ReplayFast.packedGroup 6 0x450e12b8606a283156c89fc7850fa51ed6413889d09c91e363c687b4a27b00cc0445139835a2e5a81bc6d90611097e7a88b6d0ed6178481b8b1d04be181c46288cd1fea20a480d825321a9097e12f825721aa3fdc80d50379ea22db43b5807d226e40442558f5b206e2e7c89c901b044a44ee2ea826ea2733fd440f8fd1059206c408d4f51a02e2e7c0da876b00fa4274808889b226e230c7a88b1ca13b01f425584af213a059a89bc5e1112a226c7fa88c32036181c11285a304dd44d604785e120a544ce315865ca2630c7c3b1835aa25f06948958671863219c2896c08f016144ae25e876109c544a63ba9096a21f08c439e87410612064485b51059136230c7bb88951fea023c2f08fdb11ca08140594f7fa16e1d241844d618d820bca0ddc595048501f605c807c8157136c7bf407d972e3584503807d01560c340d683f916ee15f42f5911b16da43544138821103a22bc0dd910f173d06ee055807d0afa259c2f5911b03761b7c19d812f22564414055807d0afa17ac88d8b6d0ede0c34257912884f309e41f6512b815601f42be85eb22362db43b7830d095644a68338b811a8611d41f683951711446e3bd8618a2270d6c37c90c7915e20826b0ca071ac22e5a10bc0f3042d35868638d61173d431e8638b6d035a0c3486a882710a201f40558773221e2ddc04885c90afa0eac308838d0bb20f92887c07d21d31dcc87450ef844e0bca6b0d0c716da06b46b050c780fa06ec055877b06620c9c58e8b5d0afa18642f691128f4302242ad87850f4140063d487ca80fb2e6c5cb81bb218e0cd45b681af061a0cdc58e8265103e3fd41978b5d21de281c5cd8b97218e0c340dd833516da06bc8008337163a4384255876b015607e403e8b7721fa2e442568b80a1fb1b3c2d5c131223101f613288251186209c42887b10bbe02441f286070c1243ac05985ab00fa4122800d001037543268648606a1a715f480c4fdf875e0f8a3f8c07f21a506ee5cb81bb0156443c87e87f116da29940d4830d22351fc60dd8fdf17361fc41948b5d0ee62c742e486171f72444e2f39112a24b0a2414785f1048d3f7e53281a9061a3f7c88d8b6c9fbf3f7c47680aaa21f2e6c2e48e30a213148401c837f03aa43ce3ed8836a1a7023c11380b1203640b67fa87aa9fbf06ec3ba91088227065c08947f183761fc42e58e3101553f5e08282c48fe302e43f8496b81260f923f8c30d173629940dd833316da281c0d38b9721a6202216ac4bd0fe106ee5cf8a65172e0b541a08b1d03762e6c3bd896b2241365e36d84a892d712f43b080ab12d60fe46cb496b80fe06a418684e3112e226c3e08f771fbd23b60dc88ec837712f418687f1140e06ec872830d097a16b43b081a921e6138a3f8c1a907fa01fc80887f1113605dc7bb80b085ab0b548878b9a88cb19cc07d846492cf173430a46718d8204841a284bd0ec206a42688895112e20343e088af05e60bc40a781510df21bdc7eb80650b16188c06185af11721f9c05f84f3045a0a5c33885e311450b565328b9f172e12f40d4830d05aa2db4890880987fa438216ad121064a2d743608121068a0d4c25e87610352134405581f9061a25ac4b383fd2022225444b880d0f8222bc17982f1029e1be48168fd70b16188c061912505be202416a8ea4a24f04041615125817e13cc14b86710bba228a887cf6d015543662ef90d8a217023c875c35b21da02c286ec6d502660a7c18550b784623e1a81dd0cd0c0d3db62e68e318afa1852476c2df1fc51f263e488ec9b2f2ddc2be8e3091eb04a436482f2841f365c12e8e8e815723d40558773041e3db42e490b714ca0cbc19b903aa16f2e5c8698b97035202ac47a85c91eda1dcc107830d21c22db4199832920772c747778fb90c2e09442f382431cf13db647a80ab0ee62e5c8759120815702ac5cb8f6d16da06bc5cf8d61861a443a6a1c3af077a2e4435f84910dee10ac5c047e592da25a41c5821781e2008a055c0ab172e3db45cf8217067604bc05c8a0707f22ddc3f284ab095e44123f2c30d1eda2db45cb80ab20ce02e45038d611ada057c6a1865b170211146b94217861a2e5c7b68b6d035e02ac86a881f1fea23d45cf85cd042e281c1fc8b770fca12ac25783db077a2e426e5c24904d91f967b68b6d01560c345cb81af21aa207c7fa88f5173e173410b8a0706562d746b08d6d0fca442a6b0c0ad1b5206c40af811921ba045210bd03b01322d1c10b87e5844a09b2055cb971eda2e7c5328341067a12f40554279872a2e2423a8b8084270ebc1de87e5172102ae1868b9716da06bc56390d5103e3fd441387c71046372c47a90b7140e0fe45bb85cd1f1a185439f85550ade158c89282131ae20ba44b689691a7e09b40558fa9044a08e411882f50fa2142c5a38d61017e187413c81db05294496056815102aa048c0708b912152448e0c48197022942de1868b9716da06bc86a881f1fea23d42e6826d044a08c45a390a3042f023404d827d0bca2dda109c213042e076416482cb16a242ae08082c49edb2e7c7b690ab216d442e255910aa1572e5c85590371dd542ae1938b5d06622c740da88f50ef6083c5cb830d095642ac50381ad1b46093c88550ab96ba2c7485580bb168e025411382411cf142de7b68b9f14ca42dc890c0b9140d442e360876109922e445c0812905e6))) (q (q (ReplayFast.packedGroup 6 0xd1436088a2a37306240c88160a36f1db4875c1ab21d543ce01c837f21e6074a8dac1c9038e0a2a8d9c41908e546c63bd88ec8c6b18e431a46f98d821be23c6c023211e1e328d7c035039d46b60c487e0a29f024c8a751ab8e7e1d3c30951a983720d8a8d3c02b040e147c8d2c05d23473eec0ea51a1808a00b402e919f8f2a0e028cec13b0db612925c4c7611711466e3b084af09c536063a08d81051d23260d683f91191466625e8af0a32f081c70e51958a420e128c9cd631d56082c7055191896e12d45f847c58352048c25887c509c1463e6d5825d1c393d3e6ce825d1c153c768c78f1d0d2a3d3a8c7c6910d2e3c7a8c6ce191e0209746d34b818d7e2e028c5c0db01ae06828c4c167207e04b41235187869a04bc0d04bdd825e0c225ecc1310786129a5e7cbcf07f228aa5a8c3f9176528ee12285ef16a1287e50f8bfb14760fe45ee4a1f943e0ff41fd8bd8943f28dc1fb8a1ea30b17dc05283f2a30714741c1909b0c9146061278c6ca2ff093c6a4517d825a438e04f90e2a2f738346cf824f1ce145e61d0821ea2ef0c3c47ac22711e945d61d08222a1ab089c18786c902524354179880f1041458e2ca8244a0830cbc820515d835e435287ec4c721f94536097904ea26718c432e51218356406c3b68ff5103e0d7287dc07f1b111f9636487e4a1cb228c8ae4f799ef202c2829c76b035a414a3cec79d0161350e6a18135054142ee294865896db17dc5b650a98512065c1634d439f92350c151509d8b3a091a809c6bf0df13d5e3a3867f0d0a41442524d438c721292646c32b207d2e7e15f867f054d2e6e06882a0972f04342384b91820611c25c4c4e11eae1bda0bfc22702fd2e063b0901296ef423c1474b6d814a0a3a3f2c22720361f941794b5d87e240f40d94b1d878a04e42534a07894e25a60c887e084bf1cfc3a0825e919f1f240a847e5901e1fd23c6c2331f0d182e081901486d30644253421383c20a2c144874f042509e61f283e30a6a1e341dd425f83c20a3c109c197058906ce05290ba823f20dc1c140958f0a20ba03ed121042609e45cf81b10426025403e811f207e2d7208fc11f04be2e5c1fc8b770bd606cc18b8313163a2db42e688ce836702e404a811f172e01f450381b3173e1dcc2e489690e9a1c920d9ca07042606cc0c481b506d22db20d9c1b3140d0da612f811f172e06b486a8821115e209c40e889d0ec20fe45bb85eb21521f845c884af1a86422a0d9c25f042602545cb807d213a36dc0568d76823f2e6c3058a0721f6097c1fb8b96817b0e541f94095842601f42668b97173e025405e811f1736403c5b6831d1919047e10981b321ca097a05ec095042613345cf8b9704be281c1fe8b9b06d22db418e91631639025e1a6914c812b084c5cb84cd173e1d842648b910d7e2e04255807d017a2db40d7906706b6444c23a88271042168c5c4881d115e136c08181b10dee10ac24a8491023e04a41d78b5d069a06848998a07012a025c0b087e507b144ce12f83fd07f22e6c5bb85eb22330e541f6510f9eae1382646d10f16392d462cf87e0842702e41094b478a4a1972563c6cf2231084e1098a0704f302f413c4a658b96185a13ccb6d04be2e5c1fe83f917362ddc3b985c90bd625a43088351069e15f42b18b4716a20b9c0f88ac70596076c6464213973e281c5cb8a65017a2db40d39131104e207444e825f07fa0fe425e908b17362ddc2f5821304f125b61cc83ee817b2e5c12f836900fa403c05e8b9a86d30da4503496984be01f44b6896907f22ddc26e85eb0b9218442b1856f1fd21c84899875886d306e43058b9b0ef601f41b451739ed60eaa305c60b04bd045e0808116a1c306bc870425f8172097a8b8c4f70a0619728b7c875113145b60d88166a2d3220c44b515586b6054489cc7c7104d232604880b084bf097c46450e7a1e60e12829c5df0122414a7a8ceef04b63852464cb1d00fa3dfa12fc8c9140e45a45cb807d1d6e2db412f8b4722aa2d741898f5084bf2db43b78da3227201f4047825f173645b43b985cb0c2e09bc2ec8749044a1c9413e84ab21cd45b66d1913904be2e6c03e8eb7173e173477786ed0cb63bc28b5c7730b963ee28b4ca6511922db403e8eb7063e3d465cf807d0baa09ca464ca0700fa23247a88b1d1eff3adc70a82591b453d4603e81b522962e6c80b8b971ea22d1c7bf8b5d173e4274808889511023bac5cf86c100fa3adc2648b911702196c09484951de210d43768ec507a63bba464c8c9173601f48b3c77b212d45962be85eb2235458e03e910f8b9a09ca464ca6500fa281c4648b1d1d6e0c848948b9e9eff443c1188369030a06247bf51378e9242da464ca65226e2d1c5cb807d1d6e1dac5328da30292404444a889b1102230c4648b770bbe181c2d1827291930fc42fb80a5075e0ef485b8b9116ba1b24464513780fa2e5c75b876b1b4644dc0a49010a01f1dec8074d61824235828b0c12b025a008a6b0c3191ac1457e09881668f3b3ddc3ce515d918a181a820c12f2081456e296865ca28717840478853109e1ecc3fe88c5228545662f0808f112a226c7fa8f771186450e80d91430161455e39f87470e4923063d488c0a2ab08c41345153844e39c28a8c67d0eb1453e2f283e2a29b1b5418386358c6a1d628a5c1b522931dec1b451478bca09f28a2c1b5207d) (ReplayFast.packedGroup 6 0x10c45744c19a4f630623c3c371256203243c34d01a4f633ba67dc4d917d13266247848d20ad324e26d84dd1926424467f4c9589122f9423c8be0991f136c26e8c9921223412613c48917d1102e3cb8d3719b249ec6918d111a5a10ac205411f806602243d4811e8f4716542eb4797a4f233641ed8c190f2e34b4691840b0f4634640cf84db031a136405b8c27015a28cc2038a2e8f4734646968cd9033e066c26d818d09ba11d423d87a31a02424464a80b7184e081405689d3146226f6172811a8f470e341d5440b9a32019c1b884db09ba1e8c20592a91a01102e68c819f09b6063426c84dd2122325405b8c27038201141029287004e02b402d8a250f26102c3bf47a39a32067c0c680b72556309a3cbd27919b2067c0c68c8f1a42345426f8797016e4aac60f47979a2a019c0cf84db031a137467d83e119fa424464880b7183e01141028027015a016c4de8797096a1e8c0414cfb831a065426c84dd17aa12d42598a7917b61c640b34c8f89122ba42138d17191e02b46114c8f833e063405b89bd89b226f425d8a3295d312240cf818d09b213745e48be515d20fe460dc0b714492ba626c8be509b62f8466c87430ea2137468b845908f233ec5f490910d72323c60d82e5040a2ba260cc19f031a34246868d111a0e109c26f80b72556306295ac4b9172526f60c6819509b226f4519816709721c6451a52b38a2a00c40eb52b18912491a957c0d1054d4ab61598f5ca4bb18c492e48a78d32235c45352ab815a289a954c45907c22f1a953c0490a7a0e427ccc4db16f1218e31090951f311e1e4318786a0b7136c26c841f20b6006c27f9002a54b41dc34f4f919f220eea3c4c78910654a8e1fb8be6950306340ca84d901c205140b1848908662a0294bd29701d52fc626c8a8917d612c45f852a185d20cf27cfc5191f3d4a7e26c84dd253b01dc2cf83caa537034494cc631054d4a5e3dd883307014a5638d84cea5271b7c26746f5a18e1bd2948c4db09b21092947c2f506714a360fe91a0a51703ac84ad0950c9d451e0499146906b00cc41a52898b92184a43dc87b105d4a1e26d84dd178e0fe451152858f461e5a941c76d0bbe06ac1fd90d706b94a063b583fd202249fe85f8608a1af435c412527d8f36489293dc4db09b249da93cc62f20b549de069841e884b0dec21252758e3a057c2675273951212bc54052718db604ec18451138ec61afc889526f83720b8c7f1421d838e087234dc4d1097219143ee90770d3549b63bb86b8a4d70b641624095812a1562934c6970406156a933c54724b113c612e88c6882713c4209520380ce162490147a58f761e928ffc3e114393eb67d691fea4cb1a4423e5263a27e074a930c33704e5497e36f84e8a4bb0bd4153525b80ce16241dc4c318a6a30c2819c58b04ae40ca92cc2b303e9495e3688720a4ab14d42ad525385660a92928c0c90532492c0eb524f890e0eea926c49920bd465601c9194a49702fc3e85155834e45523e1c1510d3e235c3e152478192491a924c5210072075a873c5210072439a923c6290825491638b923d8a52197a91cc52100720e0a918c58b0b6547661898b0e91bb14a48ec4803905223723e5c8030f95486e3b4835c964b0c7c59245af8b1616ba905c1fd03a9469602281fd23493ece1a6834f1735328e12e81d29943019c24483ba99133ecc2d74c31808e4912606cc89241630c46068cb8986348e4636820b181d303691c8c0d247a491c636851503a61f4c3c28cc10a6a18042ac4c0d99b630cc91e924718da48e428a834d06a2303c105921303a61f643d3921b010a30340319230981b48f49238c6d24721454644920b186232846068ca3008e082c0568fbea47b48f4636524798da00c4619524587c20e428fac2eb23e948e691c8cd4a48714d42ac5241811223047c5523f90760ee23f5c7eb0f4e479a7e9c0931fa548f6644824b240a326c1278c32a35f3eec8d7523b8c5e412a91cc34f19120d447c0818b043248de0cc811aa46b00e40168c04a46718bc28552318b2a09228edd1db03a51fb62c687ed204548161a6834f06a2090c9028240a45f1e64912522d81921dfa915d1bd0fe62392914c5290e2e195a913c44d21314896023805ca44700d410391a4a443140c32c521f8c5e414290ec7190cbd46fe1a7834b237d486e0328084a433167c03b8248a42f00ac44f52158b1a0ee2909c0ad198120fe431883ea42314548a0889ea41f147c0ea520d89ae024c0c151d38186474a905c34f06a248262a8805303ed481e2bc86b0a40b13f400c81f6a4071f443ec87d510721e9c45e83b9010a0fec2d752018a4200e48fd51f980ce47e2873d0e703ad47fe30085aea3fb01ac2c683baa3f7476c0eb51f98fb21e9c04451f78c5e195a0e7c1cf23c7478c04251f5800600141178801053147ce3fe873aa3e30d341a881baa3df03ac84a864ca3db18c415151eb86222d7a8f4c8c10111479e0328088a3cb0bac2c59032a3c71e8c3ea51e18e32196a8efd1db03a947763178b46a3b71f6441ac8350705476631787170cbd475e52d8a590626299a8eac69100f9474e0758f93113d474629a80470725473e01a80eb1f2607528e6c69500f9472e31480c9082147260eb91c78c9a471645687d6a37f46fc17351c38c4619328e0c62f20bd46fe3a287530d6146f62f08606a377)) (q (ReplayFast.packedGroup 6 0x1e5403042b9809e0ae2401cbb107f22f0234fc35910061a7a973c66b0d354b7e0c892df05114b9609d8131067d4b8e17b82a680b71e4c02d501fa03e0f723efc7df10823f0215cc2b903e93e7e0168f9e8f6b06bc3da52e18f020e4a96fc2fb00e6449296ec2fb048d422e8458fd510551ed63b787b510554b6e45a805a9e9b1a4c7a652a5963e01f43228b12a4d74a94272408b83c249aa043c08b0006021a598c3f916614b663ca88d8a5af026414452d5850617e23c3c0670f0d025604a83828ab314dc2ac52d395be0c8452252d180e609123c3c1c50f0d494631492508fdb0dc43f6478da36a1e32283c67d0a0d477e0d591de8fab145c3ea469b8eba1a6a5c0c4af170143ce29090f2a3a700d48e9522b8bc248aa967d18f1e15414e1fd9052a21706ac885416f88f205ba966c441257949d62a092749a6f06b469b4bcd89622f32651c03119454b2e01a81d49c6f144c71b44f1837e13c2964c033070948361a4920ca3cb09548f25191896246426c0c0a11b014b1e0d5912c85ab0c8416a4809835a2022862c4b521893dbe25a8f6e8fbb13443ee4fd986923f620f3c10903cd4b1618d90f498cb00ac632526b820249aa8d9c67d23652f662648bd8a263069c898512b835244aa563c4c7158d16ae26485aa918f06fc463482b8ede20aa7b8c4d91ee14b0e0e581c925830cec95fc341002f04bc1854015802a005c83d48638872218a95ec51d07094aee8928240a573057c07a45078a12141c7ba8023073a11c295bc0cd01e94ace1e0809f07dd2e5e3428b96a55715042a187588d3711ec34d52a982621292949c74f0e9218f483d5287831e061c0b145978b2e0f2a93ac58f0a46142a939c7570e9e136c085847124df01340d041e783ce0b128cbc20d232d487677492179ad602b46d351df86aa3fdc47251c587f22c6282ecc0d03fa303a7d3d0591a8207d27ccc635054d3de62f7850a9a6f023c1fe8f79202123e63b788f89a5b02441fd85df07c9348e3a087490e3d32c63b886b0992b1de49374c8f8bbe4a0260ac42d088a110c7d38cf8979b048c5e64be1835a0fe48cd4bcd83520542450c8a110523f42431c03510c52a06311829694ff30540c681950aaa34dc93c8a7f188a348420480e1191e2f340b18555081234b40a287550e8613745408a8314ea34341e78d170c220fdc5424bcd8eaa1d0c26e8555079a0f4c6868d310c222f3468b4a7f9a6e49e460a87550e8613742aa8a7f17c231046918409079a0f4c6478d091a4e184468a8bcd87c218045e64be18aaa2f840708cb097c3305422c8c51191e3e6253fcc150aaa325421384590956136c0c6819517c229fc0b180e108122f8c26f8c3c97c3109c22c84db17c212c45f14c95895649e40c681950aaa3104204814501c2323c0b18c951a292f8626d84d908b2109c5f0500388b2472a573cae708f22baa7d3d27919dd34e63188658994349cc54147c58ece1f12514cbcd17da0fe451444138912104c6504d37982a0e342aa83a2992b137c5414c8f992a49e46478443086e3482647cc9524f2323c677842d19e532566478c9519f211146794c95889a110c6994c8f982a34dc1e983cd20063254222842d1f4e49e46898c491a7209746474c958a2a34346228d17192a34c27d3c5151882342468a8d27192b0f8464a8fa6a00741746418c7f088a49e46434d37a00649e48e28d37088a34b28e2c44b087e34ca801d003228310fc2198d20a007348c2168d2c99770cbc3914c8b81a203d260accbb09ba136c8488c8a981747140ea4ae995d214dc29a8c0b09ce14bc2aa802b041607543ec8799182a0eaa075c03501d5324626d84dd1922424467e4c15a00600fc02e4c0b89b6137460a909118153ec610592169f5b07447d2c02b0fb2346e3cc805c9a3307fc1058c0a95d3136c26e8ae89a2314a490e4d078f36210a681c42719e52f5e5e484b917ad337e01c91de9963102461b4ca585660a8a615c2a5061510262048c6e983305240444b3b897a2f923eac6eb0c91102e00f80f48813102c66c87d508124a7c6528031185630641058c650fb21e6402d80ad1a3510262048c5096730acc0f744099962102c94f87d5194a33643aa87430c2609b4204927b199110260df85150b16136c26e8b3919764244645853708112ce62c58535081333141b984db09b218047d68b3908122cea658c40b193b4a7c64e4ca584ba093c65247d588164a7c3ea824f19391f560188cd90a2a32c441b83830fa932c60188cd90fb6319460847d588160f3c65b440b881631446378cb10062336428a8cbd19be09747d4858900ce1f52658c03119b214541e98cb7070620dc3ed8d071a0632c2683c4d924e9340e12c92b299f745040e94c9787c24a9a647c50f1a3a323c7d283e1192b22e441c925a8fab13643ec87d50f4e22f404485b318d704fc9494c658a2a3ec2613c51503a5306626d84dd008e01146819091192d2fa62ca824695d314dc29a8c6b212231e2543c1af0ede0d747ea908a8f2f1c6c32f440b831a06543cb840b18ca058c6348cd90e861d4463186b10d2210f467d8bef09622a1a205c79708163064574927b0e861d4426c86b1184e3254244842717d13256694843d17de137c68a4c2789b234cc6908431184d2ba62058797183249ec26d84d915d234cc694842719292ba666c86911a42) (ReplayFast.packedGroup 6 0x1fea2b2c5650ae23fa281dca7f19b103be3b6903b06ad03a63bb8618800b03bc00280e8a29b2dfc5b189fd25062dc277dc52309fa16443ff8580960305140a48dd895bf0ddc77d4ad1948a2b7c18c8ad094df12ec2568a6e95f72bec58084b71499292e25d8a4aa1ab36ac1278e7e90c7147c43150d1835e43520b7c4ad02dd3eee2cc8fba97831d945e0496b8bca25aa7b2c02d2599328e28d8ca289971b3c26542c58d0a0b125d8c55117613d8e08391b297b31b5c5ec4f45865e453264cc4d319313c3672f81fb1c393bee2a4850a9c7b4dd434a86971e1936ee7b18e8f1eca093c6d64ba79e8a2e9c6dd824f1c793a2e1e6934c9d0f35e422084431bd139b699e8f949bf30e545cb4dc19c323bfc0ff8e5a9aeb093c7434cdf8a42337a1c1c51d006e11341c148059bf2201477d420f841e37025d3cf451d152e8e5d182cb05a22e9a6a8cd511aea082c0fe8e6ca183152c0f84e659cca4de2837c76b2182181a6efcddf26f13eee2a592d49e8b4e0c6c682571c013a3e7b182511ec939167858e059ae2082c70f420f841e381412b8d8e9b833a3c6e0824f1c89399686693709c93377c1324ba397860b3c5d14e2995b22b341668afe9bfb06bc0d48a449bf72a7c3da8aa89bbf43346ef4df180d648526bec42d087e3d126adc445087a10ac6f84a5585d629526a8cd5b1aa207fc6be4df79b12371c0a28e1a949712b45254383a1a20e0a3c5c0490f1535d672482051bf535760e4826a9aab081c6aa4d57818a10dc8374d53805601647dd81d69a97147c7874d479bee355c6a98d470406352a6abcd57041207ec6ae4d579aae35d26fbcdf7041a08041038dfc9bef39946fb82051c51399610581fd1cc94e462a581f2a71f3c3c2268de69aaf07fc6ab538d8a6e4e2e0ff9210a71300b43235009a012147c2908ed088d311a42544fbd83fa3ef29c3c6230c9d39a6781844d1bc135e67688ec9088a376a6b7cdc91ade35e46a44dc99cd237246fa4e69841607f472f4e359ade08246a44df99df610e42268ec69af3082c0ff8d549ab318843274d4d9bf235e46a681ff1ab137e67348e35040a37e2734c1fd041639a29c2cd6b1cb607f470c538384a239e24ecc9d916053ef60228fbc841f0944107538185064d227dec02b1f7a07529bfcf73023535ee21484411af51e5646c802d0f29445612e9114a6b718ec9ad41cf80ca093c0e7537d8a3607527a9ce1504ba368a740d37d1ea63a041268e1ea6fb39c476082511c19435e3b690d721e9204e40987f9228d462e8c5841ea6f719a434f53798eda0d729bbcec923b638626efc76d0c0d20164028dde8c0b42fc30253759d4e3bfc3498f02a6e73fd413f50c98ed643227eac1af0ede13947ea915c82971f1c0a553718eda180a9b7c76d0c064334132532ba0fa4cac827536d849e3902230c66908c14dae1bb837507494da6118832d04d53586069863c902f44ac40b8d608f071e143c15367831e065c03c8f72a6cb1d5c3aa859904924d4c03781a0a6c7191423d84b917114d8614e833ca6bf17349a55001839209a20efc04903bd199e332866720011be637c8d60a6bb06bc27245d18ba2142a935c7670cd211e4935535b81ba108a9acc9f900fa0b344fa51db8a42476a9abca09063e26d29aac39900a9443e25e910ea5ef1d5c3aa80d525ed4d4e039931c86b31da41ac53518a920e7a9a7c63105494d3604d83ee97831d9c3b48bc08d3f1da434f4fbf80563efa98ec59904912efe25a8bbe8e5b4c74396534b839209b2137c26f060e09229a2c7570e921d543a09344a5bf1d5c3aa8283050a4b7a7d0c7570eaa4cd49878fa085ef036417b82a0a6931664122534780e606829a2d05903ed4d0e25d908aa6830e7c1d5533f854e0b1a99ec10d26360b1a99dc19106153d9e0e481cb13164ba44bd46f99ece1be299cc0f7058d4cde0d692e6a66b166412151258032028489250a98392071c0e590a8a66706b41fc84e4a66313fc28185f8a65f13342e48d22a65b294c1888b0c82130b0c160810903e54b4618292d1060d4cae09b8244a653163c2eb5327838e072c1605325a0ee1a72471c8e30ded4c8e26a90c50d7e22ae44188aaa64315042c044538c7e114a7bcc5f31ef1251e17287410e9e251a98fc3d307594c761bd837708d54c6e0e5837b0c76142a4a3c57f0d7125164a289470a154c663a0874f02061ac4317846ea62f0a7418352d78392071c96b472d9eea11c2350c62f0cb91a76350872d0d394c560988422936f06a44db5313898e129a988c52b07594bf623892fd08d54c3e03782448f931afc09186f70f92053a986c645157d443e88786f88997132c88e530b8ece1392984c01f0036029a983c10d058d4c1607d8462a6071d043a786b0a103420427153018ec212e427052ff897a0c7c84552fd820e108a97dc4a7094204d482550db8ede436c41552f98ed6139296fd2df03414b6e29a9210a487011c96d9242a5ef03640d052e5827604cc21142c5821a0b12971c8d70d31476e01c91da919f036497148458246233c809416da5ca129a0aac8450775054e0a9816d02a94bd625d8aa2a5e7325432d4b75889a439a56dd0911ff60a22567cb75140a0fe45ca49d995b60b3456749cf93b2273c978c3f713ad4bbe02781f4a5db3ffc16352eb898e1c7a974c13b06152ec602981f28f2b)))) (q (q (q (ReplayFast.packedGroup 6 0x4e423f44698662452220dc10321490ffe1de83d88793431c1ad437b872e0da21b2c13b06fe41a41b24375867a0ef41bf43658db60c1a036c2e306c9015e02b806c82e71b6c2d540bd8cf2405202bc17300ae0ef488c405780ae065c3a783eb08e1015e02b8375017a0dec31783b5872a11f21bdc74f072a4bf21bcc37907fd0db61bc852906d90dd67b4874906ea063c1de846907dd0dd63a7901485631d0439f93b0830315e430c406d89aa13445c2405789aa13441588057072a2e1202bc2b119c60604036805708e6135426883ed07de1d3c0cb90151709015e15884d509a20ed402b82b109aa134424140578562060402b84d509a20dec1e482b109aa13441da406d8562060402b84d509a201b420d83b506ea135426883c997c610544cf83c88837135426882b100da106c1d0848388fa2f8a20dc4d509a20eac1dac39517c501b61da8ce300ae060415883bd090601b4278853f07420fb41f7874f032e027c051901505620dd40c0805709aa13444d08f7908360e2c011453f9a5e111463344f1877a0dd426a84d10076034c2788369072a0e644d0802302fa2c72278c0d30076132407a44c1872a182c3a783ec876b338c0c082b1077a01b426a84d1076a130429f842b1a4a13c460e453f856201b426a84d11a5e3084278c3a11d1602b423e8a2e898330fc2158c4289070ac40c083970be60ef41f6447f826a008a239c473088210f42158cf5093233b2239ccf1086a111c68f84991a550f267bc83ed07e60f240cb93cb0a15060626b84d309aa13442398bf517aa060423ec46d08d6065c3a783f288e7015c26884d309ae2f540c084d517ea26941bd92b308e63dd41c583a488e74f2c80a874f0cfa0fb41ffc3bf0a150ede1f683ef0e9e065c239436987da0fbc3a48368876b1284251874912d10e0e9018fa886ff04ec6cb42b189a2135c5b9417d8da61b5c285417389a613445c640cb8a8619f4285406d99c601b430080cb09ae13441ff885b10fe1a4426a84d10905032e0368c2102fa3202036cccd00da338c28880cb196901b60b98cdd079e310c685806d108e215c61084d709a20ac20b9ccdd07a60f3c67184d709a205cc21e8c471a1e01b44238857080202b4612417399c6135c268817310f221f441c8859080230d403680ad182d0db62c9850a856302b4200418189ae134c26a84d117ea0e545ea417d8c02135c26883ff10ba1f6c7d8417990ae211a0b9c4d509a2499202bc389196a338c02b850d199a032e26a84d108821a441bf887b08f901b626b84d3076d015e67184f919ae148c448882d106e130441c87db00ae30a460383b500724f8460b8c1d0932417c60084f11805015e417885709ae134466e840107fe02b4616806d00ae337a036c02d106e1f6c7db84ab106621fc3df850d0e6e05e40b9873109aa1344036844d118e488c2d6838311b211fc3e1406d89aa20b43c084d7071e20e41da850d005a42bc41b879b09f21f3c8d3805d03f207f461d881109aa1e0426b838f0fb63edc0df80bf06da143439c87370e6a05e40be806d249209442d382f309e60a5429f8807056101b626a878109ae0e3c3ed8839076a1434857836d249206fc39c873702f205f40c082510b4e01b4279877f01961f323e7c4d50f02135c1c781bf10720ed4286802d215e1f6c3cd836d09f21ce439b91a700ba07e40fe87cf2492169c2798c3b8c46313461f924d1875313662c8c5518a63fe462648d9889a001214ac6230529224628688d91852301c01c900c8983130422084471a551306419889119ba334426984d1098142be21a8385215e134c26a8621081d4f8626984d5086a18849f0838689831bac26053e1a15e103a9efc85f10f10ed626b84d30b120ed21dbc067076d01a63f38069045e04943bf53dd8c520a5a99ec4cd26794f6e3ba8364893b1274211841f27b319f45c853d78b120eea745c3a11d154f5625e831f10114f4e1fe83fb16e5436e0d790daa7a34cd49e7d2190fc14f3632986551ef115b61a7867b0eb115862b685610a1535066a081f6a7971a04238509d85fa42729e1d3c30515472628f91c8a793006404e81f50c354f1e322807c8c6718dc3198758a78b19f43ac863708e54f0e04e8246a783151c0fa53bf8c5a18ac3ac53bd834a0c8403f8150a7771b4418553b98d7e12cc37950b9863a0d6a049c09321714ede2f281db11c9174633b86750a1516fe2df85d0a76b177c1fd8606a16706ac048876d0bbe0fec85953b385ba42aa9d8c395275f40540cb83f2a75b159c9d653a98ed64ea29d6c5731fd14eae3b8871e9fb7155c3b2808f1fb61fcc7ec53a9835a0ff427253a78ca632c29d2c67908e1018620d84a880bf0184000805e9e1b3c0c784843b1da1080e7868209040637d29d1c59307954e862a68758a73f409c0b1539d81e603c41a8908f034204b410b4291838e0a429cdc1ab1c914e6616c8f58a72f06ac1ad51f389ae0d242f291f304fd4e5601a81d51f273e4c07252218a5248842eb4e878c5e1072734cb6316260c3c5aa4d799d0e39a46bc539389ea13f42eb538387f646da8eccb0d23b22c7a9b8cecb1dea10dc6f1533d866e17543934845834a0c8403f8844a5ab16442eb52cd8e921cf430952838ac615bc7f4410d821a2e5c7ca8bb125d948563a4873d0c2d46ce2b685611fd115c68a3914f10a2) (ReplayFast.packedGroup 6 0x2672148c4ab180d0956052830d052225f412a9001126d09560e482ad20a6095412d8e00855b072412982591c010aae1a381cb038e07243b681ab1d2a39e472b82ed05de0aac1569056a7eb071c0e490069357252c0e381c9200e26aa9f9c47b260126ae4a580a525ae26ac9f993ef122a0fe44cd53f3838e3f9a4d5c94b25ae071c4d58fe727df252c05293f327de244a9f9c94b014a0ff41fd8998a7e3202487093ef87ee243200bc1cb0392005a9f6c93913260c5c4bd498f9286263c18789828523072c0e48303060a06443a4829090f706ac43d40a5814a17dc148453f8a7e23ca9f5c3a107a936d609888589aeb35d46da53e9839245ea9f3c5a326954f962bc9018a7c7072c0e4832d20f94f860e581c90656454267ac333039233d29a3c13b268d1bf6171865a8df71bf439586faa7bf0a6c1854fbd93b6274c23c89d695eb14847de4ae795ea2b9a70bce19085a385a9eec5370a2a07fc2ad53d18a42144c70e53b596fa0ff44fe53b39bc221ac6f153b183fe474a398d36b0daa1b642b0453d8a7a1cc2844c91b12be12c44ae4bf9896a12fc25d8bf88e6f1cdc844538386322dba9aec1a9034e069450a53478396072436d830a830317ac3bb8180a6172e0c18f8a5ea26b0ff489a52078eee481a450c76f11414c1e2e6826aa5ff19cc97f464181220fe43209332910701fc1138d9490ff220c43f5305907237c2405c80b0fa5492e3a4872288a70384229436783720b5c3ba832906cd42b6016924a82eb101c2318175215941b6368832d20d92bee36081af15f522ae33488ab11e54bfe20393049e630ff430348a191424d726f6ce6f1c1609447564879835a21e26f5c73f21552fd669e8ded085a3cc243dc5df17e912162138dea8903382c8ed8e9e8823120422c80c90c524f7c2084381890a21ec1c052fd88823b1a96cc2e502314b26139826d064a092294cc76d0c1149fe35f87630ded49a61039108a2ab01fc8aa52659c3239ec1278da6a4af06543ac4db184ba36c2811cebb04b2369a160c67b0581200635b807c8533032417582991002408a8a8c12f060545268a8914881f303e41fe9104a4974b6402e52338e8e1cf435a41df8a7a077a917c7470e413a3e2d18e8e82ff0c5c0bf5227835a0ff48375169897a06a43b08475218a45a42705223857607d2858d0b1179941360da833520991be618c86f8a407040c23651ef919240b48a34729814a1ca221ac51d086947ae94c8fff01b216d2471c6bf218a1d74322888111c518de31b841c822f0b7408b51e58362461a8a8c31f23ad45268f591d6a23306e43bd82d71fc52bee18993629497292c57d50ed8c66108a850c32b2141431e16b9078a10306a4258908080eb01d41e5437786ee0e6c9198cd6a15f163c2c88758a14f4bfc4d94e6d87361a14736509d8a52308284dc5d30b82142a81dd0350a1616547c350338e7a18f259ec7710d712cc624c84ce8df31d8425e86f8900f0fc440349ed93da2cc459e5015a13a0d843ac4ae395c60fe457e4ff9898e16d27efc71b07b93f6e19e82729ed31ae43b8865e9e9b18bc2114f4b8e9e1d0435c4e938ca619542854e47866240e2721ce430d26391a745cf4d1e952be623d847515f1365e3ba92569aab0ccc8944d2f873e13f41e54d2b8cf60b1a678c59519e1106628e9226820f0ddc1cd810708de10642854d258ee6186268fc62f06d9343e4e682cd13912b3656c82cd1599342e39f874f0c3133d62e5826a99e32fa4121806f051d33b62f5935099c73bc477484411d8933760818cd78cf211ba668c1a90962138a666c4cd07b910863bb8579084132d61678b48991306b49854c818b921dcc8534c6782024bba473c8e71c3e09646d64c598d0a4c1a62ac49926b51fae3f5903298a71b641854c4d8a6e49a2623c045188d103602383730f021dfc20691d0900f201c8484c4784020172621c1f51f02012c7c34c3f8a5a197a61dd22f0fb130d633d93b2815f43b40574c2d85be46a23bcc12106320542036c77900d90906120809f27a130a627b85030cbd309636f833a9833019c60c4c218c5e197a60ec4992381305e3d387d903ad302e8f287e70fa23ea2603c82710a20fec2ef80911fbe209446193b50b460f6a601d03b277d300626d915097eb0fec7244469836a11a25c4c621018a47ba0b8cf45060e1b5432f40b59cde3a4c1758e9c815f02bc0b880b490d710fc21e8de88333062c0cc811488ab138422a886b112d2dce048938296030f0c97d49a187f2395a3d7c6d10f5d267e9c9908290e70904121801f10e525a627a84ff0cbd18161fe86052021231e120806f268d22461fe8fda910707ec0fe8d6290ff355472846c7892a124c36383b890fb17843b593a907fa49fa43cc76b27520ff48ac47f1834a1fc21c1c51b070521ce27e8503054e042242ed30d1591216e064924b27b921661eb93a307b9215e0af8272870700c412e8382905f13f427b85809023140427d85808523072414848079f2a3daa3e7cb9717620b123e6c51b1912328a3e1c26723e11e2e3bb86168e730b2c0ed8e508e6f2c046c181471b3d1cd646091e68e6307043c54435886a4b2484d8d588daf147c6058d588beb14541058c65227e49522d3c4bd03522e2229fc88310e513c61a885f50eb1120e317902a88ff00ec07a405789a2135c02b8b7288e7)) (q (ReplayFast.packedGroup 6 0x209c3d88889004e207c7fa885121c23f542f2914f12d6451c0498067024e123426bc6f709ad049e023837105de0c348ae88290ede06b426880fb011e0d240de873b08ba3f04421883d001a21248fe8127095a24544a2897485830bbc18680fb130e264c197833712f624e41138571228e0ebc3fa84cb101e23d44c5401781f6023c0e581c7002e257c26881ad0ec2187c4c3894b12e217941608c59125a26241f284e50c82225435e937287cb071c0e58c5913120f9423c82dd13211af60e38dc9040208142bc926b1321187e177830d22ba4384413881f097212bc4288ff5132a135e07d81c7229e25ac8a3809323fa21343c88fe703bd005e177830d01f60d2430f898d13321d8c26b85e522164e5c413881f104221447fa88af229e451c9db892f135a26041958017268e250435e89a504ae228c809848f128926b60e391bb0cd626b42bd821e8c3f03ec177830d0ec2187c8ae90e12216209c40f84b9095e1ec44288ff51112009c4ca86f7a29e25ac8a393b723fa49f4426461f835a0bbc18680fb130e187c4bd832b268e24e44c5919b1702225444d8ff51eee451c12b88c88c3f0ba436f82ef26be0cea160c0fb0692072c0e38c59058226244c884790cd2427c64441c381f6179426b891b034a25bc177830d06920d0419e895104960ba49a3876322622574413881f10421afc25b9113103a21447fa88a3115e1bdc28b849712d6451c29c861f038524a610f8928a6733dcc08a53138a4a197a2b0d23d0d621584983c5230bad49be028926ea5e315cc2b3850a908b12dc42250f78ed643da875c07f21d54b968b08162a5bf01dc2cf8244a587028c0115299835a4d8a949c71b0c5e4b948274e2787fa06b4713528387f64bc293ac5250c5e1ab432e47df8e9e1d04359455f88ea3f522aec7df03bd139e2af84e70ab9495e014805c8a9315249d0453f8a7e4bfa81dd36b20753a4e9b58e92a1374dac84d45bfa6d616fa5bbd36b16ed05f69b5817c81974dac0655087a6d6421a239d36b08e545869b591608acb4dac2b251f5a6d64eb28d9d36b236517469b585d0a2bf4dac9ce4fd7a6d63f5a8a9d36b279945469b592828ac34dac2b05149a6d64dfa89dd36b26cd3de69b58f78a21f4dac94950c7a6d649d23c6d36b0f19085e9b58216a06b4dac81a507ba6d641ea7e1d36b1f851fa69b587e8a00b4dac8024fc7a6d63f1a7f4d36b1fd104169b581049ee74dac7b94f75a6d63dd2011d36b0045142e9b5850a89d31bac27450a9838e35ba847c2ef27c60cdc48e507d859e01f282ec77727c9415e2da833ca0a7257c257895ca0871d2430c50398326495a4a1c1cb038e0b9c4a18ff69a57072c0e38d2a980f06a4603500f8bc24a62800c3532291300e6068c028fdb4b7c3f64ff7a5860bba7d0c13327bd38f682e8c6c9afb1b3c9894d5d83564de2030c13500c1330e33a93a680af015c6614c99a6d609d407d908e980f1d8488747c9896e1f2256dc2c91c79073e01881ce8fdb16647d041c383861fb24d8c4451af926ae0519354934f06cc56d49438e8e0b1a43fc87f1bea382c1008d48927b072c0e38c59127a250428484fb0a0a140423c8942931f0bbc19b81cb1e8a266c4c749a38b9236ea4cdc0fb129e265e1138932931f071c0e48dff1c9a23b60fe8d5e85df03ec0e482ef131e454c47647e582521f924c1ceb9085e3ac2415cd95049a3622177c82b05de405c4c1498f83960724177907d129d260e0e581c905de41f44a78951061e23b24bcd15d1fee09fa415c82b05de17546ae882b905624ca48ac4d101f60d240e581c70ede4574413881f03062454451482b83960724177907d10564fa23f9c5e10ed6406c3f98f3092e725e425e897292f3248c257892492e712dc4d242ef85de4fa447642ef92de23b412582ef0396072418e832127da454448f494b8d7a1afc3608f66928b207c7fa88270692023c0d588e50aaf0abc0c142f185e2155c17942c18396071c16d82c0843b15fc10e4943986a2512498c8491be12456331933891db400449948918c5247d492842ef89f61414177900f2002175c49981c91d010bbe61682ee836b06d48af42ef85de23b44af806d0fc624ac48280fb12c601f4448894c85df257c07d84fb0a0a071c0e491670bae3a0449489491202250c3b081ad07fa4414895891920720bbc6b747e38396071c86345578456189210ac0fb00fa258c4a6855703b63f643f18214921f07f46b248ed83924c1a415c933129e0c5448d43e58396071c83c434782064e92177c2e310210ab63b585df20862322155c1c91b7503ee4a5895f01f64b5c9f782ad07f24fd448a40fb929603ec96b8904852312e448742558976243a07dc9ab1256252c07d8951236a1d0447640fb92be02a426889ab129602940e381c90ede095407d82ef27e2457414891b505121d3c2ec808d21520aac4b942ef84aa072c0e48e9505d639e207dc2e906a6072415693f5126203ec1868313131e44ec4d840fb812206b40e381c9236a0a243a785d90e9206440cb90a912f203ec164821a81f71dbc1a1882b21b6209c255885107ca0f8c1c683af08e2129c4d189a70ce603ec64c42559296257c12a81cb038e07248da900705121d2499d8982855b02940e381c9200e266a12ac76f014a072c12a90e122ba0a444be9347132e12c425789211e8a) (ReplayFast.packedGroup 6 0x143c29a88810b663eac45c86c300d2103424a41c381f609e40d684b1091a123c10a88c903863ddc44d92f8842b0dc40d680fb011e1dac26885e105de0c341a4821510fa4be4320850f112a441401380471fea203445187eb05e209fa10ac38d0ed6134407d85e10692072c0e382910c123e0c46588c50cc611749068ff501ee085413f42918aaa143c29a90a91f1622e445f88bb0f021e9c3c291e70ab6000423c839284f30ecc0d6808f0ed6178480d91ef0ff63fd444e87b1118a334405991bd0c12009c287924084ab121c4af8905035a00343b584d101f6142401081c910f24564271848d091e12240e1822704ba095c2118e02844f0e3407d85e10692072c0e3922b0c0e4394465866308ba483407b8215855e0b1c2388976838706b407d808f0ed613442f0834911920ab43ce87ab0aaa117c7fa88a3215209fc157855c82832414006812502a2257c0a080fb011e17843fd827f1a5a012480d90d900d61dac46591bd0c12143c1b881c3040748c442591fc838703ec2f0876b1196182428785550b161fec13f84d10692072c0de825704a209e46c590a90c4e1894454415185de03ec4ce898706660cd4194893b12421fc44be4141835a03ec04782ef0f6202c40a0899d130e0ccc19a893b00fe24820a0c1ad011e1ec405880b30ed6227427193a909a20d2486c8d2d00ce054422f847503060504261888d10724f5c8fe87f282a3023c2f08151118a3fd480d827f23fa20ec7e041518bc246f430493d710764742092c905001a257c3b580fb0bc217ec177830d011e06b40a882030c0e432489a8b81119623143d888511fea02cc01381c3024a07e48548c951021070e07d898707ca1bdc4b8412592be06b4006876b01f605441019135011e178430388cb0f6202cc01388c51fea214483784bd05de0c345c090c90dbe17ec27d8505039204942eb8dbb01f6070c49e86f7126904960d6876b01f6080c89a808f0bc2181c46587b10166009c4628ff510a241bc25e82ef061a2e04864922b09a2092c1988125038646ec69686f708ba1572101c2030b5a168c07d84bd0bc24a042aa81ad0ed644ac88281c7269624a2101c5ad01f61784047876b0386080c88380fb011e17840d682030ff609fc80d85a50b5216b43b584d1038e155411388530f6602cc0588205008a085410f88fa844f03ec04785e104061fec13f901b0b4a16a42d6876b09a20d240de90d91a5a0dc40358049044e081410a88c91a6e1eac25786e5114609e4337866d0ab9089e07d87fb203643640358371011e178413f85370aaa16942d4876b09a20d240de8e27095e1b9485491fd04f222a442386651165085640a82ef061a03ec1a481bd004e08143f591e70d821e7c454806905e1080e2d285ad035a22743d88851233602cc058802721b2019c7c841c385de24844c383311275049e2d485ad0bc206b4047876b09a20d24413881f113a1ec47fa93a909c602cc058901b04fe1b94013820500ca14dc09388a282a303ec00685e112be023c3b584d105de0c341a493d5273646dc9f88fd522ba25e42d685a90dca209c40f882511461ec47fa88c30a76222480d900f004e081403281278d1a1e8200bc0fb0bc20bbc1868016812720440e382031b92351c16b8214802f4f9c9cd400d801a005c482809312be0bbc092812702a20c944a74151930e25ec9f181c2824f0bbc18690e1097a12c425d897f268e4f8c4d4412585de0c3448e908f268e0c94493891f12e64382049c905002e00344b182ef061a072409281510126246448f891d21c24d1c4b989270b922e9a049c1ad05de0c3407d8093024e01fc8968f7711362094895915d132625ec3688f6681270bbc18684b10126438449c415181f60bbc18689411302249403f9347034a44b44d287ad02461f048448150824b241400b800d05de03ec09289411302249403f93470652069489689a5135e1eb409189730f824ef2092c00d120a005c177830d039206b40928919123a4d1c1948923124e3a3c5c04125835a03ec092812700fe44b47bb889b2256089c4be899b23dd089e1779347065226a2093c937268e24fa092c933012706b4177830d01f601fc858912c802f241400b824b001a258c4af812519ea024c48d4125801a049495082ee824b005c4b185cb2695024e0de896f11fa44ba00bc017001a0bbc18680fb11fe243448989010352048411391470ff61fd444e880f21de1cac12a84e2802f003407d8017133225044928227034a01fc8a3902d2259005e00682e901f6005c48d899b126601fc8f7401781f6072449088831275003617780fb0392005c1988327066a00344a491111309003600b890512be0bbc1938331027e253c07d81c9001a444449d400d81f600343fd8997228d003607d85e50d821d840d684d1011e0d2444e87b110a22f8499988c92016453c4b58027008e0034049845d0e761ff426b40939f820e4c29c91f2801b0dc403382ef061a03ec0de8843107a1ea40068849011204948fe881321dd005e4b182ef061a03ec00b890d1226242c8ae90e1104e21448a783af01260a4448b409385de03ec19783370996242448090d11221005e17780fb002e0b0404989af13320cbc19b89811282089c2b89147075e1fd4265880f22ee2692049c2ef0392024c4ce8337134624ea049c0fb05de0c343b7910b22ba))) (q (q (ReplayFast.packedGroup 6 0x316a14ac433085e0a4411485d5039a1c640de84d919d233ac2448c77187209640a48a56852308a42ea81cd0e3206f43a58195253e0f3c1848c9f19d2315c61c929b04a6052452a8ce6839b08a4255874b0e86136c26c84dd0e3e07349d183cf003e107c14a82911a5210bc67c429188620a4214ac7430e9612ac114871f039a13741d785a30b92067c0c684d905322f945e48be7052a306a14cc1bd0e861d2c25582290e3e17242ea81cd075e137414c819f031a12c45e58b350582024c15542c1833e063461e807f055702ec51342998b46067c0c684dd150629d45428295017626ea114c1bd053208a45f8429989b22fe414c84ad09662a5214cc4d917f22a3c25c8a8c839b06f413c829905560734157c2af096a0b02155cd1308620aaa160c4d909ba29dc25d8bd4839b0f840e68431084e34ca155cd0924f60aaa0e6c2c1087a073415542c19a52416c68242af89b2137453c84ad14ed0a6614c8d1524f63474155c44b18a10a662188d1c852b177c1fb876b21b23fac7984279837a13645be8b7b0962297a0dec4ab031a06540de816284ab0fe45d6422996fa136410ac4af16f5084601a938a837b06f414a821504f106f612a8279042206f410ac19f031a02ec1148cc4842312ac6dd929f07b506f610a833504aa09e493d830d09b213742d185c905322f245db8211037a2f9a14cccc918de30dc244824f193a32f213ccb7d04f20a5693d821504aa12ac14a84270862311469987191a6209746424295a4f6085412a8c411a4210f469487191a4e097463f427984f22e62148c44719dd09e626c827789662e3212ac279042a095419b8b1884ab09dc12a84b304f22e6212ac25504f309dc10a84d9097212b45c98337162d09de26c8b7b04ee2e0c10a8337162509de2578b7c84af1ab432d425589b22e32115c4ab0eaa1d0c9f586108453137411484ad095e2f441fc8a2c8453136426e821d07f22f5a10eca25097228d210ac4ab031a06540b3421189b213749518bc883bb093414c41cda4f634820e1c425199106f62ef81af1c91060623d907482eb0b7433d8c350d72151c0f981191eb23f72094c77314c90496475881d11d221d40ba40f78b72171428540c78b7a173c2e8409387f20fec5f6408fa26630d47ae40699bea0f4c72a85210c1a01a46fa83d31caa148401c860d0a46023c73187172652092c8fd408f87a639546c98e531bea096487384411cb501a6291871d1bea4ca401c824b1b26075c41a87d8802f14943568d38801b07240e380fb024a00344998017129a076c7268df5049e364a00bc00d002e04940fc81cb038e42343f190790202250a006c069001a1f8c4a6400d80d2325448282ef00d2049407d81db011e07e400681c720fa39440498361042101a600b896f024a03ec482808f03f20034177830d038e25440d58763272e207c7fa8069129e031c15487391fb20b9c0c08962818f005c4b780fb120a072c0e3894d18b2256c26a80c701ee09dc8dd8663044d03de09281c911da37fa063c1c70396253462c895b09aa3fd44b788fd01f6023c1a4850909f606f40e48e4d1c9e239411582ed0bc61e3c07b80c71a5601f432c8e630c462a0432187ca80d34d1c9f0895d00d2246a00bc125002e263c48d4017801a24140e180170252258a0e1c12501f6241447e82ef039606f40e381c912660aac87d807f11061c640e68d951b26366c6d7822903b6077431187cb0529049648281251256003417781c9038624cc4b7821512a20ca419a899b123601fc6ca4215842a1db43b4896300fa17ac2bd8d24842b0d4c49982ef061a4e5c413881f0f8e203410a891b067201fc9a3895d179a257a10ac93301f60bbc197894f22ee43f44ae41c3824a25bc0e18963002f0bbc1998951002e0ff44af41c3801a04a63b985cb1f190496482892b042a3db4092821502520032093c82511861d7c2f083fd27aa46f409386088253092c07d808f07be0bbc186896312a217843af81ab04ca209c40f8829103a3fd480d88e5043a0cac4a786c10252257426483bd07b6257c2d183fd273504a607d83490396071c26981291146060c0e1866301ee0b1c4a6421d8dbe0bbc19e891b05d24d1c477849712b9049610a892b05de0c341928125129e01f4360895f2532255a10ac92b05de03ec10a821d04aa0c9c4b18933133616b43f9895e84ab087436f82ef12c624cc19f891b0ebe16b49a3884512b9085610a8255268e414a12acc2505dd08564958255001a095c10a84c9077a04c42d584a30a120084452904a842b25444ae81ab05de0c3488985a3042a434a12bc2ef0dbe0d0212ac6df09f614140e485d71b7624ca113c101058d08768b2800c842b1dec39e87731fed070e2ab873a82a31b3c97541419f4a3192092c2e1043902ce3b58608801b2414006895307f2257a034c4b705de0c349f39112801b0bbc18680fb001a17844af8125120a023c0588069273646dc8ae8979104e207c41287b11fea230c444901b201e009c022858b04ae0502058c1ad011e1dac2f08853109e450c3fe87b3118a406c13f80b3016246f43048045004e162c0a0c50f040a16cc68d88be80d30034092890502a2257c0d680fb0ed613442f090d91a5a050412a806920de4324246848f044d01a607d827907620ecc1b8808f037a070c8088e271a6e323c44a8027008e) (ReplayFast.packedGroup 6 0x3c74745449989324a72476c715098523a659883d891931a0c33f850a918f05f4462c473094d22fe2b8865c91771a9435584c28ffb09d407d828104761ff2459c687098522a6678828a914b1a0c33f88a38b2a142a44dce391b9e1124720489384ea03ec1a8859505062112448c4c3061613ec34342fb85f622360398be891130bec0d048838e0e1c4c261487980de029a425c84b10f23cbc34a8f2690f31a4c34b8f2890a706c40b040eda12a03b2427c5d10d65212e78b8f150d223c42424c2ef0ee6454439048478a9e488a422c7ff0bad0af60ec8c0d09f60af4313850a90871dc4390483f8e8e1cf4359483b843241ca41ad3b516fd204e969831b063a2942408c5230d5e183c839480f836202aa406c0d10e710a7e14f850a8fff174426b47fd9ee6187a289c70b0ae1025628980948ff70acc90447f5a662431a3f9d26d0d6e14a42e847f1a2c206823f5c0d100451f8e37586f11d851f2e23a87dd22de11823e3c52d18411ede3b887b39fd21c7a3d6c5df21ad0a6e14d823f00451eae7108f611e1d1e965858b0f0f430b3403e479d9ea63bba3c8c47309491e3e38385048177062c0ce80ba8edb0f6c03b826c8b4308e42d044a182fa12823b0c73f0e9e185a395ceeb1dba1cac6d1474d8e9a129a3acce1b1cfa094478347558a3e4b2a3a8cf4f1d591d0e1258dbb0e8640f23a2c7530e8a1ad20aac58902a911762f3845c8e97368c70a824f1cf11d0e8ce929c8e7313ec152459b8b360f2a395c067028a00bc04487a500091bde0be84a685db03140a2802f05da1edc07646e5878a128a361c689278e11ec25c8f488d832b0c55f9337156d1af619e8e9c82270624089468d869e04040d0466fa57e0c120bac2dd0cf61dc459e86b50ace15cc2bf8e9309ae17c40ba4099836e02640d0466d85ea3ffa332c645097e1bea027c04f00960682331c0dd0c76494a323c521213111362268893203a4af2321c6d106521c8a320c0730341169e36083190b4d18d6141931c83a3146c0e84633956e01f41668aba816f02dc9374549816e1522313c0b7215d189605b90ec8c3f02dc8f24611816e4052303c0b7118d13c605b84f08bcb02dc8c545e3816e4f122d9c0b71f3116ae05b915e8af702dc3194571816e4efa2b6c0b71a81157605b8efa8aaf02dc2b6453b816e4ada29cc0b71f4d141605b92aa89f702dc31a44e5816e461a04bc0b7012d138e05b8fca850f02dc14344dd816e23c226dc0b720b1136605b87fe89af02dc80244d5816e3e3a268c0b71f99033605b80cc898702dc3ac41a1816e068225bd1971c690cd619a8aee892f0b4423d8a86892b1c641a0448f816e071c37f870b0b7a416428543b989da0ee21c9c6950c8d0e0e019864683bb0ff4570419ba60a1f420cac03123c5063622c8b78816f02dc164819b031a046a05bc0b703ba33cc68b8c83032a334c6228383079a34321c1c19519a60e0c1e98d3083bb308c641837d074a0e3464981fd19bd02de6088cad016e01f41c981dc8847048c840439389b60d2623d84771709077626d81c396fa11e45bc41bd874a15142c0419f89f2160205bc689037a1ab42bc81dd016e067c01581c2833f30540cf8cf918d210a493d8d28833f3054220842b1a02315a05bc1dd0aaa0654669819f031a13741d083491a0a34741e68d13189202dc1f080ad13f50d261a4819519a610ac1e6839324f60f4c68a8d271a120e0c62043938336063408a4349832a067c0c684dd16fa2dc45bf80b7191e27f20eecc8703ba0e4c625927b18fe10ac9c4834918ed0e4e0cd818d091d06f6344819b0e8606343a88cd90d622ba453f81bd08460e4c247c0e10229108e01592108387136c26c8ce50846188c31081c2891b11e403e447f8056469222fc503079511762dc8616884b13fc32e4423996e191c67244139a0e0a42206c25d23b509e62948278881300ac02281fd00b90f9610c92668767034495c43b1803e091a1c9c409185d0d266048c2f032a334c0cf818d09ba0f341d08c7d016e31ec63c80ad23fd0cd657c8afe85e31aec0fa42ed9072217c20942e98056081c36b42e184a248c2160c545073d0abe22c8291107e472a155c27304da08e419e429985c60cf214ac2eb11210a4622c8fc084f3165438c82670bad08ae01891c884532c5c58c84af163d081628f938683bb18843118c7f252231c20e1c1c3195107362b5850a8127024c5e541bd83b234641028c08832b09e40e681bd055e0654219842703ba08a41d0819b031a136426e8c6319fe11fc00f811b0d5a345c5a383e10a060f2c6864229832a109c2198409188907760ca842f1a0506560e69279032a07746774195839a49e40de82af04520654630852d007603d46908d1509be006c00f8d270336136c0c684d909ba307c08d829119fa3244697822b07420e7c66c84ff0c02081432e82e515f90a4693c8d1509b213741c683e10756342435683cb0a062d1a114c1cd24f245020cac1bd055e073493c8195045233bc1e78c411a1234541f08cfd074245042044229839a49e40ca81dd887634820cac2290b7a17540e68719037a0abc3a581950866109c2178291052a007c62880d1060e091c14c8ce919d631dc6738c9f0c52077214ccc4508120e846868d1707c233fa14ac433085e0a4421381bd055e0a546228409074211fc62f8c5d07c2)) (q (ReplayFast.packedGroup 6 0x4b7c6dd449987b212641ee419f89fe067a569c44715ae1ed4575444795a62b5c1898af087073c341c18ec9088e3bf2625d0cb1d5d29de3b88a7698933b0c21e8ebc8707110421e8eca845708ac6c48e210706383a115d2011b4208ac7684c459c2e371a571cdd3085a3962435c86b2766111478442af9cae3b4c74a82af1dcd2b6e5098a87144d2a4627c85d694f72b6c9ba8eab0d223aba4e7c1910ded0db61b683d6938329ec4e083f9152107764e78ae3139e4a0c0ee4c419ef20fca61ed035051d30e670a92011d8930de6d58e1d04b23afa617c0331b1111367628e951de211346ee41eb83d6142a5d3c8c9174d30ae74f92011c1530965d88551134d308e8118e1891bf386473d8da711be3c02597cb3513ca0fe45974187830e0582610c02b24150a6e0e4829a82eb0d3c0ba448f8b9e123a60fc31b21d5306e080933e824b12cc09242ad87ee0ab260ac18920fd304e603903a8b5706c42d549a5934a4cb248cc28112311fd630687f4889b00dc22642e18a360b82058c3fd01612dde8da8b769823301c7e142f98c720be2408c1a91ff91b9610c8810827304e437246438eea190a0c0c767030103de60480f68da70fec86c42fb84ce0bea030c6d300c1302605c800c980f4b5c00644db83b2136a1bbc377274918461a58610971310e45c44171825e05c2602c31b22a9238e25a88e28f9b39b45cb468584ba1f3224ec0db09390436342810c980306c49cf455d8b1e15725f8c34110552fb66e38dd5049e360a5f3c03907252f8676a8e7b1dd23b7c0358e5a97af18cc6f6425b84b63aea5e8c6331d4d29ae53583d8979b383c767825d1b412f2e6e38de704ba360a14fce1924023b22099c133053d2f2601b9296976f38447098df51c2a01ac6ff4bad8ef64192161cb9916d20c7c530410585864c9c082495385de085c42942bf92a6071c15f4bab84da092413682f504e52ea682884a8974f4c9c7eb4b938af611ba3a2c7ff1d261d125c0c32d04910a7e177829f06112de606c81a09663007c09b8c2a964b1ddc3594153a272054a14fc239053e0c1a591d38316a52c862bd84a0962b3dd42374a7f94fe40aa57cc07304912ba66b68e5d03fa386a083c021020d2b468008ad095cf19e459e4905920a130a56ac34f0ee6170c30b4a51963e29445874acb8632301a55bd2f7054102666338098951f0d3c30785b901ee232427d82c6921f38344878e52950317b48604a7f8e8e241253bc5d112661bfc26142f985f20a8a539c04f03e505e676f8ed51cf605e47744a6d8ade142a535d03d262e418a534c1db1615299659081db1611296e18c8b2294b315c45a34a5785a201f252ac3111649294618f8a528deb1d2439242018dea0d6a0fdcc0d14a208040fd8c0494a3303460981fd18e5291623c87cf1549290e8ce90690db51a1e0ec81f109b7303426d448d9632123458a44d189fa140c34384d0862b2ea418a8a6c918f07f4729474d9ce23adc7298eb300d63ad21cdc39b073a231a0c9c1930e9928d66c882531c0d287612c824d1b310bb621982ec935f466452349ad94b60c7453349a9862a296a4d2c30f0636296239cc30902661ce418249a39d1236dc1278e32933b0a94960499b897612e452844b7896e464a47fc019073d178e2f193cb0a151a0634088fe93333a349b68dbc932f2b2c1668ad4932b36bc710824f1d05264e70a8e5703f63a924c8c34d0341047608e8d66931f3684707824f1ce526365278a43059a29121b5c51b0186473a0dbc4ad151d01460288103073d025601c853703fe02520bcc3e1080605e46f84099836e02641b5458d95b20c6c526406b8b1a01ac1f0923f192d25ee2ce824292f325e44bd8a69062e29ca29ec36f0a79262e1f0925b02f2100a4c4c1c9021e033401d81a100aa01cc01149879866336c12e8c6c930b0aec48446338c6601f41688cb493033c646d88e2492ff383475f820b1ac925f69e4824292f70c3c18e8a6a92f30c6c1908315175525de3b9872092eb15f41d649738afa088a12dcf0104b63862108c537042125c67068cdf1d6125be64d824d18d925ae1268e78905745ec415825904a637fa4aec24b23e225724b1ce9d1b3a096470545c38b6e170c7f4891491cf239c7068d9f04ba3b024afce0b19be3a7a4aecc9b230230ca4adc51b1a95254e46482c292a3232489346c180fa271c3608ac8929f065c2d8828e929b01cc96e494b91920b1a233c467098524fe49f821a8f1f1e3c4cf45078a0e041c7b149499f921b6a4a2c6d90daa4bc24a1d1f527551e3e3c79082928314147f048fb86161b5447d46598ae2196249fc5470ad924f6141821a92771d3c3a086b49273348c26b49378a8a4f2a484c34d0986134448449358daa0c2a444c8890c0d24ce2e886b0925f1c64294892d8c4e175a36dc6db25d124ae3b986129253173c2de88c8924f02dc1cf492587821f82491c73d20851a4e6df86931b85248600f80a6866b2b9c19a491f809e07ba48ec4db0ad9244e4898fa091db1c244764919a40a062448c491ba5f6107248cd30f09fa15b248bc5152729245646484c292271d1c17c82c292230d441458f870096242a486c7710aad242e26d81f492131b54285490598021a0428549018a06091a47fc39b0aa523f65ae9090843b087425684af145923ee36c850a91eb28741fb8a2691e3) (ReplayFast.packedGroup 6 0x1b4c1329225250a3062156caab138a0ab45504377823230540e48745036203cc8a4807711fa34741628377013207743ce8ee90f5b1eb45544745857a15cc68e82bd192a0b141bb81c901321f3c52292df0b3e2db42fb85470e8a1e3c1a088e6948b026415e82c506ee347460a87cf11fb0fbc46fc3a107b11f3e64a87ce912738548ed8ec48f9f15540ee858d0f3a3ba43d6caa508ea2a8a2c6caa915fa293456c858d0f5a2b82211caf71492108c5794377858a0af40c58c150132040c1a3904706ed1e3e5548a9f1556271451f93d5155d0dde0e485730742340447e8376858b15e415e418b831648da15ec09919fe0b1415e835f210641ac2a190ab10f90b1615e878f19fe305404c80b9217a183400682c51eb21f3c687882b0682158c56a42c599fe0264162887d866a2f42162c2bd0c1a183c29181031fde24dc0c580b9001a03dc2dc8a7e857b1e3c67f8099057a411c080810311250af6522878f0aaa305404c82bd1b760b145548aad154a2aac4e2847910fa237a15ec2bd148b1e3c60a80990bf642f454d8dbb15522ab45228e7b1e0238645eb8da699e31d848554a9b99fe1e3c2fd80991b762ab454f8a9b059a3ab47058d9d1cde2f5e2c5868491272f5c5548aad153e2a6c55282cd08f23a9a3c7cc1520420724449819f1a3a346c4cf835f210647c48638cf1051e150c3c791632156413c00f82a49a3b30548514d1b8132305444982bd058a343c19a918c858b040483582c50b02344c2928d00857b33fc04c8d1b20d6160429382bd155a2a7c54d82cd0901340687c81dd0f3a32de65b8e14912707242b1856f1a3a0d3c08088930b2a183c306850b09f60afa449cd1d1a0233fc7ac80b901321d846878893224d347605c8d0119fe02643198ea71ac6367475280ad1f79346e67f8099057a343e5548aad154a271423c921c9a0330547f7818b1a0215bc2b181c90b2a183c306850b14ff15ec53f4d01820643e43b0847120560e8424c4cff813206e47e78ff102363f8c07f877b0eea4f040cf833518ea2eee72d8e191e063a9c6b58045234d1b0e55786c315452cfe68789da88471dac2114099896e02646804a6b94ae2c3a449c8e719a20ce204cc87f0a8e319c08d81b10132006c00780f502310af63198750813321fc2a38c67023606c40c4902103f602640e38b3f278243c415e908d0af215cc5dd8f87112629aa5ddccff127529ae33d8547038e135c1a088e7163e2c6c58c8a5313be4f5458742bd90fe151c15e85810a4a344c59f835f033e4f04535811907b20f749268f95091929ae3a88bcd0f561a542208a5717750af643f90f12782151c633811b036206240e38b3f0ade17b415e8a6b07422e5c68d88e709190af62f68547038e183c60982bd0cfe449a535d02110fe151c633811b031243c42f68f870ade4f040d881c7167e48545358d1b95aa0d0259fc4b70372046c07f8fcf278221fa0e1c1c300f919c6338881096672cfc59989ee9a3338546b482071d49345e8188ea49a2b14142854d138a4e41ca349ce4304ba1a4a686d0370a15310e2a38c429a13006409e804e979300245e44d079ae2352412e8d3e9a0b00b402c4d03a5e223f62cc859d09a9201e40383aa8ca32ec41d2464b91fa2ec2275c65109d6192a599c3f9166534067538d6b040e386267fc631206933f62b98cf899f71c6c3e34cf98d521a8c26b8571262533d60ab804e8a9f3e547b5846b08da153c977410b8f9e07bc5d881f102164f2a679c5e12191332606a82a697f73de41f64bf595fe0ff44ed435da6f20d745e08bfa836f2fe425c81b697b72d641898b98966b4c2c5b144859a7a2fd421f84848dbb1aac2b886dc952346746644a3d8a062a4212aca1304aa2ee2510ca3d144228e41fd8bda94430fdc1fe8a2096532ca447c8b3499df148c2b388448dbb1b7445d4ceb888210ac7904ce98bee4d42673c12309250de61cb8378964f0fe45934187831e061a672c3f12121336e23984a88f1f20bc291878f0e26175a5fec17d09492f7e64b8c3896f3084472a4807900e2ec22d9c2a7266216ca51eca3d17fa0fe45ef40d581aa2de2565cab915962b0a66cc5290c4e1bfc2eb4cd38a2a33ea400ca7b1001264606c80d513220a8a668cdbb05ea239a664d2a9067933162948c62997b38348798eb08d671dc43594cb79d8a338c8734cb58e324f6a656c719213932a62ea826d04e60cb490c4c9f833e2d1a64ec5290e32194c17792f11ef229da64dc49904d92a1654289bb07fa2a0a0dac3310369325e4e38ac507fa2b0a649c8e7153132465758aed07fa2742628c24b18a1166e2cd85970aad32265be8a8716c52b2e5648acb14812b3e1f689fb959e4f4c4fd83f71405321e9ee851524c532165618abd07ee2b12641cb7116fa0fdc5bf49639d3e382c4b1920098ff13c415c828698fb201441a4c7b8e061ac263cc7010d6131de2ab890a98e70c8418d8b6e98e3195426b4c6f87de0fb48c28189032e4d92634c59d0b3222ea59bcb3713c9318e61485d693db27b49e989de8e5f1c5c91045e38e5e178a427c771109d1c8e3b88722922b0d3c48a4c4b9d3e382c62590e683d708d40f54c2f807230ba630cddd08963bc2358c7470e7a1ac262fd18d179611143d54c5d8f3a30e259bcb3507fa2cda62dc74f0e9218f47bc4c57955227141fe8aaa98a3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ad24d7c9af15d526460d88990949f33747ca82e6949b040c2378a318e7e28c2524cbdb16d1291652284bb097217545334a4594c212fc2ea8b98948317846ef4a3f8262128a51dca9509662a32518c7470e9e24124d9c167025a085a4cbc661054a03f408a499182d240fc957485987ae0f9c42c41df9f0a077a4c6c9c1137e0fec53c49818e8e1d3c3a9890492cf2644152495f94d62a6249bc21720a923f627a84fd09fe4abc4a8484b957229041888aba83d707ac2e6884b11e112a60be84a891ef057c83841eb909608840f5484b8af2212a42ec85d00f9212e4258967109623c6110809091c7276c4ee89b313a6274447189d4901f265c57242cd80fa2da41668b4c8ecf1d9c34c43c180fa2d8c1668b4a812f025c1e0880e881b3ab474f8e0b081a3672466cfe90e41232e05b81a100de008a450cd9f1d6e02b46b24889998202da43ecf7300a921ee46490aa90972eb442590ab0cfe150c07b87609097086c43f863312bd205e6598cdf18d919060378640901f025c686434987ba0d241ec47cf953201f41678b0a8f634c3c444478f849630aa2b2c5651f691d1683d8616892b125454c42018ec60802361caa911422a7a360cec31d821bac75e46bd9a92357c1278d3e8d27367473782531d3918264e689d7214e27722f1d35713f1157e5b6929c86432a641908ac8892b125456444998da20ce224ac31d15750c861908a4083d707ac30a4423926e142c0658b92856315ec20e41eb8562151c633811b0362062c60a811901223f7487881f50ade42f411a85ed216e2eb405c800d03d6254427d87731fb50b567af82d5145e11dc51b41eb817200340f590bc856315e41588bad08463a9a158c87f092a0ac41d0876117220cd224acbad084733c431942b190fe0ac43b980910ec23e3421142b190fe02443b082b10bd6108e19a8c9b20550ac63b0887f242a2eb430b83352156062c60a9021101e0ac48158fc908461264185442395a21af21e0c2390a150dde5618ac91482205c55c4349877a133a18ac2d5058b0fe4162847b08ea2f4a16ac47b08ea28c2162cbcf07f211e45e341c380fa0d240e142ad87f22df211ec01b1a11054e28d847e829700ec89d409989b629ca048c0b90296024404c86b70a523d2c0c58153001a16f453b41538296024404c86b70a52318c00685b90fe5026604c8a991a3a08f40c58c1501324084156814b02a60b1438c830d047a024404c82d514f62bfc5278add15de276c3498b02858b08f40c58c15013240841568153047a052c0488099058a040416a83770a5244cc2de82be858b08f40488099058a0ddc16ac1530b92052a162c00d02a608f40a5818b01320464810870b0dfe14a438b8f5d060e16f415e83351d4e3bf475d8e29131a12ec18d8314857b040c48285e30e9e120c56f4153817208f40c58c150132408415682bd047a052c0488099023203840a9849514f50af611e814b0122026408c80e1057a3d6431986c0857b204c0a9884b0a5247dc32b862b20560cd475d415390262bfc52789db15ba2c1403f84bd02a6457211ecc95175a08f4826865b01323fc419a81b9023603fc7e7814b272607d45dd423d837202440c58c1502320eb40bbc03b0a75052e0c58c150132408415e814b101e08f40bb830d1a3a0b145548aab153e2a9455189c507fa157a162d18d157e096e561823f88ea2b0211ec14b209a046460a818b2042203c0488099047a057c64a865b066a2b0c11f86c3155908fe30482c515de12e4582423d829630540c59021101e0264036833504b62a620a5cc152146052c64a811901221adc8178f4b057a305404c9021001a05dc186833906822cf448686550e3619e42e88f5d243e4eec2da823d047e0b541e08aa9147e2a7c55184bb21c10f06070918d157e2b0c23a842285ab28ec0ee41778132324a0a5cd1d05aa0f0418682bd0132052c5548aab147e2a7c4e292f51011052e16a82bd02320f041868091182a026407090210ea218cc34681a30e8a2bfc56e8a4f1606276c5fa876f22ba307c03f882702ee052a3a2d2cf0d2e4632349c4bb10110b5615e8091182a026485181b91fc61dd454c82d50cb629ea16acaff149e2c0c4ed82d5160918264c0869311e10f068d482bd0122026408c80e111ce2aa45568a3f1bfa2f0453d863f154611ec25d84551e02369c2068e1886ef29ec57f89db15de2b745278b0309760c6c40442c59e8e390412e8dbc857b024430a42ad9eb2203c43e4091982a428c15e82c501220ab464a818b182a026408c9021001a0ddc30481b101e6046c89d83c12291182600683770b461554304882b092a24ec3f0859319dd18265548aab138a28fc3c7860509622b1c55342ad81220b1415e81190316305404c9021192a428c0068377055a06c440780f3023603fc89d82c10b1b0f3c1d242ad801a0ddc0ee85a30aaa1634156882b092a24ec67785bd06810ab655589c515422a7c1568a3f0c0a052443d43778a4616543d185d10ee21ad466c85051d25024616282bd0aaa305404c902106ee325404881b3214636ec5548aab138a2a7c54b83fd035a178480792811196233425587b110524b1c132830d029245b451f4091857a32541bb82c50aaa305404c90a31b7607745548aab138a2a8454f82ad0ed606b42ef80912166323c013860911ee232c46688511052) (ReplayFast.packedGroup 6 0x38540228140935f2be4134454da37e03c401d83ab021e0444006877d05ce23242a68157034232645728bb10b66089a2a6c3ab02220b244d98a7f00a60e646b781dd171626bc569425b813e00ec29583ab0b8217541e781e507a6003412d8267067a03d486e80d1019e034c84d830b100e1534358822684b700ec1d5800d05922b7416e85d10d6229fc07a8f6b205603440678d6f060e291c12d860895bb00ec00682e714fe03d44648807156f03441134609a43a1822526d27702622f422f1ca110f0d079604f81e507a6043c17281110b820f3c10c800d0a560e8406585e300aa099c0e18be080ab26cc7aa80548bc7079404f852b001a170401d83a1019615ac84d82e50baa03d42f1826721ba0cf22f1c1c30bc5079652682670b82027c1e7800d0a56087c087803b07562f5c02985ab1ef60792513ca2719061e1a0f2c3f115d607941d5850b14960e7a526c09f07a629fc52645e3a43a178c75d4a7f8076034c08880f50756059c4d98131073a49da526c5c1013e0f3c295800d05b22bfc10f83ab19ca4822513c9fb1421087610e8a26949719f48154a179ada386c2fa8ed68f0f35a470a8ed31dd63a5476e8da31dce00ac023878694233bc477584311dcd26be79d8f3d08623ce24a4cc0d19720a446634925a4a613fc92c48fb95ca0fca463c473095118160118ae51249029e0538a168a8310ac97e447986c21df21c0ca4b135d0dd67108e6303fa35ca065c0cb17210b0e26f82c28457291477e409f813e32541d6822b14fd0bfe0e1938484570b7c04f413ba43231ba053ca111429027e05c809f04ce231c006837505ba0eb435682ff0baa148c2d182c9014e15041c18c0101e62bac57840a78ace00343568689067a029c1c18a47270a04745748c2f0702137c7f340a78a460f44267813b129212a204fc3ad06ea1ab4125809f1966332c65e844119c1027e0068375075a09a42ca92f10c3a175412586ad118e11e42b382dd0d5e1a2417f88fb045606c42ca800d0a460f441d284c90c0a027c028811502ba01bc02680a691f716542b386ad15ee2cd44a28231070635e426c85f9074a133c08781111991231e1ba82dd05fe3dac1d2460583622db41a8855d0a460e940288add022a0a140ae44799c1a35944638c1886eb0eb453f82ff8baa0eb412b80b9075a15fc00682ff04ce0eb410c85d50592170423c83750a82168c1c18af08a8306c41e8815f15e50dd616c83ad0baa07e410c82ff04ce170423c833d069a17043be800d04ce148c2a082f705f23f242828a4d112217e48718375074a133c42c45418db6133c1258a45160911e6006852306a20a2c14485410322065c05091230b560cf447d931b149a269c1d242ff81720eb42bf85d50cb617543be83ad04d216540fc824b08f2181416c81b115f20f4417f89538b2a06c457c84c905de148c2b583a52136027c3fa8051022a108c0ac80b705810bfe65991db18d9027e0d884c10732027c3a787490eae0fac2f2863d156e0bfc11b89528c0b11e42ea877d075a06c4134823304322db41a8859505de148c2b5909b074a2b740288285022a06840ae8db488f317540fc824b17820eb42ea81f90aaa092c2d184ab07a211e204fc2ef0fc2064404f8097049111e603e8c3926ee30644fd82c30bc613043028479170d2f0660c8b0507062f6c5e086ef02922a2256ec3510af6318c4a78adc99e31bfc3858940999304ec1f581a090fb21f40114cbd996638f48798c6c9937388c0e14c8f94c226d41fe8a629337266c4d74a6b991e2b0a522ca4514d5324e64c8288947307748488d6e944f28e45134c8f957e2b2498684b91e1128e651c84b3146526ce17789b318011be65048a03136a1be44fb49219fba14ec49080f488cf15ec2334c639ff60a3a60fceb123b6383260cceb11d8632f42208eba95f3059c81f8af897bb33941d34485890a4dc4779842f1d91111e2238cbc95db08744eb42db85b6087a56bc9fb18710b6e16d920895632aec4e3912115612ad655a8ad715da44844e84b8b97160b9a5edce2124023b425ebc21f05b248225e9c3ef07da028c9c84bd1a0a249dc27f86f6978f38848ed8ed0978336248798da08d771aec0fb4bbba6ee2c1421d8baf884e3b1a115c38304552bc641a8a4095d70a2c60882890e9e1d2464c80d11ac1291e5788aeb15da274456b93d5148d2d5e0ec81ef181a2d5a5c9ce151dda082c6b44b8b8f9a0cd25abccf51fb92c8e64c8f86960b386c8ed8eca9607386c782820b1ad92bfe815875314992bf67298d6523423ac2180d02521750ad615a82b7060240e40d0419b8336074a556c9ab155928461fb83fd14210fd65d881ef2182012c1fa4af7a0022c8c8eb4af3807a2b7a577c3fb175d2b1e56384c295cb027c9614ae18e82492a56fd13b022926e61fb89b8844f089c173425b9566353412d4ab3949211d45b28b5706262e2a2efc5e10bbe2aca077c5e101dd2b764c0846e95b335ec21484411cd607f471f4ad5821e0682568c441230505760ae815903412b1e26d85f8893729fc1d64467a0be126c2338a78958301e47ba4aada1c6008a54dc69127192a362829082948327f45b18b4116fe06ac52046399736198431c8bdc860306841808cc88c6f1b3c31b4a7fa10615141d24a798af6414210ac215170529ae5be8a5f097a17545c14a67895a)) (q (ReplayFast.packedGroup 6 0x17342788140813f128c2918097088e099c00685cd013e0f3c278814106960b8c0dc819f21060e2c53f892115bd128e04b844704ce003425183310362173404f83cf02821f1c2dd810f02ae03c40798969149e0eac4038aad073e28e444445bb87a63002223c5cb088d128e04b8267001a173404f84a307161bf4688833d205243740c2813701ea4ce2251c5cd013e14ac1e7809704ce0c34006814105c60b5c0dc85c107a60e2c89d811501ea323406780d31ade2bfc2518335243a238a278c6ad1c5d111e199871902810d462f693908493173404f40978baa025a0b8ce930ba213c2099c4db03ed025e04b81710266196c2bf8222826705c42e68133235209241e783d307e209a41188ab914890926099835102e20034124844701e203cc1348ab9193208cc7b9815c888f025c0b88249247a18b43188c290a5200344a8909d0cb633744b4824b1fba07d4223424982e20462099c171012e14a4614923d12d218b412483d3071609a40998119157203d2124c09712d248f43188171021207c4316824b0cb6427466e84468267007c0998248888f46a4810887f060e4ddc2238ab3183d05c604b865b05ca05c211fd21d043a3bf20b8c5cd013e025c00683d30cb60f3c29489690f8e128491e86310d561ab41c58c291f8e09a42dd85c70ba640ac08883ab1ade08fc5cd817112da28e44ea88a115da3c8a2e9c0970a521734006809f07a6196c35686ab247a0f3c4b487c7094209a42dd85c702d208fe1648d6f070218245238439149e08fc4eb45c780da196a2ddc1d9156e3eec60144158eba1bca04bc5d50b9a025a115c9c913a2275c4e689dd13b62cfc33581af0d35025e2dd85c70282425c3a0873d03720b5c04b841507a60e2c2e985c10b4632343958879193608aa43cc00d01ea033c06980d1060e2bfc17f833515951cae7aa828f135d171e04b84150b760f4c2e98af308cf29ac03e44158b76092c04f8bdb1896473414f40978b7630b40a085d3001a088c10d856b082a0f3c1d083d304d230548108ab907de1df47dd80971489105600685bb185a0504134822304361df420a824b10f110561d28053204204640ec8c0d0ad6170463085d307a2171c02981d9181a133c650841520d2119c4a88ce92689171e08c8f59042e08cc4a945bb8b9a16ec03681408b7717542e3800d0b76289c0b4872a944f171c00685bb04961adc49d92330a4617042e88879079e0e8401d83ed157240845c880f5094e49dc0688a2690f30e0c41a8c388b8f00342dd86b707a60f442bf824b17be2b5c55b887e85030a0443c45bb8b8e16ec2bc85d1164932f616083a499430f4461ec4a9099d26e64dc8092957306c47ad811a94cf0e5c62049d595722b241898aba8b871e64004805c84ef15fc35b4215842a299c13b8b98852b0d3c2e1424d849a0a52394c72913a9301e6038c3c9843147c610496d814625b2193c32722892ea63b190b8930f0ca46cb495d92ba261a48cc19112312c862cc8b208fd7072c3f54ba38392228a07cc76b01f12a3e6048a8e91230d344484a3b82fa2ea2283c4f90a0d170e3b985c291672e8c71445dd947a4b543be88b2836f32840db8a3a8bb7176c2ee84f299731f844f64c8d86be45ca637c3d30379085610a8b7c945320ac58948f598464dda049ca29012623d2630c523039930662fb8ac191f6181251ad1030d9e2c745f448fb873223ea50eceb71b46052477549a3943a28d44d1418f831e065c56049c195c24ca24dcc98d097e28824c6c9c1131a0ff44e089b91319024e1fe80929827385466f8ec497a74e4c51e8c129783351c0ee4b9ba2c2059a5c5cb1f14a612f458c4b6590562d925bbc593260d2d9e21a8ee696cb2c6c4ef83fd16312d2675d8ceb1d85249e0cc89269353165499581ba92d708641d64927a04e0ea4711892684a7094c4b58d74934b26945a989a9161d2c86142930e8a7f2d645c68b850a7e2d3250eca1d1345094e6c68e0104a638b2084c4ff0cfe04224c0c73f1301067e839819f18212bce25b907310fd06f60de83ac936f06b44db45419c3215047104a0b85a20b3c50540d581aa0a820cec19d0eae1f8253fc3970be60fb20c9c4ff03262c8215bc34f056e189a31dc63b01ba29fa431c8631dcd2b4e43588348e571cdc647872a948b2bdc52289fb1e451cae5698eb68283050404f824b079e0f4c43588350e5521ae43593b31e06112c77e43f59ed61ca41fa4aeb98c23baa574c1ab1cc91cae6ee8ef11dd6112c3954add84320b641f88bd713a92b4e6ee8ef11dd6285c2258a88956f0fc45d88bd285db0bb47734a7f95ca29367bc87e0942f3bc43778eea93ab0fb41f7804b2689272e7cb8e9493673bc46b48e151cae147c23f46f99abe36540568e788a9b275c4ea816f1395150e5a98b67169214fc5b24439a23e3baa12dcdf31e9210e479f41e5942e3c120a0c1e5013e0f4c006852b079e170408881410742032c12d80f1191a29342a186a705ba4bc45cd863d0e920fb45134543a1060d7c0cf8543054e089a12dc141013e00342e0803b0baa07942d1825b0d4e4bc407a80d101a618f44a2833d15ee09a445082250df1096e841835f0a862adc07a4141813e14ac1e9810f022200ec2e085d503ca003412583ab04b603c4646854d05ba4c0c7b58b771ade26bc1338157155a07747768d691cae) (ReplayFast.packedGroup 6 0x45724c2c2670f451bd63a086f492eb1914992930083a700c40e9424583923dcc12382451932187a4b7c4cd02d1254e1e989c08c970644325493f857607c2489cd891a7e082c6d548ffa71e3b3a47cc4cd0e4d1c8e1e9852b0e4523d639f90328b3b167412247e385de32c435880c710851d76537875c8ddf1bbc3f18f0e8ddb3c1c3768f0891c7296c59648938a1e080a448c15715a91c863a087490e41047608e8ad9270922360c89353279d222628d9115194521e67b486b690b34c4c38084d4909b239c446882a8a8312ac2a04803835e33ca3dec71924411ed649f82228f4326944b84789838e014c011477d934a2c4c58c8a53210a2c3a24cc71f09321c9a212c4f508491c8e1778fe90e451d765df8a708eaf2dac8338b9487ef2c4458c83f716351cbe3d08b4e805b00b48cf8d048e5726a43d144f189e22942379c51d0f111a6e3a3873d19b11a068ce9056849b162c12644c5828a1312335cc0d18da329c62793b119a903ae46887bd01d5192e0cb80df15c9182655d90e1158517768a892cc8ba7257430345c194ca2aa22ddcaa7155212bc557419b9d8a066c77444838bd21a02211d0d51c3901a63bb842280a301a402880d98afe0eb2034c0d90a5201a432e862b090501a602883ad0ad61554034807901b21cbc910870b12d60e9437f87190a5207e416482df0cba44cc315862f0b762eec24285d31ee217048f8896f195d17062e084c28ba73f741608b6d0b9726a441545bb8a062bf473492d116da453206cc06900a203641d2896b0b761c742e583950706024c6b48ec51cae4a3470a45cb80a203642dd871d0ba60eb42b5896b074a01a40fc85a305920e0c80485cb073e024c01f8d69215a3b122ddc051074a01a40fc85dd072a16ea2eec1c311e9174e16f80508b972db457845c79d8a442470a45bb93f6304a06cc06900a207e403c82c9001a28f49c983ad12d615dc86387a325aa0b6416f877d0b76267419d83412582034406c841b112116ee03c8a3d0f46304400683ad218e0e949c985a3102e17741ca85bb19c620ac4f645bb812629022a0cb6311f22df2278cc7313591346972834089470e545fd40a7814e200c1fe8aee80d325d4028c051075a1abc2b386a70d5a148c344800d09461b7c2de850b0c3a01a46598ccb19c248d4568406980a20eb416485550d5a15e435386af094600348fa84d10b46130c2ec8069070613c2034c051075a1abc00686ad0d4e128c8fa84c30bb20b242aa857909a216ec1d285a3098e0b747b5806909e242d4671900913f611fc1ca92770a8117061eb885907ce23fa2ddc051075a15e426886ad001a1a9c35784a323ea15542d182c91af2066426185d909e32d8c4fe8ae916fd13461718050894715e42918079125a30346598ccb19c2303c7b288370fb63084636449b938e2af41fc8ac2855b27e45438a02852b2dc415689fc80a3126c028860d07590146028800d0cb61c6414a40518b92014214ac7730c32158c14a912905cd120653e8a9507f2270a211cced0c310e0652e8a6107f226d2028c079001a0eb429185630c1e18341d28481070201440808a8e80a3003403c83ad0ac6183c30683a509020e0429182e7069606e4028810f084600346318a790946170419f84d10f6249944c7874b05aa0cd456c85bb09e1170607980f102ae068405b8ae50581128e24684a28b771be4056917e89e334fc6c4928d1b25128e9c28467a43a2712028c1b9069618340069027022a02dc07e8051007a18121c0c2b90702119a240c3a5075a18342b1852300f200348b382e702022a3c306860f0ac6148c1c089850c95119e2a88f6b1762192c16b83411ff6187a211c45d0845111e5938b2a873327844f589e313e22bec4f743818a46076415c8381181a108a1c0c1d9181a165431382bb18850bb6415848c84131ed458c40798baa01e204bc00f003623ea03cc079012e15fc111807905ca025a0cfc4431b05066e2218ddc813f368c76e8ddd05da3baa04bc65b0496025c03c81f9013e067c8ba8209079e099c1c0819b1b5e41147418ee51c423b6c6f88031109a1e6c9128d72833747346ce8e6f1d42382c0cd8ea2870339ec6d38f031c323b7c76a819b8a3e00c41f0819a841338546d18ef11da6147c01881d30fb21e649128d6883f728843228092833f027c03c81f904964ddc5e391cd0901027e32d85cd00f20b7c0a040798baa01e422385670a46027c04b8267001a170484d85d103f6067c3a087490eae24ec08c9021041240a419e81b101e603c48a485391926438c3fa419f812e099c04f8079088e067c2e0800d0af2092c08c9021182a062c23381dd21c60fcc3f083a107320f441de8b05042e0e02233c5670a46224c1d083cf07a6032c5e88cf914222afa0fdcc95088d067e03c84470ace148c04f8097001a07ec43f85c12136174408c9021182a325463382090342067c0fa444780f2148c04f85cd15e631bc717846684133d649b0912682973bb470a82091d4901e62ea809f012e099c006814b0232408460a86b71e96427466e83ab075a0f3c01d80790fc225a48a4839f033f056c7ee414b8296027c04b84b704ce003408c83ad00760f3c89d811b02b60cf40cf891301e9052e04f809704ce00340dc811902360eb41e7814a8457266c561419f8c66345c115409f812e111c251809f0662))) (q (q (ReplayFast.packedGroup 6 0x2e403c91ed04961a246b7826d18d248644d780630382393c6fa8dd323a6397a0e0cd3b03820a1470e8dc71c12387c7098d490a6e030c2878371008a1e0c2ad4285850a14542698a5d1a7d0a166f28e9b06d63c2a108c28504d9067e0ec8c0d1ed606c481383a90a7218b461f411f823201340578161017201e496c86ab066e09b44b4824b0362045c344811f033e14b43e3865f188a18b41088c03056a0a0c3434211842237942698d828423084477f842d1ded0ad65718e5a833f0bc46ed8e0f16f23b3208fc1b1022e0cdc4b492d906fa0bc461480b900f24f4408f8b6d124d047e1be824b027e26bc0318a6f023e067a147c28f0892110c77e428f9bc210ec6f14161a04e214a0a0c141056902be01e81b1015e0a3c589884d02c10a3e08c92d901720b8c026803d0362045c8f680af0cd6003419d8c7b1986195445d9153206a2d8c55f8b7116962df45bf8fd3168102be08c82e3007a0a3c057830d12de0ad65b78b1f061e2d7a057c03d02320b8c05c92d9051e0b2402681b1022e003434480af1986195415a8d1118f61c6c18b8dc71c3210fc70d4317889a0c5c77f843f1e090c5e355868904220d5c60683171cb511363558c4f1bce22ec81a8687266a374c6ea825113590d5e3558689087e08446678e5d062f22ec81a8686856b06c475f8e0d1bb23aec108842d087e394c75c8ebd1ed612740b040af867633145b78ac9163e2e745048ec11d7e3834105825d0c0202ba147c6df067605046ec8ebb088610b475887c71d71050636f91d9062e0c745a94127801a2b040ee404d824e06c48918117007a066406a813f009a05046bc844d051b02e441a4141851a4292026d0a5023216c405c89fb136500f60d8804d022a00f42bc804d02320b8c0a08119059202e441a8541250d0a361d083ef079a4a1a0a0c03d009a02e408c85b1032e05046bc886b074226cc4fd83cd07dd050601e804d024f1ab408c403d809a046401e804d214a03fc89182e50362045c097834d1ade0a3448f87fd07163f1201ec04d0282429407e80ff22460b8c17282c90362045c1a680b9001a13ec981803d132e249415a84ff0a0613e4661875b0eee211424a828f05422a7c4e28aaf15562aa454b812706ad13ee02681b1022e429407e934f007b00f4026814105ca2a620a0c1b1214100f601e804d025e06c40b1931f0c2900f61728ac501720134852800d09f6050411d8f73071600f227dc24b1e8a04bc05c800d061624d462987470e7a15846dd414185c602e417282c9044a2ac2026c12f069a06c405c800d01e203cc49f810f009a232c0a083aa84df019c8f44141927e043c30f804d00de03cc0788c9905c604bc1a680b9001a1ab427d832b047205042bd8731175609ba0a0c14104e513ee0378b210b3a1362026c1b1127e0b9416e834d025e03cc078810f0c3e326448f80b9001a2b941718689208218e4195815f09f6085c02693a514861abc330899d18a61d1c39e85611b762b5c6b7864e8d5f18e40af8a4306564104097834d001a1a2427f850309f240a449a86af1ade24cc981864f0eee211415046af8daa0d3456c84d889f724fc16e863902be03cc078810f0c3e326417280b905c60cac82081b1069a04bc48f800d15ca006403891030f5a293c36186af15ae24d427d8ad98af24cc256bc00d128a2672361c00d0d861ddc4998661133a314c3a38561259924ce28184f9205224ca3d6d05f26b624d2361cd6f03ba0b2456b8dbb0f5a1b0a56bd393268124fe49f81b1025e03cc5688f590c720cac048857f0d6e40bc8148b30927f06c41a6812f01e62b44037823b046e1a3449f4ad1817200348a4493f8f6a024231cc12f0c720c0a470c3ed16420fba327c5bb03c9147628e864e810302049c642b589f60ad2269c03103fe321a0bfc5e10b5a05fa1a2c34509a522ae3a3873f09b624fa364d13711c1183e1a284b509a71b2426988aa8bc73ea43ec87a70fa220e4018858900ce0eec88b8089090e31aa2bdc57d032702e456b80510742158c2bc8ad10c1e1834291800d0b9216e41e983cf01ee19640c9857b09f628c42f18ad9043a070c90b4ad99dfa10e416a4ad7817201e40484a31946211aa56ac86b05292b462bc857d069e0d2c173834b069e18cc655400980124e52565c51f0056081c0ea4abd8a524b5499488bb24412aee0568af495731e9c7d7402d979200b2559c0b900f12ab67ff8c58952b00dc0198d86951f45c432e8fc70c5e2c52057c0af1ab929f689187e094f30bbc3b885690aea2332537cda71e023b2428c811e94d71cfc9174a6980f209ca532c33712dd29862ea926092ef48544bb4a5d808a07f47d64a5b817200348d992cc94a313f427b91710f65291e4a681628fcb06cc58989fd16822dec5bf87e516a929168e0905f0d961c7a520c03123f2074a51cc031005634fa513d1e7118248c24f8c82b0e6e294a236c47108da1cfc3a384a70c4927760d88c011122462215ac2b512cd16de11180908a271dcc29286ff0b6e18342898d1493ab3f248ce8d4293a3048c86149cd83b230340e38c70939317b499449c78c7e1ada076c623018603b213bc2770121270e1de83d7140e29fc1c4817c935f0cac6e543b1997a0eb2150cdbb19a20ec4150490185420a8c00f8900935b2c1c5348a9893531574983499b92764c824c7d00f219a) (ReplayFast.packedGroup 6 0xb4c4bd8e8103ca35bc5518aa9154e2a7425681e883cb009434481ef1ed6006c1a3904b03c90b4e05d8b3d117631e463d86cd0da21bfc17286530caa009434482d31ed60d1c31b83b91d0207963e181e4877302ec0128919048e27743fe83098022102a169d3c3180d0a6e05d848e804b02e40068175211a00943188534804b206c0368025028242347ff82dd0d123a7475d8ec31c1a3ae428f842b0c42193446987db15963592012c58f05ba1adc846829d01720034978858f0612206c036803d09e2423416e867b05521a2436c893b077240840fc81e705363b0474e8e0d004a0b4c405937c8b1f423414e85358a6a197a14dc29b206d14d629282dd0b6d0c26846829d186a0b7405c800d0612152c29a858f0a52142a184c2dd211a0a7442285910612155c3bb85d70a521ada2c8d23d107d0c2640d82dd0b2216548108308908b423414e881b186a0b7405c800d0a8e148c2858ba3204240da41ac0b9001a05d240dcc950172003440d803d02ea0d0240dc0b9001a05d419d4819807a0cea40bc97914a6295447143b981760ee23f8c0bb03621fc2406c38d08c11ff64738737061d1fce05d850509b608823efc0bb0b321c0c26a8c690b6d1f0e5898b19097612b45298f71162d1bc689383c086072bdc18184f08b1702e44fd44a794562fcc1fe8bee81bf037c2538e8686470de452642eb89ca4492117c09505cd000e175851b0de2162c191881910361f9c3eb822f0006075a354c0bb0a461aa435185690c4e3a4c49647b19566267a3d7c99119151eb68c292df11c10e461c8913f1945094612885ae8f2f36ec7778da31c2a39e43c1c0310a36289a3aac03b07b91d4e38e93da8d9308e411b8ba68a6b431c3ef430384620c0c0c886c8869f3bb429a8ed28697146c28a8f0a831700ac0fe8c86817702ec3c18ce0817731b471e895d0ea630cc01880bb19aa309c3e88781031632ac3aa8c0d03b20d3c1a5852d0d420b9c665917912911e0e6368e3d12ba02ec66a8c330062303454d8cca8ea7303405d8cd518661a2426940bb831632ac6198c0d01761ab4670851f181e330402283708177303c6198755199602ec3a983a11722484c16a418b8592062a3adc0b914d11d5671e88168e73162c444473181860392379c5050d711bbe0e1921c8ddb2b941f746dd9b5a02b477746af8a9e309227dc44500521aba219c4fb1362112c2198f4281d315ec07446d58de64af20dec57b037914e629c8dcd0052353a361c5e104fd000629a925519a622c400092e080b7011c02d46c18c621e5a126c51b0499170e01a8755239e170c3ec46af8186188c945466b88563562283c5030a0d193e2bd87f28c773ecc40641c586e6071231cc4b513a116ee12589a4803b00742dd45018baa1402194c3290f5d120e2b184828503012c140460d835e02e44db40558362015207cc1ad01f10d767e8835c8bd315e467745e78222262216dc2db04450b160e488ca815302a4162434d869a1ce22e2c52d117d141e28485068b77003c47d4501898e28d2257c2ef1735126e0e5863a8923140447e446985de23321bbc6bf095e124217fc0b91389077e0ef92a6836b13240da4193a03217ac52c411d85de06c45cd40f784e613c204ac0950c2a04742349167064a03dc04a91b1192a1dec88c80b90c2e1d847c68a8103260e845c8826d044a070c9c2849b06ed064e04a877b0c2e179c7c68fb9023a459c19281b904da4b249b2801902060ec208ec193012a46c464a877b223202e42dd8f81023a0e843b08f8d17221e7417f849a823b02e404a877b1f1a46c40c991670b761e7424d91191f0203dc64a865b052a0e0c6bc815f11d204722ddc0951fd903de6aa80f7032702e44ef809523621dec88c8b191f1a185c7dc8b11150226b44d0416d8486091c4a7864081ef02548b38d5506521dec30b8fb9266a36ea04fc03b1ef5025604a91b10ef6064c30c40958c1a17342f480f70b8a44648d88a810bd617b43a485c9175a459c0dc85fb0c72395c7768e15013e0254762409f879e0f4c0b68eeb0b761d2c2ce810f013e18bc4d946398172126a2e2c77b223246c46b78a810c3107362bb81cc8b63148c988459d8b2a099c3e187b082ff1d7c0bf45618b1e17e22a0c4cd1ea906762f5877720ba01442e285b9079e0f4c2e88a7f033a270c90389090db914e601580351a8914de1398b8104d90dee09883bd06f61bda28cc52900f2175a10ec093144212e4259821d17aa0fec5fb44fb9362096a02dc067004e02b4178805a893b313445a8c46841b083434b9048889b23047d1442f840e3eb21dcc4d901210e4628a86011f121a121b8c0ad1f7d0dae0b489f086af06440c48162862f46b49724209961e1e94104430f82d2294a178c8390f02011c1f083b907210b061448aae838b071491642b5804602dc7ba927308d90a2636086ef0dd90a160538a21063a27b20f4cebd1d320bac73e41c183822ebc764419f9ca63594022819e838310bc21d8ef2833f35947608eb10a3242b20ccc1b31fde42441608220823f11bc527873f212d03fe66e8a8e81fb129c82f40af9c3636a412e8f0680c7142c0f4887a809b046402681b1022e4b6405c86ab015e058419b819f2246429407f80fd00c600341448233075a0e2c0114063833200f496c81b1022e013408c86ab02c202bc19b819f023e)) (q (ReplayFast.packedGroup 6 0x6240c8800d19322b942d9809913da395c4a589ac80cb043480b8a61123a2984050817903da0cbc037810d027e39bc7058eaf1b3a0194018851f182e02220f6c54102f3247c0f6810d0142298405c81b101e203cc087889102ba068457081311626174c90e8efd06aa05e22e9c00d0b922b044f68eeb087a3bc2037c06f17d109be097884c821b04340f6ca61012104360508a61123e02e4006901703da1d3c3a0874904de0cbc0ad81570ba6065c59085e901e203cc5728c9324ca1fd46588d6f05ce043419a45e9850e02622e9c91f092f056c448426f83da133457041ed8142298405c800d04de16f40f685e90fc507b605c8a61123e02840d8826f0b7a173c80b82e703da1c448c4882a83db03cc078800d122a232426686cb0da23fa460d81ed023909be05086590172003480b826f018e0b9a137c6590172003449440a194c2247c05088f9065e056c1378dbb112203c4079810f1932174a1aac4ad13d109be48f88f902be41c418680a10592298405c800d202e2c3c4ef8a99162606ac1aa8827113a125c03e89431961028647c8a61202e1b7c09f832f01421a343b8895f1c163abc7568d9d0062147c3c18e6f207a3a8c1378f8a8d1b028448f815f20e2298405c800d202e1c7c346895f23ea1aca346ca61123e057c050871f0d9e29143e18ea88143247c0af907102ae056c1978a610172003480b8dbb0ea202843b886b4814318cc080868d10e602842d5491f899a300224bcb190ede125c23d84ad26662c5c87e8b10923b2c3c54c895f0596009458548639c2a37744318ef0921702442bf85b6921302e44f549058eee1a942b686ad0a5202e4006865320f618da471c4291d712386294870b0b7a152428548bfa53618c464587af065e00f432d484784ba3192422c6eb087a0812206c7511a2e3ab46b18e0b081a146c1d08fbf008e3a823c8c5252642196c2fd925e8e87238432d470180ce0bc2340c84718fd179e86f90a48ad7003c00c9338882f00d47c981d6846702e40068c990466105a235cd6f03d1105e7b981a085db0f4c02842118cd22f8a0b7c023082e1e4205dc04f0bc9015629386ad074202ec10c856b0172003402a816f04220bb44738dbb0e361eb4350874307b50bb605c86ad0c7e155416482ed243a27944f7869d11ae27ac44c818085db1ab42af873f0e9e20fa0b7c13f0baa16f41e983cf0e321c2c28585050c5618bc2358737022205dc59082ed17c1015605d80b90afa0e8435680550bce175438c816f1056308c7bf87ad012611ec50f45e780aa08440b788e70f3a463438d84df015d05be02a8527017615ac05c800d1fd21ab489983a114a613347a280b9001a1a848b88fc7117e4aa42af921d13ca27bc4f389e902de2782108c0bb04321ab429383a114c209b413983330d42197438d870f0a0a0f6c654843104221a042f3902680ab02ec05c800d0ad6086435685270742015438c871b0d4245c47e383db117e1c044228a61150626fc5498a8b08ee4872422c0b913d6157c90e4701849636ec3d6874280ab02e400680550baa16f4285862b0c5e11ac0e181798172487461189ea80ab09cc4738a53099a3d6c02a40bb8d5a149c89983a111c602ec38d83cd0e021c340bc884491fb2f3c5f748fb937629d41fc8a8291db2cbc5944447888e278a0bcc5fb0cba45c4470862b0bda09cc47392d10abe4cd490e817891c7172444140bb8d5a149c1d083db11c61c3c64f86a10cba238405c80bb0c5617b43a18ca90abe48744ef48e38d5a1bd4470cc9f0ee620fa2afcb91091910ce81e83da84b7096c2198d5b1bd110c62af8ca884b710cc12d8de9086237ba466cfb1005630ea0c9c9fd16fe2d8c5b98b70817702ec0c9416d817605b2379c0bb0de50ad605d82b48c8302ec32048cb81762af2236c0bb08d9230605d89a88a2702ec28948bf817628c2448c0bb112105de05d8176917702ec49c4859817621623dac0bb0f69035605d80d4916b02ec53948b181762a32441c0bb19e121ee05d8ac682bb02ec0ae485381762482422c0bb12810ac605d82b0907f02ec52c42c581760b122e2c0bb0b89026605d8098857b02ec15e481b817633f211ec0bb0479202e05d892c8fff02ec64e469b81761a6a2d9c0bb0b651ff605d8c768bd302ec2f446cd817624ba32cc0bb1105179e05d85e68c9b02ec4824637817629da313c0bb0cb1189605d88ec8c0f02ec48e45e58176242a2c8c0bb1175163e05d891e8ae302ec3ff404f8176013a05bc0bb016d152605d85488adb02ec313455d8176189229dc0bb0c0d14d605d85e48a0b02ec2b844dd817615b226cc0bb0ab9135e05d853a815702ec05544d581761412261c0bb09b9123e05d84d8881702ec26b43b981761352066c0bb01990b4e05d84c2834302ec0d041ef9d0227b20e4c0bb0392340a0dbc1b723222fe459d8bea83cb2a7c86d8aa8826f32c405d8771004a02e400686550ca62cf416482e505c607943a49153206a1a1c6b781ef044a31a41219349057a00f4008801f026e03d49a78307061a24bc38d81dd05a646340578bcb087e2ad2169caa31bf62aa423a8aa483df2cf405c82e5004a1dc40f287490caa194c00690350d0e35bc8a981ef0e32077472b8253135907be1728dbb153107a67408a9883cb02ec59e82e50ca6009445d86ff0d9e1b4463d8c7923da) (ReplayFast.packedGroup 6 0x1c3c381855722a6166a046c63103960f742cb852d1ef101be05c800d20f5019613a80fb2069000e5308003202e022c0d88065011a028c04c81a100de04ac4b780ab0fda36ec48e871b02623d3409f8b130f8612147548055016101be046896f00ca1c6c04681b1011629840378dbb148e1f7c8b8406f80ca1c6c0d8808d01460264530873f01161d1c3a7806f034204ac0988f4d027e1f0c058cde31c363bd41a580c4813306448dc871b02c502362668a61000602d407980f10362022c03288bf1e8a023404c86f51eaa059c098812d238202c48c492bb09fa27348b840b191ce1f0c0b840998116000c53080650172003480b830d0e1e1c0c05581570bd217643f681a119260b1c6dd8ae5123a2a64587809913d617048ef8b0881333f4440f8ff513be2c1c58893b7161502360798065117e3d145308003016a03c40d8808b0172003480b86df0e7e1d1c3a7915700de184c18681570342023464c8ae5013214ec6b78dbb03ba0bfc5518aa9153e2aac54b8aa1123a07944c784ad0bbe02c4077912111260f8a05ac10f0121022e0d880650e321c5c0018a61202e05a47ad8167207e04c4096826f25362fa448e808b016a2c32045d1c10e321c5c08f808b091a1a943568905026d061e37f870b0a2622c20bcc68101310316062841682e3386c77a8f071cfa3af41268e988007019400187170e3214a47ad81710c5606c44de865c82e30194001871702e229840bc862f0ca640ac0c1c48d011505e603280030dfe1c2c169856d0a5202e4006850b218e152c10f417180ca000c38c871714c23d6c7aa826f036206820b2c10f0b55015e02b90e482b7015c7c1411d80ae229a086c0570305041602b873a81571c3c38182d28147061c38d928681171f0c77e4003899a300426681b100ca02e400680f101e6022c16c82e522e2109400186f51122055c64c8ae50bf2137404ec57d043d000e53080f101e6022c087806505ca45c404b8dbb05b2133445f81b1027e2c8c04e873f0e1e059c09891c12056123470c8ebb1cf63c0474b80031df90276212883f0b8a1aec10f409783621904122408b81e6133403288bf1e8a298404b870f0e06022c6dd822300de24f499a408b812e0194381870f01161d3c03782228117025c0ab80650e061c3c07984cd117e06c453080b9001a405c89382d303f2088c3da85250be205c4045409781e613340d880b9001a047400c914881171e94206406f877220fa032d33d099a02ac03280970e4e0cbc05c806f01161b7c09f83db207a31440f64065812e1c9c05c800d00ca028c691907100de02740828011003e1812082c065014601bc04b872720e2027405c800d042d03b63f58104813b056c0ab8164812f04340ad815700de03b40dd809d0146019405c800d012e1d3c8be821702cb079c3da409780de03b40dd809d017200348be8097042d043604e80b915c2003407880f3158103b603780ec813b01bc04e80eda0820cbc2ca81b115f1027603781bb0172405c04580a300ca07e4006813f013a03b410d409d8b4627ec04e8ef11dd6094c21e8b1b160e2c644018b0e81db16f4389815702b61c1c43d89290c0d02762e383cf0141022e03287730afa4cbc944406f94c2027426680a300ca02e4006806f1a4603b4045828a81db133404e806f086502760d884cd017200340979041065e08ec07681651b02085a037c06f013a01bc0d884cd0146019405c800d0e9e1d043a48ae10156055c07880f31926078c14381990b1a44ea055c4cd014606c48308162813b028c03280b9001a22a4045cf8703c6065c04e893680df022c0d884cd0146019405c800d202e165481e806f2312253426587070e2602ac29a82230fe624f429185710fc204341e09359059a284418a9216821b345c16a8ea6811706c426680a300ca02e400681010426022c12f867f0d06190483880ed0b7e2fa2076c6d11975028e266810d02f20cbc19b80ed0146348c0d88163032210cc7c3410d817204340bc833701da0cbc05186df027e133443583db207a314459b879681db04340bc80a300ca02e409f820900a21d3c38e81f9001a1b7c29583cf048203b453e89fa81db03b445280a084830f3c10c83a1159e26ca104c1790e3a04341978337061a028c03280b90482086402883cf099621ac4d98209012509060bc810d01720cdc32c80a30e3a4a1c197830d00ca07e436f813f00a20f3c265824101da0284431933505064bb2120c9fb04132d74120886b0fc904362e4810d02f2019405c800d265e18942b2892a82f3028c4b740ed95d6218c7768ef11c2a37747e48511006a03b474a410d899a41c2051c065017200340518179041204346584209814623e40ad832f061a1334691933d02f2019405c800d202e04fc16c80f101e6043c4488c9915ca14ec6dd835512562f5c4f68b91091a08221aacdbb001a1b7c2b281ed93da1e5a0bcc8f714d5043653c85750ad21a9c0af88ba814702240518a6107a617242de83cf021a125c0d89188821b298403281f9017204fc050849715c220ac65c40a381120f4c5308065017200342e483cf1eaa0cbc037810d22fa028c10b410d80de07e409f89fb01431d2c7788e151b463b7428f8a40811302e402840658142019405c8051014205e42668f550e0e1c4c19785cf0b7a1724530891f021a02e401d80f1032e)))) (q (q (q (ReplayFast.packedGroup 6 0xe470a92751de20a7401c82871dd63bbc93a8ef10dd63ba421e809f00062e0a14ecd6900563bac77786eb1dd210f47629195106e20cc41887db115a22f47db884505c23adc74a866d1cf10a1e01c82870112008c14dc003013d0a1e2bd8e151d4a0a1c1d08ab31ad202444858ed30436011c8d38ef10c5e0a6c910428780723bac70a8ee91d8a10ec129cd19221100e6129828701720bb47788e151d4a00341e98ec50072338c2918ee922120e4c65b89930c3a1d2c2a388a2850f31747778e151b461e741e685e31db9094e60e8edd11ba3bbc70a8da30f3a178a11fcc1d1dba3bbc2c491c1090e48e441688390776019c6d141cf8a5a1a8202bc5310a66015a0c7c0030045060e028879c802f023400b416b8592038408c41338e2e1aa491041078b9e0034083816b02662fea0b5d185020e1c6438b86530c5e18c409983b70b96060a099c3cf00a1041e38c93db0e3216f40998653020d04ce2e785bd001a3de4285816b0141041e03c80030f5a173c3189025020e0fbc0cb82bf0e5226943a6410780f21eb481286310c5e18ac0018717079e182c8938107091a1df2083c5bb0d263af44c183c081d3152c2b040a18dfe094a039c9b5141227dc9e385a6804702e402880790a5600ec0398a3d0bae008c33087af056e009423c4023817201e4028852b00e64b543d18023079e0eac46081f905be0864960866f02822edc7388d9f1142073a039c0230af60eaa031c22908720b1a011c0b900a20e8403c852b079e008c3d18a3d27264ca496a806325f6269c8288bd70d5e08fc6b7833505c6164416e8661092a4b046248a2880c702e403c80510a56008c96a9329147a1e8c1d0803b079e00341cd8395031e417c66b846f1f2a488439f863b00c6044402883cf001a14ac03c87a3031e11bc39f839d25aa4ca41d08a4f2582087c5eb84af06060a1c75b406385be06e4357891110a635bc09f81dd0141008e04a85b9017201441d0803b0a560f3c011821f00c62b748484063801a087c2a8850b1a16041c283810f02222f5c3208c992179008e05c8051074201e401d852b079e003403185511762201c02982b91392034c0118c99164601cc034c1110341018e05c807900a20e8449185b90a560f3c0068d6f03a6447411f80630f9a120c28582e7263203a2031c33500d200f408880b70676213454c40338e3a0bbc2ea85bd0b9e0f4c266803312521d4c09981f900c6449c14e87a082671c741778033125242ac3a985cf0b7a1c1438e82ef0e2200cc48a83d10b92175417b8ab71f7620ac48e40338e3a4f6c26683d307a2131c2e485cf0b7a175405c82ef0e221c1438b86df00661934158813285ff35bc64b413382660bfc18acc150fc10bfe04982f5169104ce6d18ef116ce3b12019c3d3098e1c5c36f81331b463bc47628033086a3b9c9ad8e950c46338c36a413387a2172405c8133098227ea099c5d50bb21c749ed84cd07a60f442e485cf01720bdc38b84ab0b4604cc17f899b03f2086c4b882f507e225b49a242ff85fe0c5411083a717ba482218ac689159a2764913827085ff07e41688d6f07ea029a099c71d27b60f442e485cf0b7a02e417b82ef0e221c1438b82ff109e04cc50f81f907ea35ba17fc3d10b92173c05c87110e0a1c5c17f4133909e287c1f8896d026608845fa89d885ff266c4a38a1f07e225b4099821a85f31dac27090bf0c050bde38e83d312c50bd64c689ed0636029a179c60d26ba29c2166c65b278e37a2163c39913c9051e74e81471d510b06055865a854f151c0e3881b0e850a961de84c085471da43b18bfe80bb00d48d7805c809301242099256832b065465140db81b64c52145c4d50a920ea2143c1c701722acc0288a3d0f46202c1e784a30cf2189c04989ed1442287c322899483a701e402883d30af617ec1438d6f1b523c1470d8e5d0a2a156445b87db03a6204c1a08ebc850f35bc1154271967e282c138413ba30a04ea090c7270581046e09087730ef615ec2be85ed182a186c2a38c67023606c40488c15216e3f6a090c57b1f710436090810d102a0bca11ec23d03e909c64ed8a190596283a12fc7350b5d094e38582d2849b4c6c15f424784160e42122cc3107c224c441e42418d6e475211dc57b0c31084e40c8340841311ec4ba40bb85f20bdc05d41ed8d4a02ac32986552069079e056851b03a63efc3ec8007157107967108d7314ba398a0f1ce911b8a093c72541d180f209c20ddc32709210666288820b0b8505be848805302dd05f625285b512d205f20b8c03b0c62322c2668c3e825b31d429287730a261d12095c28f1bb610fc764411f92fa091a07dc0b9001a1812077c1e30b5503761e184a0818b216c0e840b18caa194c81a890c81334d6c949408d8e361c641ee871901721c6c31881cb0a5a023415382a323d6007c32e809907b5028e1df8bfa811b18c404680d10a5a028c055865d0d4a0462051c631119e1c6c04680dd0b6a007c29681cb1ef2165c38d83da811b1c6c31882a507b6028c196852d119e02c404685b5004a1a82058c71b0c620a94296870f0e06072c2ab8a511229028e29686310e361c3c38181cb0162136c05140b1865a0bd4296870f0e0618c40e580b109aa1524341855320f63de46b78dbb0dbe27b46d18eef1c2a1ce473c40b18c6214b438d81cb0147142c1e383da8133) (ReplayFast.packedGroup 6 0x15ec44188c080933ba40008ddd00ae35a40108ef11c2a1ab40fc82190afa395c022805d0812054c12587931dde1e0405d869b22f23b4c7e0804908ae3b9c317923b245241a420e813501ae037a02bc3ad000237746b4819b1d8a00847788e15251a191c72b8e95007249a475240398c62071c29286ad043204b483940218002377470a851f00423b1401c80571fce10646ab8e950cc63b9a02bc0210002377477484450b8d00e60008ddd1d4a3854774844502b6008600081191ad218fc4d98ee90002377470a80211dda00d42a3821900721a24689857b00ae0aa415989ca80af07c47f682e680733ba40008ddd1c2a147c01a844517123b9c3318e95018603ac8e14021888a066200ac1431b45000677480151dda2e4c01c803b004214ac00086890d223bc432d865d0d42000c52580cd01e9000601c8021011e3a540648ef107a63bac2d180151726000470a8eed0a2a32fc06287d70fa622b43c284ef09ce156c37386e300ad03261e9803b117d023e01c802107a63bac00a8b93000238547768515011e3bc41e78da31dba019c06287d10fa620e442f87852562156c77384ed249e4702062ce151b4600c400a8b93113e3bb2047c5152386234c3ed808f241d008600a80011c2a3bb428a8ee900423bc434880c51d2a470c46987db1f6235a2062ce15002a008406281cb1dd23bb47788691007200ec5c9851519161e746b485f503163eb47698e57007e05943fd40c59dd23bb41208ef080433854010808f8062368a010c0390c7e3bbc00a8b931c2a3bb428a80e100423bac0b883cd1b461e7474a8edd0192019c2c48a41090e06544448685238206943af8ee70f920c649284021807214b40108e95039618c47ae913302ea197a010c0390a5a00ec00a8b9300023ba40478003013e3f7407a8ee7003e008407f80cd192a031438186d1205e3adc172884a819b197419a84250c56088c10f83ab02220b642719208818b14b4774868919861dc42088ed30a923a4c1cf85ef0646164460a408f895600e4296803b002a2e4c7768e150f8e196c32f89690d121424316938d2422085472b834f094204e41de816e807300047628e15002a2e4c88440019c2a3ba40008ec519c610ec2148eeb1dce08fc0008ce31dd23b142148ee70876237477540019c2a005477685151dd200e4752814b0d2e0314773808f1dd610f477891c1243e00041e78cad1dba368c7bf8a1d1481000622b848701a600ec70a80151dda14546d1879d0192134c00083c51cae1e2476940c99dba3bbc6d18ca300ce0552047c039018a3b9c00a814b011d031600a8eed1dd200e4752869702963854213842b1dd63bc41e981711dde368c3ce8e950062031496d8c8705523b4c72b91751ed500e66b480151dda3854774820b00723bc421e842b1dd63b9c047c3cd1dba0f4c70a80151dda145404f8da30f3a04fc520403980723b9c14d87c6807300541d5803b0a5a3bb470a820b0a2a06fc774840506e6109c77583d302e20f347778da301721e7474a8edd108e003452086290b121f4409f883909e603d492d852f0222007c06683df10a603fc7fd40159c2a3ba400a8ee7007210a4213842b1d8a3bac77883d3074205c41e68eef1b461e747698e951dba35a451c851b008e0324314858900ce10bc0e2853d1d4a22e41438e56807338540478ea50072056e0ea8ec4807300e4775808f1d4a38541e983a11dde1e747698d690a360ada047c0151dce3ba404783a11da6480c0c6408f9c2a3b1487380b9030500e600a8ee71c2a00e4762808f0a4a094c35691952212439c0ad81f91d6e06f47a8415b905a217c356852506e6155477480171d2a18a480191cb248e3b4c22d8487091615140ad92b11cf23b74831929d0c560f9c160415b906222f44168ec50a4212ac0df8cbf0522008c777825105c2176c374815a85231b7c38c82e11ddd094e70a803904a63b120ead2691ad102ee2c9824b260e1c647bf408f9c2a00e476280151dce3ba47788621011e2f9c752408f9de200547738ee900723b146b48f65106622b441888bd0c42155465f80891dde1e7437587d51f3e13a4345868f0b0e16140ad4039895600547738e151dd2149c01c857b011e3bc43108d6900560a4475280bb1fce3bc428f84ab0dae075436f8a170fa20f3c75b88391dba261424491fd1cf10a4628f8695238e2b2a05dc547038e149c10c86e5004613641af87e90ba2142c391863d0566044405d408f807600541e783a1117e1e1a01cc527007600547738ee900723bc41d08ed3011e0a448018e95255a3d747ac8c8a852338546b4802b1dde219c430879b117a0a1c68c9224850f1ab410c82a70f3a1e42047cee9011e0aba01cce151dde146c00a8ee71dd21bac01c88d10cd500e600a8ee71c2a3bbc3758d6905d23a943108ee9108221941d08ed3008e400c22c82911d2a103c1c78e5701a20f94243848907be494c00c845f1db9005670a8ee900723bac1438eef053a3a9400a8ef1087a1a5437584eb11a61f6c5658d68802b385414e82871dde146c01c8eeb1dd2005421d8ec507423b4c6b48d190056468c91240159c2a0a7475282871dde146c00a8eb71ea2439c76283a11da635a415bc047085d0056292862f01a6255c8ee93131b461a8c3b886df000602ac38191170de603d48a98015206a160c2fc429d850e)) (q (ReplayFast.packedGroup 6 0x1f3a022c063016a06c407880f30072068464c853b0006009403b91a902823a746dd891c807300940ab91a90262055c0ac8003004a018c0a08039123a08a478940398262055c0ac800300ee085401c402580ee018c05a80f101e606c4001809702b2057c0ae8c99008a029401e80250a7605042c7890f03d1029602280f101e6018c05a809702ba326403b815f11ce056400181b10cb64a947818ec3091a125483588b506e9011607880f300c602d404b815d193201dc0af88e702b2000c0d882e305ae1bf4952858f1c423c3c6b983751cc6146c0228fac812f000c03b8063016a03c407981b1012e0b8c16b86fd014a3264034849704de05e2052c003014a36ec9528f091c423c3c28d82290262163c0f240a5864e14ea04bc07700c602d407880f3036202e400680a503423264572811f024236ec8c68097058a2c8429d92df050213f427b803d08da16046b783348243047c09a806301e203cc05a81b1014a068464c800300ee048417392a51e1238847878f030452146c2468f5703ca2ec4238412181e203cc03180b5036202940d08c99000601dc01e8025067605042c7890f024104d607880f300c602d40d880a50342326400180770cb625a46148fe1007a22d404b8164823f03c40798063016a06c405281a11932000c03b81350cb625a4614803d004a1ab408f88b502cb0cec23541358bf602e400680f101e6018c05a81b1014a068464c8077026a36ec8c686410a764b7c15a803d038504d607880f300c602d40d880a5034232640018077027e3d5419d803d254a3c247108f0f1b5e08a428d8a392206097c96f8e82814b055c13780a481df055c0af806303622d5c0dd88b480ef018c077807702be000c011809081df018c05a80f101e6165404b407780ee02e400182ed004502960018159025e04c40a082291d7901de0d883631056018c48e80031d3a050401e8301254a3aba031c0f101e60294087806302ba326403b815b0755018e052806301de172401140ef80c601dc30a4063826a06541398195026a029416f810f05ca03c407981b101720034001865b01de0a240008a2115ca01a42728131111a3a0403140ef814a043c07880f3036202e40068c9902ca03bc1754195831e029209ac0b9001a03c407980a5092e2b9464c815702be043c17280770362000c10f815b026a013c14084ff2796085c8288071147e008c32d826d1b76123411492a51e91060e5b5831316b502960528077075502960d88fef00ee4e6411080f101e64244052920881df02e400680ee80ef4e6407880f3036202e4006819515ca060c8108ad10f6a06cc2fb80770fc106661d092b28307043c10c8182832b15f40c6c0b9031727ec000418381e203cc05c800d15ca26ac3f8417985122c7a0a5c6d90b4103ee2f580fa803b13d40a5401b803600720b8c24b054105be264837a82d709a41b5415b97ae088a0aac35306b9054e42c8b46829713fc53340a5814a306209eca3d27260db209cc31b00fe098a09ac1b127321372096c33b00060ce2093c5eb04763e32086c1c11dea3bf42148eca81ff0f4c01140f78e5e2daa009c35b04ca0a8a008c4c30a6d003e559875b001e057c3aa400f807602e403c83dd00761d6c07b80ff0e121c541458111017201e4136832d0026004400784c7027a049c08683d912d610c2086c07904da1d6c196823d0219049e263875b0e2a1c2405c807904da0b640bc810d88620f6207fc0b900f200ec1ee875b01ee02e403c826d065a0ccc186824b09561c6c3848715098e02e401d80130022003c07f821b03d621fc64b860881ff30ac31a855d021a03fc35b410d853e01f40e186950a9e07e45e340ff8afe1ff207bcab300760d241ee88e9000202e400783b120561d844fd40eb80760d2206fc3890745035e2b18a6c819b0c3407b40c983a207ba04dc09b07d60034282840b0cbd01a60878068818b4d3400686ec817f0f5c1ec8033099d00d627a84ff0cee21e2018c0bf006a00c46c240bf9b2200bc6e840bb89320d02047cd6f024e000203dc763079249fa02ec9ed156e35bc62b405793f61eb45b2404989fe13e40f9894a80870f4c124404181c212ac0a2830e80733cb4719825d1b6d00861f686ed01a2316a00ac171117d002603c86370bad000600a8039000237747748b9300123bac21f8abe801300e47768d69000237745c980411c2a14540108ef100ae14b43608eb71efe368c02e81430011010670a801500723bb40108ef100ae14b40008ddd1dd232fc74a80c30092395c0e38d69172601ec7d88917085a23343e887d91dce3b4c3f380bf0f3218bc2a88bb11ed6495c02f8da30a1609d41548007008601040d2807f0286160c1168293052e1b14086407b9c2a00e477680011bba2e4c8e940498002377401c8eed006a07fc44f87d90f3210246b4401583f200e477680011bba385401a85151ad2012475b889f0fb21e6492b80150011012670a81f900723bb40108ef100ae14b40008ddd1dd2012474a91d3087e10b47758cfb1dcd0126318808d0cbd00e60008ddd007205ac752403980ae008477880011bba1ab470a8d690a7206fc02483a11da60dbc023808f1a2600e42bd8e951dde030c28d879d03ae105c6a987d10efe01ec6d1408f80ae35a40108ef100920e8476980470002377470a8e571fce054c02e8eef0496) (ReplayFast.packedGroup 6 0x341e780030bae4ca407f8bd907160f4c01881dd043a2c0a018c96d062d002602580b900f20224295800d07160f3c1e980090062017441591630e56006400f8b391ade023c0ee8f790c622702018c0b900f2002404483d30b9203fc2dc804b079e00c40db9103048605aa018c03101120f4c58140318112172400483d3017201e411583211d79002604483d3009600242e480ff010608ac70d8f050062145406780b90b9202540e940cf8bf62ec476b8d6d0872490a041c0090b92012c05c807901120f4c1e78d6f1762033c9c88b03122600645c593490105033e05c80790012172488d83408013012c05c808907a600240ee898d012635bc45580e90cb2288425f8b02801302e403c808907a60f3c1c58ab71ade3244004874f0e821b3406f83eb10d6031e08884d68013012c05c807901120f3c55b8d6f00ba0f4c1c5852b001a0fb43f083950312065c2ce9265066a2b7c00485bd0045012e0638045017201e4044800d190203fc1c583d3019e05ac85e90070312012c26840cf818e320404480b9079e0fc41e980ff019e1cdc0b48380819f031c6408089017201e41e980ff008a0bec1a081b102c5031e05c807901120f3c1f88093008a07746b783d30716017429589131606031c001898d05ea12ec25a807f028a25fc51987070a0235f458e808317da033c3c440c787e200349c98bd3139e0872041c6bd0846020c7098e11048a37fa041c6bd049e02e437c80890002093c01383d3079e39f473b8067026639fc1d08e7507c20bc402d879f10aa07f40418403080239342fd84bb06be031c46041338416499426f89d682571b7c16641058bfa4c8a077c5fd0dc20412022c12b05c601143bd85c90af604ac05c80010c3217ac04483d301fe196c56a4045825602e409987750baa000c04483cf07a60b7c89482d703721ef43838001116203bc021886b0bca0112077c001013e201c0774133825602e40448ab3079e14ac1e9922101fe4ca44358001025f29f4049412b823206e47f1877b01ca2acc51e873d06c6009419f902102560c2c2d887a282573f3c33040e58eea4192060d0c71e95002e147812b1d95001601b87bf000a1cc42218e97026600dc3df80e50182002c0028443025e1f6c3d480e106fa04d444d92491b7a266412c925d1e4904d609a9249227a363a09acc230c624974922820e82671efc00280e106fa35e2097c4490009015e2be857f017201e491080030f7a0034099812f196a015c09a81410e9e431c3178631090a1bc46eb814714bd05062be857f017201e4910870b107d04d62be857f017201e4910870b107e02e403c857d0afe1ef4910812f196a015c001869b001a07e43a790c70c623f7410d9127268a0a0c18287a080af15f42bf80b900f20e843de8057000104be0978088818f16f405c800d0126031c3ff80df074232c2052c1a510223fcc0524131804a0462090c6750c7901062bd82730081026e34e90770fb901062bd88e7026204842aa809b00820f6496f897707ba000405c84cf11d20d249388b2f023e025440b409b8af61d842be80010af2158c47381210bf60e8404d81f10566157c70c8f011d763b546d3921d1d2e262c6058edf25be39ea04dc7610172157c9c2809a8263000c2bd88e722960b2405c855502620b74587807d13be2c7c58c81ab04122c4a098c5790afa452c1734121826215ec47385ed0c2e1dcc0908421017213c44508ebb1212279423d89ee826300942f6894f214904862bd8fec8083010412b86ad0ee620fc7ef827311ce02e42f5800113be4714588404181120f4c00080b900821aac352856d001a04840978eff026203fc28c8de5033a10fc14a4131817201e43ff85c90e3230dc4f64041824204bc05c80791b56478461b8ebf008205246f2818f14a504be35680b90af601e402a922082433c146b6800107423b5c05c800d079e0484770805b1b51048635681f9030e15ec3d8411f9d76238c758404d804a013208ac0d1004a03d2079c323188102d6028859300f2037c05a40f1868205aa028c07901be0fb42f78051016b4c1c1d1405187da17bc05a80df00a2000c1f7871d0322433c05f40df80f2003429583cf07de0fb40c4819726520e2c00180df022903be6b7821f192d037e04f8020816b01e405a852b12a502d62f98079001a014405a850b218e037a05ac4f9147a00cc4e040a5897a19c403f877881371d6c23340978296142a03bd02b24060e848d5406381360e7a027c973012101166b78c90808702e4006856a807300941988160804b00e401280b900f209b201cc02501e203cc0d880390466055c3ad4039808601140128267007248641ed40458362009402182730b2a2be2021c025017201e442b8024807304bc01c8025065606c40b3804304e500e60128e47004a02e403c8025065609ac01e80030cb60094097806301e606c405c800d046e085c027887f10ba092c05c800d1d5e18cc364850d03c9009603180b5004a00e460a861e807301dc03180b501e203cc0d880390342326429d8dbb01e2018c05a8025008a03cc0d8803903423264001833b01de02940af853b00ee04fc04b811f0cb64a945898e851e3e399c78d8db31c56170425c8782823f01140018c95067502965cf90aa812f011407880f300c602d40d88039034232640128003067603bc64a90931bd6))) (q (q (ReplayFast.packedGroup 6 0xec08a805480b70f4c03183a100b5018e12583d30a564b5499483cf00c606dc50389b880c714ac1e7824b0f460f4c02a80832652078c1c5812f07a614ac1e7800900c6126c12d406383f61adc50f405b879e2acc004857b0122037c0498a21131a07e42bf84bf143e07ec6e28d7f1e6a016c79b405580aa002402880b9001a14ac1e7806313f6316c18a4063879e0154559800900a202e4006852b0af616e44a88aff026a0eaa02ac0090231013e0048ab3009d00d65598cc4803b0084088803b036206e40c48185002a02e400680550a5a322c84680511fba33740be8035013a0c1c185813300020f6c94e859f003a3a4c0db8341049608c40fb8e1b1ada36a4783887f03cd00d601d80f5003e003401a85670afe0e84048881b15660f6c136813b0b2d00d67ee852d001a3d2c1d58035073e1f8407983cf0ca606dc19e8af71c663c8c6bb8f2d1e56091c6db4055804204440c480b90d6e24ec1d080d48043033402a80ef00a23374012803b01720eac010852d0d4a1aac26b8fdd00c60e5c0c5402180aa0b94010908d019a03bc1d58f6b00a200941718009002a02e400686b126064eac090800101fe03c41a08a91036e35440ee838906f229fc04b40ff992e35346a882c31b8103360c685270172003402a8009002a005c2b387b7074203bc028802505c6008462d83ed091e0ef44a280cd036e03c475e40ef80aa03bc0048015017200341c5876d267103be00080b9002a2b4c02a82e305ca02e402680170d4a04dc278834112fe325a02ac055023103561f9818a80ab305401d813109ad008607f8117004218c44cb40218232045c00a800905c63f2412d9123002a02e45be8b7f0ed63f2466e89d5001a259c06a84ff09f200f43db860d036e2cd40008a8507fa28945168a13141a288c889807b22620d0c339882901dd005600a8055028e1ddc00480210c25051e000801505ca0b7401083ab1ed602e417f405580424c0c02a8749004202e4006852d079a0e2c02681470f8e25a42678cdb09523f7481341478e9e1c6c3ad8136813702e4012811110a50156010801500121852010c3cd004202e41d0912307de15e40c540218ace0e8400a8527002e1a9c05c800d007600940888051191603d47ee83cd09ae00844639309099e026c7f48054802b02e400680150a4e0e842bf856702620d1c048811920420f340a4893b2466051c846890d20d230f20a4d21f0eb612a494a4147802a0e8460a8119079a0fbc05c85790afe159c0988fdd03ea000443f81dc802b088c00086b7023200548468f4b07a61e2c1e680b9182a0eac3f08f6b1781050620f825a802b00ec00a413591e204d42a8909107e207da09ac053075504ce0048719156602fc32d412d80760eca07fc03b022903c6012829881d33e040858109209502fe614864f1989026e8fa848e80ab18f403240498bde1f82021cba505962eca00bc25700aa1ab400b852500924c8412b80430e9e20ec04d9275205645c416c8f5d00063f7438d82df017e2db41d840bf800607e4004819f0eb64cac4d2409b8d5a005c29280492642095c021871b05be07e441d8009204e067c8998003209e09cc4d240498d5a196c02186ad017d010e356804300aa196a021c00907b9005e02180170081010e356865b008600943b980950afa1ab417381010172003441f9171168e3f7407440438a4a02542be86ad05ce040405c800d22a21dcc020830d059218fc2aa883f22e22d1c2f585ed057a18bc00180490086409c7fc81a301e22da407f809b00f903fe12a800081372ef43ae809a81e301f41ac882311ae070c34e40e98bda0122067c503077e128a003c007010902fe386883e802303a400880cf0baa29843b98151195202fa067cf81038e033c0ba907281d3071c2a380cf1fd2175487880191f0214dc1368599121a04a46894011838e151c0678fe90012086487888ab003200448398843091e0cb431a826c8023006400840cf8a4e033c07482190ca103a605c856f01d217dc0c540e981d2033c10c8333038e13e427b92f105ce0aec31285230a4e0f72067c0cf0a4e1e3a067c0e90666033c2b985770a4e13e405c856f01e23ffc9578c7d000103c63198f9d0ade02e40008c9700fa0b4437789f881d3148c13940cf8a4e148c9b481c709ee13e40e68650814302e400691b30771027e8a980aa813b2514817408993fa2df45bf83fd0001020e1c58c8a8047040c05e40098112020c001802307a6002407f8169250e0d5c16f861f0259008e2e680228107008c2e680450046002404e809f0112020c07f83cf01720f4c000834114fa1cdc1c0409f8012022404180ff004617b41e982d9268a00649c080f08107172401140799f8e0282011c001011202e403c83cf0a560034004802307a60e2c0418a3d25aa232c07f891b04b6024c05a83f101e6192c3fd9178810702e44fd80b900f20224041808f820e037a041c089079e0fc400483a102b5008e041808901720f3c295800d011e012c04983d304b6008c81585bd1301023e05c8083011e0224295800d22e22bfa047c2e50011020e00482e5011202e41e781cf009627ea028c025013d012e1ca80508013000405c808900f200241d0857b1182220c06f89fa80130114004808907a6012c2e480ff06ae02e403c8169250e187c19d404b801202e403c80890a56) (ReplayFast.packedGroup 6 0x7b411180a30b6d026e050809701121dc400e800b01921a9409b809b0e4a1b3c06dca450219026e35281ed013e003c04d40c9812e028400e80890ca62b9c828810c81830e5c0c640b3990a000204bc6530caa025c38b871b0ca6195405940bf802e0462059c001002a0eb40a981c902d60322044c0bf0112194c32a80030ee2297c5b180b3061a0c6c1888b1316aa036c00587250956030206dc55705a60d3411c817881832df44ac895502ba05ac032806f0b162d045bf80f921ed02ce0448b630006297c0d3815d017e194c32a87710dbe002c5be80a116fe0a3440490f5095612c4413881f104a1c945bd88511fea230c06082d3013e17640328b71032639240598b410da601fc28782032035030633c8b0102f102863298655012f01bc0508096817f2df40448b630006297c3688b5506221b3c5bd815d0962202405f8b7e811302540444097809e025a045c08b199900c60188986817f013c52d40b9809e1d8205ac04f04f1029e005834880f3002c474404b8096000401280170af206c40108d790089012e00b82c9004a012420d800110d6070c255921703b90126000804583aa006c146403587fa2c6a019c1890c1a02e40fd4031801200cc321400b9566013c00080310092320c0228035000628f40fe800b0992012c6bc905f02be047a025c04f1566000c51e92448017013c0018a3d272604341c1800b01b61a6c0c380fc806b00040278049008a2acc1fb8c830012012c291803500661e8c5f84035800200c402783d70706164c01a8b768097000402780450336062455981f7014e0fdc01883a3009604341c1869b0c5e07cc09e404b809e00242d184ab006606845d48821115e199437d89c702cd012600080311566013c00480bf0092012c03c838303d229ec29180c1147a02d45bb92d5072a246a060c009156602fc0248079009e0004018804b070607a453d85230aaa01145bf80dd039a168c00185bd033e0624075831b072a06fc9b785d9275d01e60278529244218bc0b585bd00f1012e02480bf000200c4559804f001200cc1e88a3d2442012c07990511af1012605f8ab3009e0024060803307a248844008ab3009e002402440f39566013c910800903d229ec024d307182a0122060c0010062043406040eb8aaa013c5bf80090b460624962831b10424dbc3f785e116822db40d9835f044a078409c83c101e23a9a06ec0f307fa2ee2060c04f051902fe022800100622acc02785a3018202fc0868b7f16fa07341fe80f3035e03ec31f852901d6079c9c980ff01ba0c7410086bf01e903ee0048276817f2acc004827700122acc01980be8183013c00480fb00660f4451e80c1062903ee0048277009e14a434d80eb03ce18bc2c980cf123503ae32986ff03e6041a052cb9d12c2259453180a516b5034664a821281473d2c35c8911046a05e203bc57d009e046c085811903d6014403b401ba1d2016c00d804f20ba15f404a91231c760e842f383488037013c82e81270ee603ac2f5801b01f6034c068865b11ea028c02d40eb804a03aa051c56f01ae028c1df88de81db003c3c6801f01d9035622e80d6817306ac06a40979812025a041c0b90105027e604809e842f02e4599420f98122ff2067cc09019d02fe60480be81833024060404b8172012a03ccc0900f1022605c8088841702e4476413d981204f205ac0b9016907fe604887c83fb02e414240c98172032202ec0b900b9035e60480d68147302405141fb81720bca0fbc0b905e907d605c844680e702e403941078172041a0f6cc0903d9037660480dc8163302405841938172064a0f9cc0911c107c605c88fc83df02e447d41e98172129a0f3c0b90a3105be604816e83cb302454741e398121eca0eec0b90559075e05c848083ab02e414a41d381722cba053c0b9014d074660488c4839b02e459b41cb8172323a065cc090195071e05c854c838b302446341c198122bfa0dfcc09130106f605c82708377302425441a598120af20d1c0b904a9068605c8a20833f02e4542419d981224520cdc0b9131906566048a3a832302e456d418f981219320c5cc090ded062605c935c830f302468f4185981211ca0becc0923e905e660485d082eb3024396416b98123de20b4cc09221d059e05c8a1e82cb30247f441638172241a0b0c0b91205057605c89fc82b302e44fb4157817228220a5c0b913f1052605c89f4828f02e44ff413b8172280a09ac0b913a504ce05c89de825f02e44f94121817228da08bc0b9145d03fe05c8a2c81eb02e451240f38172284a078c0b905a9037e05c8a0481ab02e44df40cd81722852056c0b91431027605c8a00812f1ddc8434037806e039c3dd88331c6e0e1c7854007805602b40038370801b02e4006804f0bb9024e0278848811f10146734031809e02e40184083976a286c1fc8bc48087203c02182cf05a22e82031c77302a1016e027861480af013c7184055809e02e40188000806b1c6417786ff0e16015c26a8e93030d00c60188035074201544fd4035956600240488009006200d48ba80559566023a01ac009044612dc0ee403180622acc2959329079e002418a83d30a562acc3d1800d012628844f6898d00b612fc09989a2806314ac559932907160f4c1e7800d006a016c4f68ac10062034402a405b879e14ac12583d300b64ca44fd87e106ae)) (q (ReplayFast.packedGroup 6 0x145c1c28833115a36ec36f824b0a3a4e1c30e807119a2329448080db0385002600480178016239a004c0770496002c01d80170012006c0688077001600ec00b80090cb6006e5e580070dbe003c38d808d015e01c421f80c300362f3401b86471bed006e061843f039e006c017814501ce1ee444784c509be000200dc01b1b4900ee12580770232009403c8341001e01fc296803b061207940e1407f8496002c08c8079004a3f7c1a0407981ca4bca03bcc23231a02d4932407584ba08146cd40719c1209746cd406f8006055a006c00d014900d6006803480d300340514021801a0082031c00d01dd017e006818280bb003458d4013801a004a02dc00d01ed0136006804c80b300343ab4057801a072a02ac00d02a9014e006858a809f00344174049801a4c82023c00d02cd01160068580808700345314041801a2d3a01fc00d16b500ce0068b44805b00345c3402b801a2e52014c00d1739009e0068b8e803b003406f4009801a009400b8009003a0c247ee8111004e14b4010803b02ee079432d842522e200a47fd839f02b614dc1f4805d000100a600b83aa804f005c1d6401d804a0024473801d0e7e1d3c35285c5203d007608781110012092c6dd88e70c821fb405586110681006e00680e100aa001c6d3842d16fe368c30080bf1b5500660068b5b02b20ff45ac4011801a2dfa003cd711e02006400382231d5a387c1a5802b1e16004424e8697041a16dc730807d1db2014c7b58bb11e9619ec07640079e02001c787801b0022014477c842b0dba0572003c01b1e0200647228011000e092c00e8dba800f36b400c8e1f069639147858c650fb21e9c0038000803b0074013821f123200a400f865a805300ec00180c6804f14b400f865b22b60b9c8b883350eea1b2c0d2401d801a01447ca82d9003a0cd200fc00d0039006e70f8ecf0032391466f40198002006476780111e02006c27c85770ae6387c1ee8dad0dba0f6455d924d1cc2153c078401b8dba003400c8ecf1c3e148457a8f7d0f2a398401f81f9040e41cc9e082dd1d5900661d08ed90002011c00c83cd1b5a1b7477180270e021e4c02c40199e0e003400083a1002200642c5852701a60e8401d80c5077a0efc0cc80b324ed0066780800109be3b6477c842708b200345f1847d1905004608c80191e16387c008801711fe3c3c7678d711bce36b47cd88370f7e2dd4016807f11b100660088ecf1c3e381466f40119c3e00447228f0b1bce35c4014889f0fb21e6436e805e802300340088f070232005c4ad85271ae211fc7308015107500466f38119002e3c3c2258f010002137c5be400d80b6010c020800d01ae02e4261809501ba013c15580ac801b01242818043002e0034031856f00220e8406580dd012a00cc16485790aaa000400d8041061a006490e8083019a045c9bd8120803300442b783a10af2140c06581c28023010c00b800d00c6140c2b780dd0002006c02783d907ba0e9403c849f03820ec405b811101620112006c5030086005c2bc856f01ba015c027801100320f6c1ec84ab099e0e843b9800d0126032c186801f00de01a407a812d02d20674117406f81ba010c04a82c90af2000400d80c080d3010c00b804f18bd007e06e8043012a00cc16485790aaa000400d81a303e2074c00f8a8704221a7a00fc01b000202540d1857903e21da406e81ef01e202a4602812317c9006602b80110a06010c04a80170af2158c2b7801b009e0f2c00c801f0ee600340f183cd076207040c7867d18aa0364113401f8086006c03a83cb00e201a400f929d012a005c164856f01ba013c26781b707ba1d641d0820b01960502008c01b009e004494e826c8023140c02180170af215bc06e8057009e0f6c1ec84ab099e0e84836916b01960044377804300ae0254164857901e206449c280f28087037400d8119008603a4037850306120f2a037c043003603a494e80eb079a15e42b780dd0002013c2fd806f00ee06dc32b8e7d1b523c1c6b680c91e1101de02b81290121010e07583a1012a01dc0218b970202046c81081190716158c2b780dd009e0f6c07c84cf0ee6035402b8115021103e60dd81950a06093203bc5791d4e01dc68b80f081eb49dc9ec905e81d303ac1e680570236408460a811907420e2c2b1856f041e0f141e180d3263603a40ff40f380fa071c09a40eb80ae046c32881ea808715e4000801b00ae22cc0de83f900850376098805b012a012a064c5170191018e0278062815b02540258340810700cc04182090972422c056408381064d0c0eb40db955a3e5206cc05706a1028600780a08193113446a40ad97862d4405640c18066085c0fa81d32436209c44e87dd163102ce0df817481630eb400b880481474b6400e80d88143002c03293ab02fa31ea04fcb690002052c1fc83fd16d6006c5b0409b8bb209fa01acb19006a04ca04bcb7d169a2e3497f8b84811332242a18a870a7d0196007800b108605f4358400f8ee2025c04d800b001e05f4392400f8136005c08c809b002e028c04880a10d46027c05586530caa01943b8870309aa3f9400580970112000c7ee800f003a074406d40a38afe026e05086550136059406083aa8137028c04d82db0755026e051809700161dc439280a101361a9404f82dd0d0e35bc059409b81360462051c09700161dc439286550162) (q (ReplayFast.packedGroup 6 0x5ec13e80328027003c03e801300da027a009c07d002e01f40078065003200a2007c00100a60024186800f0026005403e80a1002212ac011805908ea00b200ac009001e027c3b7830d003a00544139396802b001c02e8013066e010c00a80088027003c1868009003a06b4014801b00fa004c413889d27e60042009c013013d006e014800f013e0c3400cc00100a60024011915d005a209c44e80190086204423a8010803300940d8804d00c635e4008400f800e017400e8009064a0ccc198800d001e00640044015913a005200cc47b0021005e1a9830d00ca00a418f805f007a010a00ac18100210026015800580020024002800f992a01f2004c017104e002440e800e8013005c40f8ff500120ff4029800500fa0fc45a185e111ca076461a8b4d03b601a4561400f801e015c00483fd16fa014c1d783bd171a12d400a8ce6802f003c02b800907fa027c002807d226243d45cc830d00c9003e002807d00120ff40078b7c802b101420383b51709003e02681b1004a00846bc400982ba001403e800b0012055c00787710142014c09d8151099a1dac04e8057002a008c0a34015827611d483a889910ea4bfc41a81488013002404e800500fa014c1de8015017a065c880401580120274029910d025e178409d84b9077a00140a38475002e00540ac817306fe0d9402b9069061a0c940d488110db600d444a8897044a16b47fa87ef04f6098c130808105f10056004809d0276014c1de910d0972051c23a8017025e1b7c002807d001605fc09981b5014e00541ed4017813e419c186831306ca0562004c00500fa121c25980530276008c0a3847522d2015c098803d05920b8c16e8088800b005c09d87650d12057423d8009013a12b4002837d071200640ab86bf278e006c0a38669080e0494227841510de180446d87668037014c1ca80cf037e2e4200cc38906fa057409d84ad08f6014c005801f00ae060409181a91132225444b886d11021f0400d83af0032092c01787c5029a0c3407084c114fa051c39084070c7e113a017c3af14fe060444c886d095a11ec0338031028600bc2288741080e0fb41ca81468063060444b87c1112a22040d48123095a0f7c0a780e3098202140a3879f080e20e4363402f83520c340a184690c7e115200fca610031001600b801f00de001400f801702ba1a24012812a800b00bc1d7801f027e005c004809d0276057423d800b02c605843b286890116196c0ab86bf278e00c430085fd0b5a16a42d2800519ee36e408e8667010d00160708a95201a001441b40318d7e12b47998415086e23ac40e8376805f002c1ec401f802e057409d8009013a12b423d805300ae06040d48899112a21d47fa888100360ebc1f8812f0bc213040a38669080e1f2c231838d02f60fb404d806b04f9006e091813b095a014c7b78493028e10141da4009802e04ec0ae847b00a6002c3b28689077a006c1ea84c9098e015c0ab80730302226444b88d7115e13040a38365061a002200dc053077a25b453f813b08f61a241be838b071206140b7818b038a35f402b84ab080a055c0c093c7113221b422740178d120ff40298017077a29fc4b68b7d00360df41c58389030a062c0e28d7d095610140288b99278e130453e8b85038605ac227806110d20314438880c8037002c1ff8052802f014c00b83950206480c87c80f52245005e00c83fb07fa014c5c68b85002e06ac34481c316fa006c203800b0496007c02b84b51ede431447983af11de2e645ac83f1065a2d0c890901b05921fdc43a886d08c20e341f683ef0e42114c089401f96fa0d4c5c681b1004a29948508b99042a29249e3807a8037101c3348689110a221c44588750ff220a423192ff08c201540bd838d14ae46140ef86c3168500660038034802f027c1fe8b85171a002c3b2868903862df420380170c7e4f1c5cc87750006261c02b8019096a0d142ec85fd05623d0200bc3fd16fa1a240e1809f170a19a45c68765002e000c5cc8125277216b401c8b18802f0ff45be86890386027c5c28669171a1d9402b84b5002e2e6400d801f11e60d1444285ff25c5007e1fe8b85171a2df420386890386027c0058b59065200c404c8f4080370ff45c68b850d12070c5be8057002e2e6433487650c0217f434c860f11b62d6443b8367012d005e25a86690eca1a2436f81250cb6133c9dc8d35020900263348665278e11dc3008698800f092c00b801b0016034403e8037005e007c5e68c2f00121eac8c68441000e006c34a8f4f05be0b5c0278171257a01c44198419115a2f2c012815d002216b403a90fb1511007e00487ab231a001c00f8037037200243d58dbb231a001c00b824b0a4e01f434a8f4f05be0d84024804f008a05b417e84d4806f006c00b824b005e0d040258130805f00243d5918d000e007e8ea918e8037092c00480170016006c5e680370f56463403e8691259e001c28b86df1a0e007c03884fb17960e8402892030385007e017801e806f002c0018c950ee2005405d401f8016006c5e680090f5636ec8c6824b0ea2200434a8119003e0e8400087ad008d006e00b800b000e00243d585171b76463400186df049611046178385106622b400d86490c4601c494780e5005f005c0058dbb0006092c668928f05ae240200dc00b000e00243d5918d0d2a3d3c3448441185e) (ReplayFast.packedGroup 3 0xa00240008053001e004c00580410022000c02184bb0302003444a82a509820ed44408027075e023a001c011001601040098689001200740d6800700ba00e4001805b25ce00a2006c02d002211ec00e813f0302226443a92ff08ca009c1c683bd06ca0da4263800c80170044009800100a6001c02e80091bf2002c0218039004a06c404f8a65214200a457d803e801704fc0048013002211ec007800100a60074005802d002a009c1de836521fe003200ac0130cd200440048181112a22047fa889910ea12ec23d801d00020fe402980070c7223cc7b784070e660ebc477846307e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30195 : (runProg 6 (evenMask 217) (s30195,get4 s30195 0) p30195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h68 h70 h76 h82 h88 h90 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z978,(R (R Z4821 u26 26) u90 90),Z978,Z978⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5955 u68 68) u70 70),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2871,(R (R Z7195 u82 82) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z264,Z3733,Z264,Z264⟩,⟨Z1167,(R Z5173 u106 106),Z1167,Z1167⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z6215 u82 82) u108 108),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3061 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3986,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1492,(R Z5309 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2533 113),Z6588,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3209,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z739 15),(R Z4498 u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5570 u26 26) u90 90) u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2695,(R (R Z6884 u70 70) u82 82),Z2695,Z2695⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4882,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z2133 u106 106),(R (R Z6011 u68 68) u108 108),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2920 49),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3764,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),Z5200,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2342,Z6314,Z2342,Z2342⟩,⟨Z3097,(R (R Z7503 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z621 15),Z4158,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1520,(R Z5348 u112 112),Z1520,Z1520⟩,⟨(R u49 Z2551 49),(R Z6656 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3225,Z7691,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z757 79),(R Z4678 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1847 100),Z5600,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2750,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2750,Z2750⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1070,(R (R Z5059 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2150,(R Z6080 u70 70),Z2150,Z2150⟩,⟨Z2971,(R (R Z7283 u82 82) u108 108),Z2971,Z2971⟩⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,⟨Z1389,(R (R Z5229 u26 26) u90 90),Z1389,Z1389⟩,⟨(R Z2369 u38 38),(R (R (R Z6374 u24 24) u88 88) u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3128 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z680,(R Z4298 u112 112),Z680,Z680⟩,⟨(R Z1552 u90 90),(R (R (R Z5424 u26 26) u90 90) u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2621 113),(R (R Z6731 u68 68) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3250 127),(R Z7835 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4765,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5747 u112 112),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2789 102),(R (R Z7029 u70 70) u108 108),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3452⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3701,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1098 u24 24),(R (R (R Z5111 u26 26) u90 90) u112 112),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2210,Z6148,Z2210,Z2210⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7318 u24 24) u88 88),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1438,(R Z5288 u112 112),Z1438,Z1438⟩,⟨Z2477,(R (R Z6398 u24 24) u88 88),Z2477,Z2477⟩,⟨Z3182,(R (R Z7542 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4409 u26 26) u90 90),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1645,(R (R Z5534 u26 26) u90 90),Z1645,Z1645⟩,⟨Z2678,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2678,Z2678⟩,(R u63 Z3267 63)⟩,⟨⟨Z948,Z4787,Z948,Z948⟩,⟨Z1978,(R Z5838 u106 106),Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,(R (R Z4825 u26 26) u90 90),Z985,Z985⟩,⟨Z2095,(R (R Z5964 u68 68) u82 82),Z2095,Z2095⟩,⟨(R Z2884 u24 24),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z272 u38 38),Z3739,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),(R Z5177 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2300,(R (R Z6238 u24 24) u88 88),Z2300,Z2300⟩,⟨Z3071,Z7440,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4002,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1497,(R Z5323 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2538 113),Z6608,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3213,(R (R Z7563 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z744 79),Z4530,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R Z5575 u26 26) u90 90),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2706 49),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R Z4886 u106 106),Z1027,Z1027⟩,⟨Z2138,(R Z6023 u68 68),Z2138,Z2138⟩,⟨(R u49 Z2932 49),(R Z7235 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3774,Z353,Z353⟩,⟨Z1341,(R Z5204 u112 112),Z1341,Z1341⟩,⟨Z2347,(R (R Z6352 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3108,(R (R Z7508 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z634 15),Z4190,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1530,(R Z5366 u106 106),Z1530,Z1530⟩,⟨(R u113 Z2572 113),Z6672,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3229,(R Z7726 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z762 15),Z4706,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R Z5656 u106 106),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨Z2764,(R (R (R Z6955 u24 24) u70 70) u88 88),Z2764,Z2764⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1075,Z5067,Z1075,Z1075⟩,⟨Z2154,(R Z6100 u70 70),Z2154,Z2154⟩,⟨Z2986,(R Z7287 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),Z3830,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R (R Z5234 u26 26) u90 90),Z1394,Z1394⟩,⟨(R u102 Z2383 102),(R (R Z6380 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3140 63),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4310,Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5510 u26 26) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2632 113),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3254 127),(R Z7845 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4771,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z5818 u106 106),Z1911,Z1911⟩,⟨(R u102 Z2793 102),(R Z7041 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3707,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5127,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2230,Z6168,Z2230,Z2230⟩,⟨(R u63 Z3024 63),Z7350,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3876,(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1447,(R Z5293 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2510 49),Z6496,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3191,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),Z3191,Z3191⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4414 u26 26) u90 90),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1656 u88 88),(R (R (R Z5538 u26 26) u90 90) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2682,(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),Z2682,Z2682⟩,(R u63 Z3271 63)⟩,⟨⟨Z952,Z4794,Z952,Z952⟩,⟨Z2016,(R Z5845 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2837 127),(R (R Z7094 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z992 u24 24),Z4851,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2107,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2107,Z2107⟩,⟨(R Z2906 u104 104),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3746,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1181,(R Z5187 u112 112),Z1181,Z1181⟩,⟨Z2316,Z6272,Z2316,Z2316⟩,⟨Z3085,Z7485,Z3085,Z3085⟩⟩,⟨⟨(R u76 Z603 76),Z4030,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1503,(R (R Z5332 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u49 Z2543 49),Z6616,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3217,(R Z7638 u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z748 79),Z4546,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),(R (R Z5579 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),(R (R Z6913 u70 70) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,Z4892,Z1051,Z1051⟩,⟨Z2142,(R Z6042 u70 70),Z2142,Z2142⟩,⟨(R u113 Z2947 113),(R (R Z7243 u82 82) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3793,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1366,(R (R Z5208 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2352,(R (R Z6360 u24 24) u88 88),Z2352,Z2352⟩,⟨(R Z3118 u108 108),(R (R Z7512 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4242,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1540,Z5394,Z1540,Z1540⟩,⟨(R u49 Z2595 49),(R Z6684 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3235 63),Z7755,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4726,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1885,Z5729,Z1885,Z1885⟩,⟨(R Z2777 u38 38),(R (R Z6977 u70 70) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3686,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1083,Z5072,Z1083,Z1083⟩,⟨Z2158,(R (R Z6116 u24 24) u88 88),Z2158,Z2158⟩,⟨(R Z2991 u26 26),(R (R Z7308 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z5247,Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6387 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,(R (R Z4378 u26 26) u90 90),Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5519 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z886 u26 26),(R Z4777 u106 106),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1958 102),(R Z5822 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2797,(R Z7049 u82 82),Z2797,Z2797⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3716,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1127 u70 70) u82 82),(R Z5144 u112 112),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨(R Z2240 u108 108),(R Z6184 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3881,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1470,(R Z5297 u106 106),Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R Z6551 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3197,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z728 15),Z4426,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2686,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2686,Z2686⟩,(R u127 Z3291 127)⟩,⟨⟨Z965,Z4798,Z965,Z965⟩,⟨(R Z2027 u104 104),(R (R Z5849 u106 106) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),Z7159,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3598,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z4857,Z1005,Z1005⟩,⟨Z2125,(R Z6000 u68 68),Z2125,Z2125⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3760,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1260 u26 26),(R (R Z5194 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2326,Z6292,Z2326,Z2326⟩,⟨Z3092,(R (R Z7497 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4126,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1510,(R (R (R Z5336 u26 26) u90 90) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2547 49),(R Z6640 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3221,(R Z7680 u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z752 79),(R Z4634 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1798 100),(R (R (R Z5583 u26 26) u90 90) u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),(R Z6942 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1058,(R Z4900 u112 112),Z1058,Z1058⟩,⟨Z2146,(R Z6064 u70 70),Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R (R Z7252 u82 82) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),Z3810,(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z402 u68 68) u70 70) u88 88) u104 104)⟩,⟨Z1375,(R (R Z5223 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2360,(R (R Z6366 u24 24) u88 88),Z2360,Z2360⟩,⟨(R Z3122 u108 108),(R (R Z7516 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4270,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1547 u90 90),Z5405,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u49 Z2608 49),Z6712,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3244 63),(R (R Z7818 u104 104) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4760,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1894 u38 38),(R (R Z5734 u106 106) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2782 102),(R Z7000 u70 70),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3691,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1093,(R (R Z5103 u26 26) u90 90),Z1093,Z1093⟩,⟨Z2191,Z6135,Z2191,Z2191⟩,⟨(R Z3013 u90 90),(R (R Z7314 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1428 76),(R Z5264 u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6392 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3165 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z704,(R (R (R Z4395 u26 26) u90 90) u106 106),Z704,Z704⟩,⟨Z1629,(R (R (R Z5528 u26 26) u90 90) u112 112),Z1629,Z1629⟩,⟨(R Z2670 u36 36),(R Z6768 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,(R u127 Z3263 127)⟩,⟨⟨Z917,Z4781,Z917,Z917⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R Z5833 u112 112),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,⟨Z2806,(R (R Z7084 u24 24) u88 88),Z2806,Z2806⟩,Z3495⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3725,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1150 u24 24),(R Z5168 u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2248,(R Z6200 u82 82),Z2248,Z2248⟩,⟨(R u127 Z3050 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3886,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1480,Z5301,Z1480,Z1480⟩,⟨(R u113 Z2527 113),Z6568,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3201,(R (R Z7555 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),Z4458,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5566 u26 26) u90 90) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2690 100),(R Z6836 u68 68),(R u100 Z2690 100),(R u100 Z2690 100)⟩,(R u127 Z3297 127)⟩,⟨⟨Z970,(R (R Z4815 u26 26) u90 90),Z970,Z970⟩,⟨Z2039,(R Z5865 u112 112),Z2039,Z2039⟩,⟨Z2855,(R Z7177 u82 82),Z2855,Z2855⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3561,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,(R (R (R Z4822 u26 26) u90 90) u112 112),Z979,Z979⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5959 u68 68),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2881 u24 24),(R Z7196 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z269 u38 38),Z3735,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1168,(R (R Z5174 u106 106) u112 112),Z1168,Z1168⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z6216 u82 82) u108 108),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3062 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z3993 u26 26) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1494,Z5310,Z1494,Z1494⟩,⟨(R u113 Z2534 113),Z6596,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3210,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z741 15),Z4502,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5571 u26 26) u90 90) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2700,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2700,Z2700⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R Z4883 u106 106),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z2134 u106 106),(R (R Z6012 u68 68) u108 108),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2921 49),(R Z7216 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3765,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R Z5201 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2343,(R Z6322 u104 104),Z2343,Z2343⟩,⟨Z3099,(R (R Z7504 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),Z4170,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1525 u26 26),Z5352,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2568 113),Z6660,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3226,(R Z7714 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z758,Z4682,Z758,Z758⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5604 u112 112),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2753,(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),Z2753,Z2753⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1071,Z5060,Z1071,Z1071⟩,⟨Z2151,(R (R Z6083 u70 70) u108 108),Z2151,Z2151⟩,⟨Z2976,(R (R Z7284 u82 82) u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,(R (R (R Z5231 u26 26) u90 90) u112 112),Z1390,Z1390⟩,⟨(R Z2373 u38 38),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3136 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z688,Z4302,Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5427 u26 26) u90 90) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2622 113),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3251 127),(R Z7836 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4767,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5748 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2790,(R (R Z7030 u70 70) u108 108),Z2790,Z2790⟩,Z3454⟩⟩,⟨⟨⟨Z194,Z3703,Z194,Z194⟩,⟨(R Z1100 u24 24),(R (R Z5112 u26 26) u90 90),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2212,(R Z6152 u108 108),Z2212,Z2212⟩,⟨Z3018,(R (R Z7319 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z477,Z3873,Z477,Z477⟩,⟨(R u76 Z1439 76),Z5289,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2478,(R (R Z6399 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3183,(R (R Z7544 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4410 u26 26) u90 90),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1653 u88 88),(R (R (R Z5535 u26 26) u90 90) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 Z2679 100),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,(R u63 Z3268 63)⟩,⟨⟨Z949,Z4788,Z949,Z949⟩,⟨Z2001,(R (R Z5839 u106 106) u112 112),Z2001,Z2001⟩,⟨(R u63 Z2824 63),(R (R Z7091 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z986,Z4827,Z986,Z986⟩,⟨Z2096,(R Z5968 u68 68),Z2096,Z2096⟩,⟨(R Z2885 u24 24),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z273 u38 38),Z3741,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1177 u88 88),(R Z5179 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2301,(R (R Z6240 u24 24) u88 88),Z2301,Z2301⟩,⟨Z3074,(R Z7472 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z556 79),Z4006,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1499,(R (R Z5327 u26 26) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z6611 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3214,(R (R Z7564 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z745 79),Z4534,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5576 u26 26) u90 90),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2707 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R Z4887 u106 106),Z1038,Z1038⟩,⟨Z2139,(R Z6024 u68 68),Z2139,Z2139⟩,⟨(R u113 Z2940 113),(R Z7237 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z357,Z3787,Z357,Z357⟩,⟨Z1355,Z5205,Z1355,Z1355⟩,⟨Z2348,(R (R Z6354 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3110,(R (R Z7509 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4198 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1534,(R Z5369 u112 112),Z1534,Z1534⟩,⟨(R u113 Z2573 113),(R Z6675 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3232 63),Z7727,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4710 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),Z5662,(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108)⟩,⟨Z2766,(R (R (R Z6956 u24 24) u70 70) u88 88),Z2766,Z2766⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1076,Z5068,Z1076,Z1076⟩,⟨Z2155,(R Z6104 u82 82),Z2155,Z2155⟩,⟨(R Z2988 u26 26),(R Z7289 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z429,Z3831,Z429,Z429⟩,⟨Z1399,Z5239,Z1399,Z1399⟩,⟨Z2384,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3151 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z692,(R (R Z4314 u26 26) u90 90),Z692,Z692⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5514 u26 26) u90 90) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3255 127),(R Z7846 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4772,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R Z5819 u106 106) u112 112),Z1923,Z1923⟩,⟨Z2794,(R Z7042 u82 82),Z2794,Z2794⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3708,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5137,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2236 u108 108),(R Z6172 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3025 63),Z7387,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3878,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1452,(R (R Z5294 u106 106) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2511 49),Z6540,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3194,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4415 u26 26) u90 90),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1657 u88 88),(R (R Z5539 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2683 100),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,(R u63 Z3272 63)⟩,⟨⟨Z961,(R Z4795 u112 112),Z961,Z961⟩,⟨Z2022,(R Z5846 u106 106),Z2022,Z2022⟩,⟨(R u127 Z2840 127),Z7131,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z993 u24 24),(R Z4852 u106 106),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2108,(R Z5982 u68 68),Z2108,Z2108⟩,⟨(R Z2907 u88 88),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z320 15),Z3756,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1256 u26 26),(R Z5188 u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2317,(R Z6276 u108 108),Z2317,Z2317⟩,⟨Z3086,(R (R Z7489 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4034 u112 112),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1504,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z6628,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3218,Z7639,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z749 79),Z4550,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),(R (R Z5580 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1052,(R Z4894 u112 112),Z1052,Z1052⟩,⟨Z2143,(R (R (R Z6046 u24 24) u70 70) u88 88),Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R Z7244 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3794,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1369,Z5214,Z1369,Z1369⟩,⟨Z2354,(R (R Z6362 u24 24) u88 88),Z2354,Z2354⟩,⟨Z3119,(R (R Z7513 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4258 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1541,Z5395,Z1541,Z1541⟩,⟨(R u49 Z2596 49),(R Z6688 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3238 63),Z7768,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4751,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1886,Z5730,Z1886,Z1886⟩,⟨(R Z2778 u38 38),(R Z6981 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1084,(R (R Z5074 u26 26) u90 90),Z1084,Z1084⟩,⟨Z2159,Z6119,Z2159,Z2159⟩,⟨Z2992,(R (R Z7309 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),Z3849,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5251 u106 106),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6388 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z696,(R (R Z4390 u26 26) u90 90),Z696,Z696⟩,⟨Z1606,(R (R Z5521 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2645,(R (R Z6761 u68 68) u82 82),Z2645,Z2645⟩,(R u127 Z3259 127)⟩,⟨⟨Z887,Z4778,Z887,Z887⟩,⟨(R u102 Z1967 102),Z5826,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2798 102),(R (R Z7054 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3718,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z5147,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2241,(R Z6186 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3037 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z496 76),Z3882,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1471,Z5298,Z1471,Z1471⟩,⟨(R u49 Z2524 49),(R Z6552 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3198,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z730 15),Z4438,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5562 u26 26) u90 90) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2687 100),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,(R u127 Z3292 127)⟩,⟨⟨Z966,(R (R Z4799 u26 26) u90 90),Z966,Z966⟩,⟨(R Z2028 u104 104),(R Z5850 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R Z7163 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4858,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2128,(R (R Z6004 u68 68) u104 104),Z2128,Z2128⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7211 u24 24) u82 82) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3761,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,Z5195,Z1273,Z1273⟩,⟨Z2327,(R (R Z6294 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3094,(R (R Z7498 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R Z4134 u26 26) u90 90),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1514,(R (R Z5337 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u49 Z2548 49),(R Z6648 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3222,Z7684,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z753 79),Z4638,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1799 100),(R (R Z5584 u26 26) u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2743 113),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1063,Z4901,Z1063,Z1063⟩,⟨Z2147,(R Z6071 u70 70),Z2147,Z2147⟩,⟨(R u113 Z2958 113),(R Z7253 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z3811,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1376,(R (R Z5224 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2361,(R (R Z6368 u24 24) u88 88),Z2361,Z2361⟩,⟨(R Z3123 u108 108),(R (R (R Z7517 u24 24) u88 88) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),Z4282,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1548 u90 90),Z5409,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u49 Z2609 49),(R (R Z6713 u68 68) u70 70),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3247 63),(R (R Z7823 u104 104) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4761 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1896 u38 38),(R Z5736 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2783,(R (R Z7020 u70 70) u104 104),Z2783,Z2783⟩,Z3417⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3692,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1094,(R (R Z5104 u26 26) u90 90),Z1094,Z1094⟩,⟨Z2192,Z6136,Z2192,Z2192⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R (R Z7315 u24 24) u88 88) u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z450 65),Z3863,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1429,Z5265,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6394 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3166 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z709,(R (R Z4398 u26 26) u90 90),Z709,Z709⟩,⟨(R Z1630 u24 24),(R (R Z5529 u26 26) u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u36 36),(R Z6775 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3264⟩,⟨⟨Z922,Z4782,Z922,Z922⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),(R Z5834 u112 112),(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,⟨(R u63 Z2808 63),(R (R Z7085 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3496⟩⟩,⟨⟨⟨Z249,Z3726,Z249,Z249⟩,⟨(R Z1151 u24 24),Z5169,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2254,(R Z6204 u82 82),Z2254,Z2254⟩,⟨(R u127 Z3051 127),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3907,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,(R Z5303 u112 112),Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R Z6576 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3202,(R (R Z7556 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z735 15),Z4470,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2691,(R Z6873 u68 68),Z2691,Z2691⟩,(R u127 Z3299 127)⟩,⟨⟨Z972,(R (R Z4818 u26 26) u90 90),Z972,Z972⟩,⟨Z2040,(R Z5869 u112 112),Z2040,Z2040⟩,⟨Z2859,(R Z7184 u82 82),Z2859,Z2859⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R (R Z4823 u26 26) u90 90),Z980,Z980⟩,⟨Z2083,(R (R Z5962 u68 68) u82 82),Z2083,Z2083⟩,⟨(R Z2882 u24 24),(R (R Z7197 u82 82) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z270 u38 38),Z3737,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1171,(R Z5175 u106 106),Z1171,Z1171⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6220 u82 82),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u127 Z3063 127),Z7433,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z3994 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1495,Z5312,Z1495,Z1495⟩,⟨(R u113 Z2536 113),Z6600,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3211,(R (R Z7561 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z742 79),Z4510,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1736 u36 36),(R (R (R Z5573 u26 26) u90 90) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2701 49),(R Z6897 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3320⟩⟩,⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨Z1023,(R Z4884 u106 106),Z1023,Z1023⟩,⟨Z2135,(R Z6015 u68 68),Z2135,Z2135⟩,⟨(R u49 Z2927 49),(R (R Z7233 u82 82) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3769,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),Z5202,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2344,Z6344,Z2344,Z2344⟩,⟨Z3101,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z630 15),(R Z4174 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1528,Z5362,Z1528,Z1528⟩,⟨(R u113 Z2569 113),Z6663,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3227,(R Z7723 u108 108),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z760 15),(R Z4694 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),Z5630,(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108)⟩,⟨Z2755,(R (R (R Z6953 u24 24) u70 70) u88 88),Z2755,Z2755⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1072,Z5062,Z1072,Z1072⟩,⟨Z2152,(R (R Z6084 u70 70) u108 108),Z2152,Z2152⟩,⟨Z2977,(R (R Z7285 u82 82) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z415 1),Z3826,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,(R (R Z5232 u26 26) u90 90),Z1392,Z1392⟩,⟨(R Z2374 u38 38),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3137 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z689,Z4306,Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5428 u26 26) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6741 u68 68) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3252 127),Z7839,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4768,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),(R Z5749 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2791 102),(R Z7033 u70 70),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3704,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1102 u24 24),(R (R Z5113 u26 26) u90 90),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2214,Z6156,Z2214,Z2214⟩,⟨(R u63 Z3019 63),Z7340,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3874,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u76 Z1440 76),Z5290,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2479,(R (R Z6400 u24 24) u88 88),Z2479,Z2479⟩,⟨Z3185,(R (R Z7545 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z720,(R (R Z4411 u26 26) u90 90),Z720,Z720⟩,⟨(R Z1654 u88 88),(R (R Z5536 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2680,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2680,Z2680⟩,(R u63 Z3269 63)⟩,⟨⟨Z950,(R Z4792 u106 106),Z950,Z950⟩,⟨Z2002,(R (R Z5843 u106 106) u112 112),Z2002,Z2002⟩,⟨(R u63 Z2826 63),(R (R Z7092 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z990,(R Z4831 u106 106),Z990,Z990⟩,⟨Z2099,(R Z5970 u68 68),Z2099,Z2099⟩,⟨Z2886,(R (R (R Z7204 u24 24) u82 82) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z300,Z3742,Z300,Z300⟩,⟨(R Z1179 u88 88),(R Z5183 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2303,Z6246,Z2303,Z2303⟩,⟨Z3079,(R Z7479 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z557 79),Z4018,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1500,(R (R Z5328 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2541,(R Z6612 u108 108),Z2541,Z2541⟩,⟨Z3215,(R (R Z7565 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z746 79),(R Z4538 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R (R (R Z5577 u26 26) u90 90) u112 112),Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z4888 u106 106),Z1046,Z1046⟩,⟨Z2140,(R (R Z6035 u70 70) u82 82),Z2140,Z2140⟩,⟨(R u113 Z2943 113),(R (R Z7241 u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z366,Z3791,Z366,Z366⟩,⟨Z1356,Z5206,Z1356,Z1356⟩,⟨Z2349,(R (R Z6356 u24 24) u88 88),Z2349,Z2349⟩,⟨Z3112,(R (R Z7510 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z646 79),Z4210,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1535,Z5372,Z1535,Z1535⟩,⟨(R u113 Z2575 113),(R Z6676 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3233 63),Z7728,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4714 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),(R Z5725 u106 106),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108)⟩,⟨Z2768,(R (R (R Z6957 u24 24) u70 70) u88 88),Z2768,Z2768⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1081,(R Z5069 u112 112),Z1081,Z1081⟩,⟨Z2156,Z6107,Z2156,Z2156⟩,⟨(R Z2989 u26 26),(R (R Z7293 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z3832,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z5243 u112 112),Z1401,Z1401⟩,⟨(R u102 Z2394 102),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3152 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z693,(R (R Z4370 u26 26) u90 90),Z693,Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5517 u26 26) u90 90) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3256 127),(R Z7848 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z877,Z4773,Z877,Z877⟩,⟨(R u102 Z1955 102),(R Z5820 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2795 102),(R (R Z7046 u82 82) u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3464⟩⟩,⟨⟨⟨Z218,Z3710,Z218,Z218⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5141 u106 106),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R Z2237 u108 108),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3030 63),Z7392,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z484 u26 26),Z3879,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1464,(R Z5295 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2514 49),Z6547,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3195,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4416 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5540 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,(R (R (R Z6802 u24 24) u68 68) u88 88),Z2684,Z2684⟩,(R u63 Z3273 63)⟩,⟨⟨Z963,Z4796,Z963,Z963⟩,⟨(R Z2024 u104 104),(R (R Z5847 u106 106) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),Z7133,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z995 u24 24),(R Z4855 u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2121,(R Z5996 u68 68),Z2121,Z2121⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3758,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1257 u26 26),(R Z5189 u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2318,Z6280,Z2318,Z2318⟩,⟨Z3087,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4038,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1508,(R (R Z5334 u26 26) u90 90),Z1508,Z1508⟩,⟨(R u49 Z2545 49),(R Z6632 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3219,Z7640,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z750 79),(R Z4622 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z5581 u26 26) u90 90) u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2733 113),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1053,Z4897,Z1053,Z1053⟩,⟨Z2144,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2144,Z2144⟩,⟨(R u113 Z2953 113),(R Z7245 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3799,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1370,(R Z5215 u106 106),Z1370,Z1370⟩,⟨Z2355,(R (R Z6363 u24 24) u88 88),Z2355,Z2355⟩,⟨(R Z3120 u108 108),(R (R Z7514 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4262,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1542,(R (R Z5399 u106 106) u112 112),Z1542,Z1542⟩,⟨(R u49 Z2597 49),Z6697,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3239 63),Z7793,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4754 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),Z5731,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z6985 u70 70) u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3408⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3689,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1085,Z5076,Z1085,Z1085⟩,⟨Z2162,Z6123,Z2162,Z2162⟩,⟨Z3002,(R (R Z7310 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5260,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6390 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z697,(R (R (R Z4393 u26 26) u90 90) u106 106),Z697,Z697⟩,⟨(R Z1627 u24 24),(R (R (R Z5525 u26 26) u90 90) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2647,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2647,Z2647⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z888 u26 26),Z4779,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5828 u112 112),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2799 102),(R (R Z7068 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3719,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,(R Z5165 u106 106),Z1129,Z1129⟩,⟨Z2243,(R Z6192 u82 82),Z2243,Z2243⟩,⟨(R u127 Z3045 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3883,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1478,(R Z5299 u112 112),Z1478,Z1478⟩,⟨(R u113 Z2525 113),Z6555,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3199,(R (R Z7553 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),(R Z4442 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5563 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2688,(R Z6826 u68 68),Z2688,Z2688⟩,(R u127 Z3294 127)⟩,⟨⟨Z967,(R (R Z4813 u26 26) u90 90),Z967,Z967⟩,⟨Z2029,(R Z5853 u112 112),Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4876 u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2130 u106 106),(R Z6007 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2912,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),Z3762,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,Z5196,Z1274,Z1274⟩,⟨Z2328,(R (R Z6296 u24 24) u88 88),Z2328,Z2328⟩,⟨Z3095,(R (R Z7501 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4142,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1515,(R (R Z5338 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u49 Z2549 49),(R Z6652 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3223,Z7685,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z754 79),Z4646,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1800 100),(R (R Z5585 u26 26) u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),(R (R (R Z6947 u24 24) u70 70) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3365⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z3645,(R (R (R Z87 u68 68) u70 70) u82 82),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1064,Z4902,Z1064,Z1064⟩,⟨Z2148,(R (R Z6076 u70 70) u104 104),Z2148,Z2148⟩,⟨Z2961,(R (R Z7276 u82 82) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3813,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1382,(R (R Z5227 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2364,(R (R Z6372 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3124,(R (R Z7518 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z669,Z4290,Z669,Z669⟩,⟨(R Z1549 u90 90),(R Z5412 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2610 49),(R (R (R Z6714 u68 68) u70 70) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3248 127),(R (R Z7826 u104 104) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z811,Z4763,Z811,Z811⟩,⟨(R u102 Z1899 102),(R Z5739 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2787 102),(R (R Z7027 u70 70) u108 108),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3418⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3696,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1095,(R (R Z5107 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2197,Z6140,Z2197,Z2197⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7316 u24 24) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3864,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1430 76),Z5266,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6395 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3175,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z710,(R (R Z4402 u26 26) u90 90),Z710,Z710⟩,⟨(R Z1631 u24 24),(R (R Z5530 u26 26) u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2672 u36 36),(R Z6776 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,(R u63 Z3265 63)⟩,⟨⟨Z924,Z4783,Z924,Z924⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),Z5835,(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,⟨(R u63 Z2811 63),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3501⟩⟩,⟨⟨⟨Z259,Z3727,Z259,Z259⟩,⟨(R Z1153 u24 24),Z5171,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2263 u36 36),(R (R Z6208 u82 82) u104 104),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3056 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z3919 u26 26) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1482,(R Z5307 u112 112),Z1482,Z1482⟩,⟨(R u113 Z2530 113),Z6580,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3203,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z737 15),Z4482,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,(R (R (R (R Z5568 u26 26) u90 90) u106 106) u112 112),Z1712,Z1712⟩,⟨(R u100 Z2692 100),(R Z6878 u68 68),(R u100 Z2692 100),(R u100 Z2692 100)⟩,(R Z3316 u112 112)⟩,⟨⟨Z973,(R (R (R Z4819 u26 26) u90 90) u106 106),Z973,Z973⟩,⟨Z2050,(R Z5870 u112 112),Z2050,Z2050⟩,⟨Z2862,(R Z7185 u82 82),Z2862,Z2862⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z984,(R (R Z4824 u26 26) u90 90),Z984,Z984⟩,⟨Z2084,(R (R Z5963 u68 68) u82 82),Z2084,Z2084⟩,⟨(R Z2883 u24 24),(R Z7198 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z271 u38 38),Z3738,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1174,(R Z5176 u106 106),Z1174,Z1174⟩,⟨Z2295,(R Z6232 u82 82),Z2295,Z2295⟩,⟨Z3068,(R Z7437 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z3995 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1496,(R (R Z5313 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u113 Z2537 113),(R Z6604 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3212,(R (R Z7562 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z743 79),Z4522,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1737 u38 38),(R (R Z5574 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6900 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R (R Z4885 u106 106) u112 112),Z1025,Z1025⟩,⟨Z2137,(R Z6016 u68 68),Z2137,Z2137⟩,⟨(R u49 Z2930 49),(R Z7234 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z349,Z3773,Z349,Z349⟩,⟨(R Z1286 u90 90),Z5203,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2345,(R (R Z6350 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3106,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z631 15),Z4186,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1529,Z5365,Z1529,Z1529⟩,⟨(R u113 Z2570 113),Z6668,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3228,(R Z7724 u108 108),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z761 15),Z4698,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),(R Z5648 u112 112),(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨Z2757,(R (R (R (R Z6954 u24 24) u70 70) u88 88) u108 108),Z2757,Z2757⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1074,(R Z5066 u106 106),Z1074,Z1074⟩,⟨Z2153,(R Z6087 u70 70),Z2153,Z2153⟩,⟨Z2982,(R (R Z7286 u82 82) u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u1 Z420 1),Z3829,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1393,(R (R Z5233 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u102 Z2382 102),(R (R Z6378 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3138 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z690,Z4308,Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5429 u26 26) u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2624 113),(R (R Z6748 u68 68) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3253 127),(R Z7844 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4770 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1907 102),(R Z5817 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2792,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2792,Z2792⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3706,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1111,(R (R Z5114 u26 26) u90 90),Z1111,Z1111⟩,⟨Z2229,Z6159,Z2229,Z2229⟩,⟨(R u63 Z3023 63),Z7342,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z481 u12 12),Z3875,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1442 u90 90),(R Z5292 u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2509 49),Z6412,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3189,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4413 u26 26) u90 90),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1655,(R (R Z5537 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u100 Z2681 100),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,(R u63 Z3270 63)⟩,⟨⟨Z951,Z4793,Z951,Z951⟩,⟨Z2015,(R Z5844 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2834 127),(R (R Z7093 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z991 u24 24),Z4836,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2104,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2104,Z2104⟩,⟨Z2896,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z308 15),Z3745,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),Z5186,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2304,(R Z6268 u104 104),Z2304,Z2304⟩,⟨Z3083,(R Z7481 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z594 76),(R Z4022 u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1502,(R (R Z5329 u26 26) u90 90),Z1502,Z1502⟩,⟨(R u49 Z2542 49),Z6615,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3216,(R (R Z7566 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z747 79),Z4542,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),(R (R Z5578 u26 26) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1048,(R Z4890 u112 112),Z1048,Z1048⟩,⟨Z2141,(R (R Z6036 u70 70) u82 82),Z2141,Z2141⟩,⟨(R u113 Z2946 113),(R Z7242 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3792,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1361,Z5207,Z1361,Z1361⟩,⟨Z2351,(R (R Z6358 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3115,(R (R Z7511 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z647 79),(R Z4238 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,(R Z5390 u106 106),Z1536,Z1536⟩,⟨Z2594,(R Z6679 u108 108),Z2594,Z2594⟩,⟨(R u63 Z3234 63),Z7731,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4718 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1871,(R Z5728 u112 112),Z1871,Z1871⟩,⟨(R Z2776 u38 38),(R (R (R Z6958 u24 24) u70 70) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3680,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1082,Z5071,Z1082,Z1082⟩,⟨Z2157,(R (R Z6114 u24 24) u88 88),Z2157,Z2157⟩,⟨(R Z2990 u26 26),(R (R Z7307 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z3847,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z5244,Z1403,Z1403⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6386 u24 24) u88 88),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3153 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,(R (R Z4374 u26 26) u90 90),Z694,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5518 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3257 127),Z7852,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4776,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1956 102),(R Z5821 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2796 102),(R (R Z7048 u82 82) u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3713,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1126 u70 70) u88 88),Z5143,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R Z2238 u108 108),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3031 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3880,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1465,(R Z5296 u106 106),Z1465,Z1465⟩,⟨(R u49 Z2515 49),Z6548,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3196,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4418 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5541 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2685 100),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,(R u63 Z3274 63)⟩,⟨⟨Z964,Z4797,Z964,Z964⟩,⟨(R Z2025 u104 104),(R (R Z5848 u106 106) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R Z7158 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z996 u24 24),Z4856,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2122,(R Z5999 u68 68),Z2122,Z2122⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7209 u24 24) u82 82) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3759,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1259 u26 26),Z5193,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2319,Z6288,Z2319,Z2319⟩,⟨Z3091,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4046,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1509,(R (R Z5335 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u49 Z2546 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3220,Z7642,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z751 79),Z4630,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1797 100),(R (R (R Z5582 u26 26) u90 90) u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),(R (R Z6941 u70 70) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1057,(R Z4899 u112 112),Z1057,Z1057⟩,⟨Z2145,(R (R (R Z6048 u24 24) u70 70) u88 88),Z2145,Z2145⟩,⟨(R u113 Z2955 113),(R Z7247 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),Z3800,(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1371,(R (R Z5222 u26 26) u90 90),Z1371,Z1371⟩,⟨Z2358,(R (R Z6364 u24 24) u88 88),Z2358,Z2358⟩,⟨(R Z3121 u108 108),(R (R (R Z7515 u24 24) u88 88) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4266,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1546,(R Z5400 u106 106),Z1546,Z1546⟩,⟨(R u49 Z2598 49),Z6700,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3242 63),Z7814,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4757,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1893 u38 38),(R Z5733 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R Z6988 u70 70),Z2781,Z2781⟩,Z3412⟩⟩,⟨⟨⟨Z147,Z3690,Z147,Z147⟩,⟨Z1086,Z5083,Z1086,Z1086⟩,⟨Z2189,Z6132,Z2189,Z2189⟩,⟨(R Z3012 u106 106),(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1426 76),(R Z5261 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6391 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z703,(R (R (R Z4394 u26 26) u90 90) u106 106),Z703,Z703⟩,⟨(R Z1628 u24 24),(R (R Z5526 u26 26) u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2665,(R Z6767 u68 68),Z2665,Z2665⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z889 u26 26),(R Z4780 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),Z5831,(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,⟨Z2801,(R (R Z7083 u24 24) u88 88),Z2801,Z2801⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3722,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1142,Z5167,Z1142,Z1142⟩,⟨Z2245,(R Z6196 u82 82),Z2245,Z2245⟩,⟨(R u127 Z3049 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z512,Z3885,Z512,Z512⟩,⟨Z1479,Z5300,Z1479,Z1479⟩,⟨(R u113 Z2526 113),Z6565,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3200,(R (R Z7554 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z732 15),Z4446,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5564 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2689 100),(R Z6835 u68 68),(R u100 Z2689 100),(R u100 Z2689 100)⟩,(R u127 Z3295 127)⟩,⟨⟨Z969,(R (R Z4814 u26 26) u90 90),Z969,Z969⟩,⟨Z2038,(R Z5863 u112 112),Z2038,Z2038⟩,⟨(R u127 Z2852 127),(R Z7176 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4881,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R Z2131 u106 106),(R Z6008 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2914 49),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3763,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1280,Z5197,Z1280,Z1280⟩,⟨Z2330,Z6312,Z2330,Z2330⟩,⟨Z3096,(R (R Z7502 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,⟨Z1516,(R (R Z5339 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u49 Z2550 49),(R Z6655 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3224,Z7687,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4658 u106 106) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,(R (R Z5586 u26 26) u90 90),Z1817,Z1817⟩,⟨(R u113 Z2745 113),(R (R (R Z6948 u24 24) u70 70) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3372⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z1069,Z5057,Z1069,Z1069⟩,⟨Z2149,(R Z6079 u70 70),Z2149,Z2149⟩,⟨Z2965,(R Z7282 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),Z3816,(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104),(R (R (R (R Z405 u68 68) u70 70) u88 88) u104 104)⟩,⟨Z1388,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1388,Z1388⟩,⟨Z2367,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2367,Z2367⟩,⟨(R u63 Z3127 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,Z4294,Z671,Z671⟩,⟨(R Z1551 u90 90),(R Z5413 u112 112),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2619,(R (R (R (R Z6717 u24 24) u68 68) u70 70) u88 88),Z2619,Z2619⟩,⟨(R u127 Z3249 127),(R Z7833 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4764 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1900 102),(R Z5743 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2788,(R (R Z7028 u70 70) u108 108),Z2788,Z2788⟩,Z3420⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3697,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1096,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1096,Z1096⟩,⟨Z2198,(R Z6144 u104 104),Z2198,Z2198⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7317 u24 24) u88 88),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨(R u76 Z1437 76),Z5267,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2465,(R (R Z6396 u24 24) u88 88),Z2465,Z2465⟩,⟨Z3177,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z716,(R (R (R Z4406 u26 26) u90 90) u112 112),Z716,Z716⟩,⟨Z1644,(R (R Z5531 u26 26) u90 90),Z1644,Z1644⟩,⟨(R Z2673 u36 36),(R (R (R Z6779 u24 24) u68 68) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,(R u63 Z3266 63)⟩,⟨⟨Z941,(R (R Z4785 u26 26) u90 90),Z941,Z941⟩,⟨Z1977,Z5836,Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R (R Z7089 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3505⟩⟩,⟨⟨⟨Z261,Z3729,Z261,Z261⟩,⟨(R Z1154 u24 24),(R Z5172 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6212 u82 82),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3057 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3978,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1490,(R Z5308 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z6584 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3208,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z738 15),(R Z4486 u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5569 u26 26) u90 90) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2693 100),(R Z6880 u68 68),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3317⟩,⟨⟨Z974,(R (R Z4820 u26 26) u90 90),Z974,Z974⟩,⟨(R (R Z2051 u36 36) u38 38),Z5872,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2865,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2865,Z2865⟩,Z3553⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30195 ok30195)
