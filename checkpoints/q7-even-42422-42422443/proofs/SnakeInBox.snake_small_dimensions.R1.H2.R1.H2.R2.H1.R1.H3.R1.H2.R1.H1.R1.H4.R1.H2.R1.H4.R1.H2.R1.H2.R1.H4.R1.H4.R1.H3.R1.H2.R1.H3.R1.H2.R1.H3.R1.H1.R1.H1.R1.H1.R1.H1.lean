import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s13299 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 1581217) (lf 8121147479) (lf 136354475212896)) (node (lf 1204243) (lf 131955221430416) (lf 974959) (lf 122608701177924)) (node (lf 1319063) (lf 106390194929471084095537184) (lf 3522881) (lf 828755799051681800)) (node (lf 131954281660560) (lf 15906726059) (lf 117658213859356) (lf 93469494968362))) (node (node (lf 13221568645) (lf 117661570228358) (lf 13872528070710259515480) (lf 123159664394326)) (node (lf 237589) (lf 103367511432038939215151126) (lf 8658067569) (lf 1004411579695415334)) (node (lf 6509830161) (lf 7315726437) (lf 3227987) (lf 107763145932812)) (node (lf 135802102669463) (lf 1135039063399416012) (lf 131953073193006) (lf 111061681012810))) (node (node (lf 13356032135) (lf 59928551710789) (lf 141303956054201) (lf 105014367420424)) (node (lf 5972959241) (lf 136354476007638) (lf 17248821441) (lf 1004413780866187334)) (node (lf 126456052433063) (lf 7449944167) (lf 3441009) (lf 909834881834975244)) (node (lf 12550824091) (lf 1657395039200723048) (lf 112163071557696) (lf 1098979475557613610))) (node (node (lf 5167521805) (lf 100949364644899552838074382) (lf 2072701) (lf 1004400583371014164)) (node (lf 1286173) (lf 68725718605853) (lf 3490077) (lf 1099000919121363032)) (node (lf 11142328850567594819598) (lf 136905372803303) (lf 3441023) (lf 90169886343188)) (node (lf 16912957596) (lf 16443662515) (lf 123159127523406) (lf 8707773037675025088580)))) (node (node (node (lf 1138823) (lf 178127595151364) (lf 16712130791) (lf 138555109113976)) (node (lf 5570256915) (lf 50033618214931) (lf 2105583) (lf 122609103831114)) (node (lf 1269903) (lf 15101272225) (lf 3260741) (lf 972878683709308936)) (node (lf 63225610002451) (lf 16846250155) (lf 136349911810076) (lf 909824992270172210))) (node (node (lf 882795696851320965) (lf 1663051) (lf 136905775554793) (lf 136354072559706)) (node (lf 1237015) (lf 135804250415303) (lf 8658034785) (lf 1099000915765919782)) (node (lf 12953329809) (lf 15906709733) (lf 3375457) (lf 127554355527692)) (node (lf 9076653869361651925142) (lf 7449731119) (lf 7527109351664846848054) (lf 127554355527772))) (node (node (lf 9664798854) (lf 59928551710733) (lf 9445854497302812229816) (lf 122605478772748)) (node (lf 1261056276323024904) (lf 1794139) (lf 3318163) (lf 1004418179181199434)) (node (lf 7046750217) (lf 16040927463) (lf 3539313) (lf 1062957271447273484)) (node (lf 16845856923) (lf 16175177961) (lf 136352327729216) (lf 107764488306756))) (node (node (lf 5301985295) (lf 8781650092016033906830) (lf 14020102025499227619436) (lf 1004418175557320724)) (node (lf 10478164980977407000588) (lf 68725718491165) (lf 3440941) (lf 101164196659208)) (node (lf 11745419407) (lf 136355080093924) (lf 85771570872336) (lf 828755799856988180)) (node (lf 516151) (lf 16846315699) (lf 1753174) (lf 1062960569982353482)))) (node (node (node (lf 1089541) (lf 13691822212) (lf 16577880247) (lf 123158993305676)) (node (lf 12013707411) (lf 133055538446547) (lf 2056431) (lf 14966620252)) (node (lf 1826967) (lf 1594336947366314084) (lf 3162443) (lf 882780299929878536)) (node (lf 133053122240658) (lf 8389533805) (lf 119857237147676) (lf 108864000524358))) (node (node (lf 4764917767) (lf 12175328519691929477130) (lf 136905775325369) (lf 138553498501216)) (node (lf 12282159251) (lf 9076798002144061472918) (lf 8657838145) (lf 122607492628530)) (node (lf 1867941) (lf 16443613413) (lf 3490145) (lf 101167015542796)) (node (lf 12886417590) (lf 16040943791) (lf 119858981978166) (lf 1099005863434027112))) (node (node (lf 5033517067) (lf 59929625468941) (lf 8389615675) (lf 122608700391436)) (node (lf 10537361555) (lf 138003407790235) (lf 3440913) (lf 1099000918181838922)) (node (lf 128654538793098) (lf 16040911047) (lf 3424633) (lf 1062960569982205964)) (node (lf 12953542813) (lf 1990771) (lf 1671244) (lf 1044953873154637912))) (node (node (lf 1187857) (lf 16175079631) (lf 17249050869) (lf 1099000914557960212)) (node (lf 87971467575444) (lf 778327) (lf 3359031) (lf 738671711876186120)) (node (lf 12953444497) (lf 7315742795) (lf 1179664) (lf 801732004143317030)) (node (lf 1564855) (lf 13724936103172250681444) (lf 2031736) (lf 1564855)))) (node (node (node (lf 4630618117) (lf 1630279) (lf 2039929) (lf 119860592590926)) (node (lf 12013756563) (lf 1089990970954113170) (lf 2023647) (lf 134155385208948)) (node (lf 270353) (lf 1925351) (lf 3457359) (lf 101165002031116)) (node (lf 20670480404) (lf 139104396091597) (lf 112161863598126) (lf 12349374556))) (node (node (lf 13355786375) (lf 1053962173263995018) (lf 136905641238745) (lf 9298276029010826690656)) (node (lf 14429905047) (lf 8120901719) (lf 17249018097) (lf 1004421477313478724)) (node (lf 3691372583) (lf 16443547813) (lf 3342691) (lf 12348784652)) (node (lf 16644571321) (lf 1974385) (lf 131953878499386) (lf 1062950678270148646))) (node (node (lf 13624369291) (lf 129756131049668) (lf 16980599003) (lf 129757338238988)) (node (lf 12550627475) (lf 53332555817037) (lf 3473689) (lf 1099000918718709842)) (node (lf 20133543948) (lf 15503777959) (lf 3416479) (lf 129749620588556)) (node (lf 12886425756) (lf 7718199347) (lf 131955086458956) (lf 1099005864776204392))) (node (node (lf 1224996691971768328) (lf 15101173905) (lf 1056887) (lf 105015307173938)) (node (lf 221207) (lf 1827031) (lf 3375425) (lf 101166076723208)) (node (lf 12886327440) (lf 7181262891) (lf 100066027552796) (lf 1098969579550310438)) (node (lf 175930450911294) (lf 136355885498596) (lf 123159932829786) (lf 175930450911294))))) (node (node (node (node (lf 1106053) (lf 2105537) (lf 8121147447) (lf 138553498501216)) (node (lf 3422724115) (lf 131956429406352) (lf 115457138689183988937637950) (lf 108864470286406)) (node (lf 1564833) (lf 12987084341976450695200) (lf 3547567) (lf 828760197098258440)) (node (lf 16107700368) (lf 16040943819) (lf 119857237147676) (lf 1044928583045021738))) (node (node (lf 11074183301) (lf 126457663250566) (lf 13872496543863466164312) (lf 136353804124246)) (node (lf 10470203538) (lf 103367511432038939215052822) (lf 8658067553) (lf 1004413778718703654)) (node (lf 6510092321) (lf 7852597349) (lf 3424599) (lf 115459727441932)) (node (lf 100617327796375) (lf 1135039063399366860) (lf 136351119769646) (lf 1062960573740580938))) (node (node (lf 139273) (lf 42336231399437) (lf 136904835801273) (lf 1004393985495842824)) (node (lf 1261025489326342152) (lf 16644776150) (lf 3162371) (lf 1004421477447696454)) (node (lf 126455515504774) (lf 7986815079) (lf 3457393) (lf 972885277557686284)) (node (lf 16845856947) (lf 1657395039200706664) (lf 1572928) (lf 1044936280565940274))) (node (node (lf 5167620109) (lf 13893198023) (lf 68727732084829) (lf 1004410478975811604)) (node (lf 51129237020685) (lf 68725987057741) (lf 3490079) (lf 129757338239068)) (node (lf 11745452199) (lf 136905372803301) (lf 3473791) (lf 1044925283436396564)) (node (lf 16913006748) (lf 16577880275) (lf 131955220676686) (lf 8707836088069808390212)))) (node (node (node (lf 1204359) (lf 1459221259950268420) (lf 16712130775) (lf 113263388508236)) (node (lf 5570453523) (lf 1522279352254513235) (lf 2105567) (lf 122609640702034)) (node (lf 1564827) (lf 1153045214564909216) (lf 3342661) (lf 1044936277747367944)) (node (lf 63225878437907) (lf 15772246187) (lf 138548935098396) (lf 1044932981091532850))) (node (node (lf 1105927) (lf 50033081294923) (lf 136905775554777) (lf 138553095848026)) (node (lf 450583) (lf 135804250415255) (lf 8658034753) (lf 122606955757610)) (node (lf 15100813457) (lf 16443580645) (lf 3408225) (lf 129753378816012)) (node (lf 9076653869361651826838) (lf 16175194347) (lf 112162400469046) (lf 129753378816092))) (node (node (lf 9664798852) (lf 59929625468997) (lf 9187586568371679461560) (lf 12819136524)) (node (lf 1261056276323008520) (lf 51133398278219) (lf 3326211) (lf 1004421477716131914)) (node (lf 3959808043) (lf 16577798375) (lf 3178869) (lf 1098986069003108364)) (node (lf 102816351084699) (lf 1974509) (lf 119859653066816) (lf 1062957276547874884))) (node (node (lf 11745239183) (lf 15101190349) (lf 14020102025499227553884) (lf 1004421474092253204)) (node (lf 10478164982626875768844) (lf 12839492372788972978204) (lf 3506477) (lf 882780298318807048)) (node (lf 16040452263) (lf 136355549880550) (lf 85771570872336) (lf 1044936278552674324)) (node (lf 516143) (lf 16309182643) (lf 1785946) (lf 516143)))) (node (node (node (lf 872488965) (lf 125358017388676) (lf 16577781975) (lf 136353133035596)) (node (lf 14161191059) (lf 119861130453138) (lf 2056415) (lf 127556167958632)) (node (lf 8191210140627507527822) (lf 1892581) (lf 3244363) (lf 8707745983091911983112)) (node (lf 133053390676114) (lf 7584194637) (lf 123155772080156) (lf 111063023779914))) (node (node (lf 9597689991) (lf 1053962173398221003) (lf 141303956283625) (lf 138554572243056)) (node (lf 14429642899) (lf 9076798001593970114710) (lf 17249050873) (lf 122608835559494)) (node (lf 15302172804) (lf 15906676933) (lf 3514795) (lf 107764488110092)) (node (lf 136352328261814) (lf 16040911023) (lf 112162668904506) (lf 1099008062457282668))) (node (node (lf 11476787339) (lf 13758980293) (lf 8255135803) (lf 122608834625548)) (node (lf 10537361547) (lf 1126021967331868874) (lf 3457297) (lf 1004421478253002834)) (node (lf 128655344099466) (lf 16040911015) (lf 3449251) (lf 1098989367538040844)) (node (lf 16980123835) (lf 7852679251) (lf 117661435084876) (lf 1062968271664152664))) (node (node (lf 1224988445433233416) (lf 15101190289) (lf 17249050861) (lf 122606687911974)) (node (lf 270363) (lf 778319) (lf 3424567) (lf 828743704423596040)) (node (lf 16174817455) (lf 7315742763) (lf 123154966773776) (lf 101166211170342)) (node (lf 1564847) (lf 139104933028083) (lf 2064508) (lf 1564847)))) (node (node (node (lf 4630683653) (lf 47834057990151) (lf 66528440393833) (lf 123159127523406)) (node (lf 14161240211) (lf 48934106587207) (lf 2023615) (lf 1004400584578973734)) (node (lf 532513) (lf 1990887) (lf 3490127) (lf 91270471270412)) (node (lf 11437512784544503480342) (lf 139104127590605) (lf 113261375242286) (lf 127555698196584))) (node (node (lf 11208351879) (lf 1053962173398212746) (lf 136905641238713) (lf 122605479125012)) (node (lf 963870385950048390) (lf 8120967257) (lf 17249018081) (lf 122608700588100)) (node (lf 100617059360903) (lf 15369543845) (lf 3211625) (lf 127555697704972)) (node (lf 11585104751532957909018) (lf 13577380161132323242088) (lf 136351925076026) (lf 828760199379959850))) (node (node (lf 13624500363) (lf 1695823) (lf 16980598971) (lf 122606553563156)) (node (lf 14698111115) (lf 68725987057755) (lf 3490073) (lf 122610042765400)) (node (lf 1433647) (lf 1908841) (lf 3506557) (lf 134148203970572)) (node (lf 16913006778) (lf 16577896691) (lf 136353133035596) (lf 1099008063799459948))) (node (node (lf 1187983) (lf 16174915729) (lf 1056879) (lf 122607493218354)) (node (lf 221199) (lf 1827023) (lf 3440961) (lf 90169081036808)) (node (lf 16107700398) (lf 16040960235) (lf 112160655638556) (lf 101166479605802)) (node (lf 1441222253865320480) (lf 138554908754148) (lf 131956025983066) (lf 1441222253865320480))))) (node (node (node (node (lf 1138821) (lf 1613893) (lf 7986667575) (lf 136355548954736)) (node (lf 5570207763) (lf 131956429389968) (lf 2105595) (lf 122608835395654)) (node (lf 1826977) (lf 12987084341976450662432) (lf 3178821) (lf 882806691161735176)) (node (lf 1466419) (lf 16040943787) (lf 123155772080156) (lf 101167016476722))) (node (node (lf 13221666949) (lf 126458200121478) (lf 13872528070710259417176) (lf 123159932829786)) (node (lf 10000416900) (lf 135804250415315) (lf 8658067521) (lf 1004421475300212774)) (node (lf 10805813393) (lf 7047258181) (lf 3490135) (lf 118758262374412)) (node (lf 135801968418983) (lf 7584211023) (lf 138550143057966) (lf 1062964971787092050))) (node (node (lf 79174032212100) (lf 59929625469003) (lf 9445854497302812360920) (lf 1004411577682149384)) (node (lf 1261056276323024916) (lf 136354476007638) (lf 3187075) (lf 122608834805830)) (node (lf 126456052375686) (lf 7047274567) (lf 3482023) (lf 107758314094604)) (node (lf 12550758555) (lf 16175194345) (lf 117660629778496) (lf 1062950679075455026))) (node (node (lf 81000833945388945089052676) (lf 16040714443) (lf 70926889558109) (lf 1004411578487455764)) (node (lf 10477894764999764770828) (lf 53332555702301) (lf 3375405) (lf 134155384815708)) (node (lf 11745452175) (lf 1117024664621465828) (lf 3506559) (lf 1062939681945911316)) (node (lf 532543) (lf 16577880243) (lf 136353267253326) (lf 1062957271447470148)))) (node (node (node (lf 1204363) (lf 125907840311429) (lf 16712130743) (lf 117661435084876)) (node (lf 10134659219) (lf 1522279352254488594) (lf 2105535) (lf 122610043355224)) (node (lf 1826971) (lf 942183) (lf 3162439) (lf 1062950676256882696)) (node (lf 102266796662930) (lf 1941613) (lf 112160655638556) (lf 1062947379601047602))) (node (node (lf 2617319431) (lf 58829979639883) (lf 136905775554745) (lf 131956428636256)) (node (lf 712727) (lf 9076798002144061571270) (lf 8657969249) (lf 1004411580500721714)) (node (lf 15101075617) (lf 15638241477) (lf 3440993) (lf 134151425392652)) (node (lf 9076653868811560468630) (lf 16175194343) (lf 123157516910646) (lf 134151425392732))) (node (node (lf 2885787659) (lf 51132458639373) (lf 9445854497302006923448) (lf 14966620172)) (node (lf 1269787) (lf 67626206978123) (lf 3326221) (lf 122609103241290)) (node (lf 102266259726474) (lf 15638257863) (lf 3277173) (lf 972888576092618764)) (node (lf 138001260044443) (lf 1974505) (lf 123158187999296) (lf 111063023190090))) (node (node (lf 13892968591) (lf 16174932173) (lf 16980599029) (lf 122605479362580)) (node (lf 10537361557) (lf 1826911) (lf 3359023) (lf 74772964802568)) (node (lf 16040452239) (lf 136355549880548) (lf 100065222246416) (lf 1062950677062189076)) (node (lf 1581247) (lf 2007157) (lf 1835104) (lf 1581247)))) (node (node (node (lf 4630585349) (lf 15302434948) (lf 16577781943) (lf 138552156323916)) (node (lf 12013723795) (lf 133055269986450) (lf 2056383) (lf 129755191214188)) (node (lf 270365) (lf 1925349) (lf 3260747) (lf 1062924286098636808)) (node (lf 1089973376620322962) (lf 8389501005) (lf 136349911810076) (lf 115461070291026))) (node (node (lf 10134560903) (lf 981897982156300426) (lf 141303956283609) (lf 138555109113976)) (node (lf 12282159239) (lf 1777753) (lf 17249050865) (lf 1004413780731969604)) (node (lf 15302172804) (lf 15906676901) (lf 3162467) (lf 111063023042572)) (node (lf 136352328261814) (lf 16040714415) (lf 1523770) (lf 828755801064947750))) (node (node (lf 13624270987) (lf 15906480331) (lf 16980599027) (lf 122609103093772)) (node (lf 12550643867) (lf 1126021967331868826) (lf 3490065) (lf 122609640112210)) (node (lf 1053944579064422538) (lf 16577781959) (lf 3187075) (lf 1098993765584617484)) (node (lf 16980074653) (lf 7852679219) (lf 119860458373196) (lf 129754720993372))) (node (node (lf 1224996691971784716) (lf 16174932113) (lf 16980549869) (lf 105014770303018)) (node (lf 270359) (lf 1843423) (lf 3359035) (lf 765702105733611528)) (node (lf 16174669969) (lf 7449960523) (lf 136349106503696) (lf 91270471712806)) (node (lf 1581121) (lf 139104933028069) (lf 123159664394326) (lf 1581121)))) (node (node (node (lf 10000343173) (lf 1468229558850871302) (lf 70926621122665) (lf 8265105228598277226574)) (node (lf 14161436819) (lf 65426915254355) (lf 9445859000902036996286) (lf 105015709843494)) (node (lf 794657) (lf 1990891) (lf 3162451) (lf 97867541135372)) (node (lf 101717107957927) (lf 1135039063399416036) (lf 1425454) (lf 129754721452140))) (node (node (lf 11208417415) (lf 1679437) (lf 136905641107641) (lf 122607492390962)) (node (lf 5972877321) (lf 136904298930391) (lf 17249018049) (lf 1062972120760156228)) (node (lf 127005875364007) (lf 9003074085041038983332) (lf 3285391) (lf 129754720993292)) (node (lf 11585104751532957843482) (lf 1657386792662171752) (lf 119859250413626) (lf 972878685991010346))) (node (node (lf 1946296333) (lf 12322920488879339945998) (lf 16846119099) (lf 1004393986301149204)) (node (lf 14698373275) (lf 53332555816989) (lf 3391773) (lf 1044957723592818776)) (node (lf 11142328850567594852390) (lf 8121098345) (lf 3359103) (lf 747687708029403156)) (node (lf 138551351525532) (lf 16846332147) (lf 138552156323916) (lf 7969903274725300846660))) (node (node (lf 1187977) (lf 16175079569) (lf 1007735) (lf 12819300516)) (node (lf 188431) (lf 1843297) (lf 3473729) (lf 1062939681140604936)) (node (lf 16107552912) (lf 16846266603) (lf 113260167282716) (lf 945849391242690602)) (node (lf 1441222253865320480) (lf 138555110105316) (lf 136354072559706) (lf 1441222253865320480))))) (node (node (node (node (lf 1204357) (lf 1459221259950268420) (lf 16712130803) (lf 138554572243056)) (node (lf 5570224147) (lf 1728595) (lf 2105591) (lf 111063493541962)) (node (lf 1269911) (lf 17248821465) (lf 3195205) (lf 891813890416492552)) (node (lf 3959873587) (lf 16846250187) (lf 131951865233436) (lf 891810593760657458))) (node (node (lf 13221798021) (lf 1035945575865442438) (lf 13872528070710125199448) (lf 131956025983066)) (node (lf 10470203524) (lf 119311441748119) (lf 8658034801) (lf 122606687322150)) (node (lf 15100813469) (lf 7852564549) (lf 3277149) (lf 11006607372)) (node (lf 9076653869361651925158) (lf 7584210991) (lf 9150512897748741242926) (lf 1062968270321975384))) (node (node (lf 79174032212100) (lf 51132458688525) (lf 9445854497302812360888) (lf 122604674056200)) (node (lf 1261056275651919880) (lf 16644833497) (lf 3219847) (lf 1099000917913403462)) (node (lf 1035927981531652230) (lf 7047274535) (lf 3506545) (lf 1044942872669356044)) (node (lf 16845856939) (lf 1974511) (lf 123158187999296) (lf 909834889216999492))) (node (node (lf 5301739535) (lf 13893197967) (lf 68727329366109) (lf 1004413777510744084)) (node (lf 10478164982626875818004) (lf 68725987057693) (lf 3391789) (lf 90169080381448)) (node (lf 16040452267) (lf 131957033582820) (lf 7084252365015470014480) (lf 828753600833699860)) (node (lf 516155) (lf 16846315731) (lf 138552290541646) (lf 8707836091368343273546)))) (node (node (node (lf 80273610948740) (lf 15302492357) (lf 16577880279) (lf 119860458373196)) (node (lf 10403094675) (lf 120410953375891) (lf 2056439) (lf 12819136604)) (node (lf 1237135) (lf 942187) (lf 3211591) (lf 1098979473275912200)) (node (lf 133053390700723) (lf 7584194661) (lf 7896134290838605381660) (lf 107764488896580))) (node (node (lf 4764803079) (lf 12175328513094859710474) (lf 136905775456473) (lf 136354475212896)) (node (lf 5838659603) (lf 9076798002144061571222) (lf 8657969217) (lf 1004418177570586674)) (node (lf 1351812) (lf 15638241445) (lf 3473761) (lf 101166210138124)) (node (lf 136902151184567) (lf 16175194287) (lf 136351656640566) (lf 1062977066414997608))) (node (node (lf 5033271307) (lf 59928551661581) (lf 9445854496202495295672) (lf 122606686879756)) (node (lf 6107389979) (lf 138003407855819) (lf 3408145) (lf 1062972121162809418)) (node (lf 128655344124075) (lf 15638257831) (lf 3252619) (lf 111056849027084)) (node (lf 9224227823600260169882) (lf 2105585) (lf 113263388508236) (lf 1062960575082758218))) (node (node (lf 7600842263877932630150) (lf 13893214353) (lf 16980599021) (lf 1062972117538930708)) (node (lf 10805813397) (lf 794719) (lf 3424565) (lf 1062924286097981448)) (node (lf 8781505959233624260750) (lf 1925227) (lf 112159850332176) (lf 765703207124287526)) (node (lf 1564859) (lf 8389599349) (lf 1966192) (lf 1564859)))) (node (node (node (lf 1409392645) (lf 125358017388676) (lf 16577650871) (lf 117661569302606)) (node (lf 14161207443) (lf 133055538421906) (lf 2023663) (lf 129757338697836)) (node (lf 2214830097) (lf 1990885) (lf 3293515) (lf 90169885753356)) (node (lf 7852154901) (lf 139104127639757) (lf 138548935098396) (lf 118759605174360))) (node (node (lf 11208302727) (lf 1053955576194228362) (lf 141303956283577) (lf 8265123247394833252438)) (node (lf 14429642887) (lf 6510288983) (lf 17249050849) (lf 1004418178778546244)) (node (lf 1368103) (lf 16443547845) (lf 3309923) (lf 118759604551692)) (node (lf 136352328261814) (lf 8855513644349823500462) (lf 123157785346106) (lf 972878685722574886))) (node (node (lf 11476885643) (lf 15906480325) (lf 16980599019) (lf 14966030348)) (node (lf 14698127515) (lf 1126021967331803290) (lf 3424537) (lf 1062972121699680338)) (node (lf 7315218445) (lf 16577781927) (lf 3391869) (lf 1062968266563715084)) (node (lf 16980123805) (lf 7986896947) (lf 123158993305676) (lf 1062977067757174888))) (node (node (lf 1224996691971784712) (lf 16175079629) (lf 1153060609606975724) (lf 122606956347434)) (node (lf 270351) (lf 1827035) (lf 3350935) (lf 801730902752641032)) (node (lf 16174817425) (lf 8255266891) (lf 95667980976156) (lf 1062940782531280934)) (node (lf 175926223028256) (lf 138555110105330) (lf 136353804124246) (lf 175926223028256)))) (node (node (node (lf 11074084997) (lf 126458200178887) (lf 66528306077785) (lf 119861129461846)) (node (lf 1220629) (lf 103367511432038939215151174) (lf 8658067577) (lf 122607895887910)) (node (lf 4362346513) (lf 133056612319460) (lf 3195219) (lf 12349374476)) (node (lf 101717107859607) (lf 1080994218402152652) (lf 123156980039726) (lf 134152767963252))) (node (node (lf 13355901063) (lf 51132458688581) (lf 141303956185305) (lf 122608700391487)) (node (lf 5972860937) (lf 15034163414) (lf 17248952545) (lf 1099000917779185732)) (node (lf 100067236438150) (lf 1892455) (lf 3375473) (lf 134152767569932)) (node (lf 12550824107) (lf 1657395039200723052) (lf 123157785346106) (lf 1044936280029069354))) (node (node (lf 42333143965709) (lf 12322920488879339913230) (lf 9298289549712696230074) (lf 1004396185324437524)) (node (lf 8043618171440365453450) (lf 51133398229021) (lf 3473693) (lf 1062972122102333528)) (node (lf 11142328850567594852366) (lf 13282196226605860044900) (lf 3383707) (lf 101166076821524)) (node (lf 138551351525532) (lf 16443662547) (lf 1687630) (lf 909834883042984004))) (node (node (lf 1319057) (lf 131956429406412) (lf 1007727) (lf 107764958658628)) (node (lf 86441664369572614215221262) (lf 12987084341976450695256) (lf 3506497) (lf 1098968478159634440)) (node (lf 131954281660560) (lf 15906726091) (lf 1277980) (lf 972870989006962730)) (node (lf 1581241) (lf 2023543) (lf 131956428636256) (lf 1581241))))))
set_option maxRecDepth 524288 in
private def p13299 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x20fe19b883e8d3b07c40f681b10d39218e196883e905b0f7c416401f803e0eca01bc1f103e600dc09f486183ce114427144f189e213e21f2c3e907c90976034825c8acb15940fe47e9882a06b2093c12706151206296852f0aa2150c21284810775100e1d283be815702ac201819a8fcf1f5c20f87da8e8b1d142fa47e386ba154a3efc0b9056517de15b82bb0bed026e3a082ef0fbe093c3f440978136025c08947578fce1d5c12187e290bf0b942cb48498952047415d884890bb07bc06a811281df03bc046436d870205421b5c36b06260db226fc4df01c9061e1c48152819f061c067485b81720ac2427c84f018501162638506806700cc02248598042084242bc4d709f607f242ac315063a0fe2429c339026104e60978131000a0c540a840d1874e04e427683be801f0344069800e8eb30f7c3ac48518226068c0b74075894a01d2207c40f093908ae115825d875209721f2c3e50939057e1d4815e8a6b13fc29883048a470e040a74075823e018403a42a38a6a148c1514533824614ca2aac555077d212618288490191213e26b84d089b707f426d80c884bf01a412f407583fa159403a48198666083a3f2c0ad019111ee19a813085af035c16b422586b2089207dc45106060e9c0a5853f100e13d407d815e8787037422e82d6877b0f0c23d83bc8ea312bc0fe456589aa13fa2b1c01f026914ce25885328ac30e8c03b455f8a860f022aec45905ad156628085488aaf018c1c981588aab153c18244db89b613fa07dc0fb0379154e1d283c083d307a42a7c5310a8d153603e80488a8b0ea40b044df80f20e8c26f4301860211ae235853d0a5514ce0fe84ff0a6207a201ac04300ba01e2019c033006a044a1b2c32906c9146e03380768a0702741f581928607128440c42ef84921f920fdc4570ea107960f281fa82bf07ac0af41e985de0c0a0cdc1e9033505860f5816082bb07ac0ae41f983ca07e20fbc1e503ed0976179825c8a03140c28040ff8a6603fa270c53309c113de299851a89ab14cc26a44db8a66136a000c4f70001133627b84cc8a8715142a145198a8a1462277c55309dd148e2a985228a7b15642ab44e78ab2139a271c55f09c513d62af84f489e3157c27845398a7a1532293c53d0a4d144e2a785128623155418842f18aaa0bc228ec5550a39120e2b184828a6f159424145358ac2120a271c55d09050c4629a8310899714e418844c38a6e0c4207fc4e301fd0006265800085e3130c00041bb83ce06ea0dec1e703790a7e178829e85430bc415042a385e20a8a130c2f304c1097e179825e86030bbc18042ff85de0bfa06dc2f701b5029e17b80a68fd712c43f5480f87d6203a067c1e7019d008e011812e909b0094108416f83e605ba169c2f705a5069e0f881a6835707c40d541ad83e206b20e7c1ef039d0ace17c82b285630be415842af85f20aba0d4c1f103510ab617c82ac86170bd418542d585ee0b5216bc2f705ad212e19c88108fef07c43fb48498a5a135e2a984d6908f1cbc3dc81570f691496299852489e7154c2794133827e05040018313026521160b2884380a60542420c357069e111a06dc0db014d089e0208359044d0da61948368860b0bbc182483f8042085241ec3ad07560c7a2a8c5530aa120ee00e80449073058c0a74837866a04d241ac33b104120ce243848f08ed20c60218574905f009c10b482d81260a5a415c00b008920a617c82f50581209e17b82f905211fd61ab835309391d6604982948ea312d43fa4511869e0502276c51109d91d3e1c5805b02a50ece19c813487630ecc1d8831e8e9315bc02e857a8e8b0ae415b86008e831d043a4874504821d623a4c7410e9e08fc3a4474f848a1d063a8874f04961d02412c7010ed202fc3de4823891e121422647e5848e090c3f243f7887a012c1fb81d70371208601381348ddf092c12686ee903f0c6418d845e903b1254248848f027a06b4087816e9037128c3f54819874e0e441df41fb894a07ea40bc2ef095a0c0a40ac80509661272409c2fb05f2089a408c0230265203e04e82988fd707943f5480d802a081a405c16b0285202606b80d30469201e2af84ec89bb156426e47fd88061ff2402c45708aa0c7a09cc3a702720582298c5330a611ff60f48139074e058407e819a819f114c06781ba8feb0eac24e47d185ee07bc22e849c8427009410947b787b60c7c20483f88e131c243e8832f0f2d1c263cb87fd0e121fd40a487b68feb04bc00183130286058c3fa8736889f116c24e444b889e121c2254803896a11da400c45908ed1fd63fa87bc8fff055c39b47fd8f2e1fee00f812e8ff30d14017821c8fef105c05c81a88feb055c3e983350f2d011e0048005008d1d1e21484330939029e22c82d481470cbc098404b814e001c05140498096000c024443f885e10fc24e408f8716016c11b408d811e0234089426985f60ed413445118abe14fa286c5550a211316262850c8a770d1410e44c7898e14ea287c4c70a1d145e19d82148993132428b47218e8e1c8419687288e8f0cbc19d874689a714bc1d1c54509a50e861d1831507411fce22c80d705a907f60f281fc87fb014c0b2815487ef0ff418b83f68fe302441f081908f8f1f1c3e482430f991f1e123824d0f8d1fbe06980d704711fb63f687cf049e1f1a3f6c24904861f2a3f5c12303f5) (q (ReplayFast.packedGroup 6 0x202015c6dd00320c942af86d10a0e131c24c848b088a0044109802b062e204434c42138dc20bd417c82f701ff1b6416586368117006419282f505ee0c341a383450102157c314862f0a120b6c349408185f20bec35482270d8d004600886d10ca60bdc36c82cb0c5100ae17c82f70cfd004600c832505ea0bdc2af85090a720044314862f05b60b741f886350b2a0f441ea83d303aa02443574011864a0be417b809305320f4418e831707e211842338811064a1a5c33c835e80030094000801100321aec28b869080031b9432986d507a61b7419186cd009e000401582130d76090c17c82f705f61834307860b04160a2411680ff0a0900ae37182490d3a1b9436e848b0932111436d841f0c25000637286530daa0f4c36e830f06461b34027848b05f2126417b80810dc60dc434e84450db6107c311862905120a6c265802b0001020604082570d75020611e86530daa0f4c18783230d9a013c08882f509320bdc10585050a3a0c441b7837904361aac312808b051a1ac40408533037e172c41c818d03fe06aa10dc6530daa0be417d821b045a185a187c2f905f60d1c1a282eb8d4e089c362402b80561b12043c4750739009636e8591004a1e3404386bb0486006419286750daa013c10585050a1a1474175823101160de4358850f0d550bae33a86d504360be42f4421b85120bc401586c505361a7436d402b80560be417d822081ff143411782f1062200ac10d87ac81c314342828206810f1e34249808701c20c9410282470cea1e2430a86d681c319d424982050d6d021e3c68675010e0b2c3c3408987020e72043c25906621e34123804f0cea021c35b83250032157c28285090a1a149c118836f01c20bac2308760810f0964043851f0d01021e17d82f70c320bd4312825906620e343c68247009e0fb417683250032157c282850b0a12143428e84cd0a4e00543ef830f06ee0a34043808901c20bac03284610946019c090846907f6156c1f0863d01fd038617a82f70c4a096407082e708ea165a3fcc2f50bd9185617a82f70c1e184416d84750c29164633a8105021a0bdc336866701e219a416585910cce19b433a86690596124c17a82f7040a1894173862b08ea096419b88210cb51f7e165808a8f13094400c820b0a0a14343c447ad867e204c36240918122064a3c6c84b0d111e261b880150f0f212c345476187960e7236ec2f505f20afc2f485ed056e1b7231bc2b90c6d143e1f080910a1d1c8618a8152807300e4409471d88ce18aa149c2f905ee0a4c4138007062e0852012c337004a0852199c2cb0c61084e19982128e3707fc0f1463185ee17aa2cbc2f505ee165c31582dd0c611bde17b82fb00b60e2c11d46f587c2064a378c2550a211a7617a82f9057d1a5617b82fb046a08cc0028315042d1a4e29c83f08d1f0be417b880e8abf0934105415f80d2057a13fc2f505f609fa2a7c55f03f90f062a783c08d0f07fc0c14683895e07e22afc55f09f919fe04982988cf30ee41ce465385f20bdc329467587be209a329c0930525193e20c82c08c9711ec32645a98ca6089c327451f866a2042288c2f705f612d61bf8232824f12dc093444f85b61642112c04104490cb625c844c85a712d42274015809e091c00a42878dee065c378420d8042083a102c28705a60b2c123860e832b0b2c307418186fe08da013c38b047100860108027004a081419b8333041a0cb40c0418b858e102c15f41818302062c38b81950ec9143e0df8192832b1744128876083170c5c00380050006062c0ca86fd0dce065c37b8193037e098e0ab86f4832b0c5c28885a907a602143208197062a065428f850f0ba209243c4823704c6096c3fc8786832b0a341648239032a1e22320c1970f1916a618981490b521e7429d87768b530c5c18986410b52064a320c317032116a60a481570b5206740a181630ef516a63bb8157037e1dba288c51106e514ee0ce81448a23064438f819d07b3052438d4373832e1c720c5c72d03161eca0cac2490ba1062e2e882510f5906063d787210ba209443d44155882e1f7a045c08b07b20a3209ac4ab03f900de0f981ed03010056165823080271a7401b8015026a1904009864a802b062c00a81350cfe095c0f781f30d3a07c40a08319027e00240aa81350cea192c0ab8694826b04d434e418b90e61a740c581350d25062e34e813503e61a740f88141067e0c9400a823d040e141c26381ed0cfa062c1dc886506bd062e0f981ed02f5005634e85110d3a005409ac1f103e621dc0f881f3027e000c09a4189829e21bc0a6401590e2005434983250cfd0056438869d002a07cc0f683cb02f5051e001800b0149014623a83fa802b07bc0f881f3002a19e4028800b032a0c6c0a0405183e207cc09f40158d26005401b8640802b051c0f781f103e604fc0a0867f0d061a54015800906320cfc00a81550cea0144343823704b614ec26285050d1d01461b981ef03e2090402882070a0a0c44178818b031216a2347c80d04961a3a438c69d03e207cc43888778626050243ac373062121ce288869c90e321c434e4637857618da438c1f103e6085c001813e828f07c40f983590082051a288c1f103e61442437c3190012051a436c33304ae084a435c05106f208c2434c32d041d219e0f781f30a4506d60f881ed087a06d2432c4190369) (ReplayFast.packedGroup 6 0x88a158c4130561061e0e381868a8b0f940c7453587ce0f8c24e44258ea61d6c3a580e10ea90d3e1a7814487bb010c2b743db87ba0f6c24e440980d21512203c409080e0c7a200c11f0a690ae620082b9084914ee25685528a6f047c02185358aca01da293c4b308ed0dce1b987168a4b0d5424e4469862a0c7423444ed839e11643ac847688d3115c2344161874e0efc27681608a430f7c148451d874a131a28bc21b03050d8e1898319073908ce1c3823286c30d8c1b0880488fb099404743a9823211f212fc3a904bd0cf622c82d681e7105c07941eb86b20cf2068c1eb01a114560f988508a1f02e415f43c187820b3216fc2df05ca1892278c50f0f4d0f661ec84f08a0f141c37d44c78236130a1a9c353028107a625681e9077d0f6613183d9098d144e38687b902921f5a1ecc15707b1098e13186e68a1f1dfc0ab872489e313c437e44c383ee156426140db81b606021ecc3d90e51141e3d481490ee913c63bb81490f5d13be37c877302921e6a265c353101508c6282850d046113261948366898f1e0c0a4876e813b0fac04e43c1895a0f0216ec2dd0c1d131625683930aa9118e23185f0898712bc1df415d82960572177c4ad0aa9026e3a0809b05de094412687e08923140c0aa447d823604542b3409d813a0a5a23cc2930bd911a61fc847688cb1ecc320876488c70ae42f4444385ba17aa213c28b0841108e0068192825704ac185441d86261072210c5f70e89107618a83b6870b0e140a8441b80ae044a1f0c385029d0d261a4836681cf0c6c18e83b681cb039c072824704b90dde0d481a7016a050a1bac42708f2108a17fc4a305c60bfa065c06301950dbe1f7836e860b12a418241ad817206b21b8c1af088d0d063b183410f6107061ae81c086df11a423e84208683065c3c5432383a6064a0e0c11d03810b362568304833713cc0cd40cb8142032a0e0c4ad059a0c1207ac099022503763f6873d0e66090439a40d981ba036414b40f3817206aa075c099038103a62218322819703a407980ea818f032c07a80c6867f0e441c985dc867b01040a1433b887a06e2143c2870dfd02ae255811b01550cce06e80d703c107060e08192864710f419e43218952047415d8304833313ec2778198861f1d740cb877085a7048c16940ab815613c40fe430d838a054a169c4b10a6a1faa14cc09705310b36297854307750a8e0048150806b045c01a422d813208b2043c331010d0a860f782d2853f00642af4293857617c2115c06904550a3604f8030839f0bdc3f940d583b6078c06a81ce8517105c42d422186920d2c24e403f807e0882080c107020203c2144c383047508b6086810b044f0f940c9421d872212841df421b825a130418542178912124423b421389661112102c33b105d06560cb867a81ff0004326403985ea0be401c80818bd20adc2f640398d3a214c346401f86620e04043401186b60cfc1a383450426081401c80ff068e0d141098205067e00442b1801f062e02040cb81950436085a109c35b0426004405f803084371a840ce8191001614ea10bc2f905f6085a109c345068e1a7410942178d5a089c34d420585f20bec32282270c8503fe00080fe832b0be417d86b3044e1a7a07fc2f905f616a2008c2f905f60042028c33100a1038611f8194818b0c8443a4031804600c2057c857018900c6324800180021bc401880af00021bdc0ab865e815f00c400086f70046022e0ab8676808b011410340318cde008c34b402b8476009600680050149007600e882b014900561c0815280230d1c1a28673044e1a12000c6dd020a043401280010cda199c0788011002a19c43368663020a043407882b50c62022c19180190abe142429c8505098a18ec17c82ed05ee0b2c1668669101e19841ea802b083610741888375045a14dc29280af053e0a84018821c815f0bd417c82fb0c3a0b742c7408b85f20bec1a383450cba089c332402b87aa0fc4233866f08f6196a00ac6710cda1b7424582f509320bdc3358445083e005431440118ce2004436e40158c5e0b742ca40118646091c17b82930cd20b2c1e980110cca0d1404583710cde095c2ea401185f20bec10f822106260cfc00182170116095c1b8866e800300940008011002a00ac34e824709161264222849309160bd417b86290c2618bc16d863504ae11da015c001004a004400a86530d3a0bd417c82f7005603fc370402b8dba124c24582f7083e1b4c165820504ae11dc38e86de802b1b7436880150be2107c41486ca802b122c24c869d0889004600080250dba0044329802b064a006412680af002a1b2436883d30416141418882f905f60d1c1a286a3044e1b0200ac6dd064a194c10d824d0032038400a40af8ca602bc36483710dae194c28f868a8437008c34540af815e008c34440af86660002015c2f505f21ad4327802a8117005426484c280571afc32986b70dba0ad4340804f048e0c8c16583d30c7e0bb4045828b051a02bc01580150a2a132429c84c307e20d041a1834508c61194151408b8a42144c118802b86e2147c35e40118002009436e848b0932111400886b50d7e1ae420f802b0596194c35b402b85ee18a2008c499004a122c22280010dba00ac008841f00461a32008c019064a157c28384c701160042109c2f905f61a9411386c280571b740158347068a))) (q (ReplayFast.packedGroup 6 0x170416985d680af015c1864449892e1224224410d842e0432158c34d0561120e24180b08a030e2428044938012124a288c0f70343068407f4501838e053a176c4bd05d9131601e813e84671164119809a85ab0b5404d4411882203fa24ec79f0f0a065c3af442783a604bc09880050e41107e259827e878b04bc09880030789104e15a8426863f04440a240a5814a104c18f42bf858e155415f42ab85860c2415580f687a70f4c29242458e7a1cd41228738852b025c14a44158e6e107c39d42df85be088a208c41508220c7a24cc38701fd10de25384a90bfd10b6216843701fd124e00680ba891b0aac07f448b838a015c00a4483838a03da04fc09f0b8d113e237847301fd1106218844101fd0aa615480fe887f03cc16244358bda110c2bf4405880e111a1f2c06300c215a21edc33501110f1618981448777123c2428446871b02842b5437b900a11da1b8c49b091a11220fdc1fb03210b46168835086b30f141a44351870e08ea19fc45901bd0cbe0ec826103c5038e38f879901c61d7a185c7810e4e055c3d542fb85ce113a0aec3a702b90be609281a885ef12dc185403d807a00ec07b41cb839603da17ac23f09890bc602b80f685db10341b84031867e00c42ec42d5846e08d41c382d480671be405f875e8003000401942df80020d4216ec00108690b3e0008544854300041bd429d80020b3a14dc00105e101e600080788533000421f40b1800202c2016c0010059089e0008226851b00041ed427f80020d62110c0010441098600082a083f700041f240ef800203ba0d4c00110b9025e0008096832b000428a4113800207ea088c0010fe904360008814820b00043a340ff8002127207bc0010225038600085350531005e00b875e815b0c6c18b8366813f0adc2e240118006050a000c001002102460eb818281170a6c2fa40018ff20bdc221857f020a0434078827f013e03fc000865304fe022c07082550329000613f800106b60bdc04881d70b961fac27e8543079a0bdc17d86190a76189a048c2f705f6186417c861f06b609fc000811105da126431584a3015a0e3404283c9063a189c1d283bb0a7e1524280881b0b9607440ff85bd012221840d484050b6102b613f83cd05ee18ac31383910d2d000617a80ad0ca60bdc312808b000202141bf8194815b0be417a862105ee189417d861b0ca6027c070849309160bb40ea81d70b7e17340f38453051a11dc1cc851f0c5a0e9425780ad0d160b2c14d829d09c6120c27c851903fa03dc13040ad85f20bd40568620851b11d4425808a815b046c056427f90220cbc146408b8c9a065437b808b0d2d065634482cb0d15038613f82dd05be065407085110dee1a5c33b81570c99065617c82f70ca61a3c290819485bf041408680a3051a03c216ec2dd04fd0006082810d01e2192c04f800085bb0414086855281c30bdc345868101c21a2213fc27f05ee0b7c16e858c8b270c7418b839e84ff09fc1e585928c23167c17185a48b27164c3088659048e1b3a308c251048a19522c9c6950b261af412886508b27092c126865885bf0bd42c982f505ee0b7c30842d985b2205a30bc3970736101a057c2e30a6502b605680ae8c2b0ca41ce461385c6205a307c00f01e11836151804101e5149624b8489088d0d461a8852486e70dcc396460b82961dea24fc1ff036102d625e80b4853f0c9c14f436f893e0dba200c067080117de03385f6821f043c0b7407580ce01d22fcc1190086030a2fbc4ab080117761ae812382460e942a745a982c605ea21ac42b086a1272170c6030b0a0b842fc4597892e122422241dd88ba0772145c2c7051506de0bb81b68a9f12bc2a745958a360e8e1d184fd03ed098e13186fc8b231f1c39c458f894a10022b3c0670ac115961e58182834f10340d342418eae09043ee82490e850906120824f0e99132e247848508911316165886a89230e9c26241c1874a070220dc4cf09ce0562134c06d04d102d60d7840d03e206a40d38111016a132c24e43e7881a069c420837686fb0f9c14842cf893a0b3c178437b86f60df424e440f87be0a5a1eac497091211321e9c3f307ea0c7a041c4bd01050abe20582ae841b0834108430582420c120d6c417035903d63ed80f50e7d0e2e0b1805b80b60e2c0a842f18a6a0a5a175c3cd06d50a8e24887f68207040c08580f0814b0be4207408d82d2050a03cc08d014901ce03980f700f1065632d81950d3100e60a6814f001a00e2121c555057e112a104c31306360fea103c141027e0c6415140f582ae1f02058c14d00a6106a041c1af081a1132027c04302320284427803480730c6418e819306ed00c61ca8632805f0a2c0f580f2805b07c405880f5003710340d44011805e1aec34882eb0062006c36e8011064a0824016850500721b941e982430d9a1bdc37886ab018a1b8a016c02d0c8e1fec348402d809e00b4366404f8dee1bc4355865702ae1b8a016c02d005e1aec17586dd064a1a4401880830cae006c1038505009e0bc2175c0a30d2100be41a8690805b0be417d802d005e0baa121c2430cad021619483c90739020e04280830ac90f4e1ea83d30acb1ac434786d48ac705cc14042ad88160ab22afc0a10b09156e19b820e8ab30c641cf435983e2103424e402780b6009a020c04106b1155620584468aa72134078435986b2) (q (ReplayFast.packedGroup 6 0x16416842ab8556062a160c23d05a908ce23782328107020c07f42918fee0b0204bc09d05220a5c0d68169012d0bc60b6817e85b70b6c3cc40a5890e029216dc78f049a1c7a15bc0eb01e107be0f7818c856317bc1ae85f0855b04ec0d8418988fe0622152c4a7077d093e12785f28437024c10d4181851a0fe202ac0550301044608880fe81b7036c25a429b857a06e2088c111076d0886110836484af11641be424f85b617aa125c0430ae1090e1ae83bc84830d7414d413f8dfe1ec40a4877880bf017c03940a5891e125c24d80a480170504088845b026e004c0a0813f098a0444004800b067d081e377871304a21baa05ec833088d01d62e185d10ae217cc03a85de80a7014c1784033879604ac1208033017a02e41ee82070ade09c426c81190ace173a103c0b90ade046401783dd056a0af43f285d2817b00cc1208271079a04ac05c824309de081c05e42438ade0f742ed85cf0bee1702120c2770065086e152829c80df002c03780948067086c4298032843f11b416e421b879a13ba0fec3ab075a0f4a019c3cd006612e412141cb849e1c42019c2c7006504ae09581cb049a093c3ea41cb8e7a092c39c41c588b6076205ec513017a055c04f41b3872a1144120412b8f961f241288732815716ac2e080ab0bb5030600580c0805f06cc019802f0976086c1e5812a836700bc0d9844b10a600cc0d9821b038a05e20d9c033005e12ec0fe83cd025704ac0c140dd87ca1d22017c033005e086c1e5818304f204ac25b83a0805f03740d980dd005e008c42982eb01ea17c43f3841502ae209206ec02f106a00cc0e5821f03fa060c13980dc843f20d4019827101bb023c06e420782e604e20e5c1cb006500be244802f0f2d07f610d8032839709e413b8516805f0bac277802f08c5010608881ca807f010401f40dd81ba17420e2c1a309dd06ae101850101fd068e0b1848883371df439181570f4906660a487b881bf095c40c403f81e6087c01f8355035501b61da806d02dd00be0b1802f01ab058c10340c18012037c01e40bf8eda1da40ab8718817b1efc38081490f69027e39d86e902921cba045c3910c05020e0b3838480670e741a58853011600cc3cb832d08160ffc41183d5097209fc05c84ef010604dc04f86f9023607dc02180bd09f6066c2b640338696214c3cb834b10a61be404583ed0086030405f80330bfe15cc1e485c7095e06640fe40338696214c019808b09de208c15b82ad097a12cc0c185a900f6071406a81a30fe10ab6226840b0bd1022e1a583cd10a61e5c1958349015a0d9c33e834d0f2200cc15687590822022c3ca42ad869a10a4219832b05620ab4059882d07f60a7419e804a88230adc2f4440583da07cc0bc4083897213bc411808302e6067a1e4c4ef104612f40418171033d0d2e1a5839d88f20e6638481310f2d0dc61d382ee8697112c1b8844906960e620c9c4bd03250e6626585270896028c3cf87990f3a119c2f9434b87920d7c194839d06ce0d2c22741938972060a0bdc095032505e60bc80b902f50ce618e8338871317b429985c283b70e640c140e7838e076a04cc19301ce089a04ac09501310abe2068444847f1f1c2c88389047e1cd211cc2af04710fae259844687d302842bf428d81ce0a32157c38309310a3e14782ae818f0284063438787060e1c22043d988da0d5a18fc27f063d0f0e13f81b087131f1c3994373896610120f8c1f108210d7e18c831506cd077e1e181de86af123c242844486730c5c1ce430d8bb60d742ec43018626156217dc4a50801063e1f4818e85f306fc18b83150846054a088c13702210b861ab80fe8537129c240427d894e1f8a06cc3eb01b2140a04cc09901ed092612487cc84f70dcc12882490f410906171824084eb025c14d4241894611ac17f40a5814a03fa0c7c1c3031d088e02c8234839700f40a141c583c60be40ed41a98432097a0cfc137028204460098110833b202404d418989460c02022c325008a0d7a05cc3cb017105de17082fb0886162a0bac83f088d0046098812f062600420a7c389029d02e60ba83cd0172062420684b904fa09ec13a807d00f605dc1e3807f033a20d4098812f062a0ce40028445046e0ad40e5419d897209fc0f881a9056a0f64244830d087a06740cf80f703920764076830b06e6094423241a9881a1134222846d03b6078c1ec819f035105d60c480b9097205d41e3850104fd06260bb81c5056a0624098812f04ea09ec0028315046e20d413e81ca838b06240988339079a02e42258177036106260c48177036f06c42444189817212e403e83cd02ea05dc03f81b1031106860a68493016102e613e827b04ea05d40bb80b9106a0684098812f06260c5400180050446050c11b81c5036d072e04d830c838b06e421f41b78826090418641a1834209f40db82c708f206ce3de87ff0fa5068605c8175027102e603f83cf078e0f3403d807d02ea09f413a81b30172068416384f08343104c02083d8817302e40d081f10a02071428841a183e2053c0588389034102e60f88519084202e40e587f688430b1421087968a33053c0a68319001207360a184ee836705dc0e681b309131e7438f81570ef5073603f83cf02ee0f3403e817503660626277867d091206240e684c48a2b170c16985ec891313bc33e8111028102ee20580ba861b) (ReplayFast.packedGroup 6 0xeac0bc401f849e0222004c0250012058c0b381f3003e01f403c846f006d01e60048079002a001441b807d02c602141b584ee810b00240b881b880f3007c00481f302ce058c012807d08b600dc0b881b90012007c0f9816702c6009403e845b006e0dac035c47b09dd00de1c08299088213bc19a8372804b01f40048381010a0f6c0b18507006e00940bb8025001205c41d0825503bd00de13c83a0801307ec1c08151001200dc1b1861507b601f40e640378a46074c0bc402580d604941c081d5002a009401b406b87020f6c03c83a100ae18540f9812500d603dc03e817104f216a4287849f09dd01e6092838106da219c4218005001201e430740db81c202e423d80da81c303842d980e9074207fc0b985990a46052c23d877a81c3074407040e983ae038606e847b03fe1c7a06dc3a103a616cc0ff81710b32148c30540d3856a136a067c0cf095212ac2e340cf8c0212c42e440cd819a0ba41718584819b217c30140c583b207840f6844e815718241c8860480eb09c403a40a58412210204bc1070216120a01cc40d0072071c0df80b480b30bb4206802d04121bd41bb4055892e123c2438003000e02ea015c49300a500a620683ea804304cc019401d81fe0b7442a87b6802703cc0f582a2801f003c0098127003a008421c843d03fa040c10f401d824e008415e800f04ee00740098309096e20cc23b81d7092a115c22a836104ae031415b80bd061e00ac0d8881d021a03a4106819a80430c3c00782770042156c009805510a6153401440558042004c00780b9024e0c24307827104ee03c42ad801d033a04241d7856300aa05bc09b813b0155015600e84b708d20312010c00f075e004c0938309096e07540158021045a03c2015c01d001e12dc23b827704e2081411985d08043003c1388277024e00740f988330226031425b84770612004c02c80210ba1003e00782730121003e0eb817900aa00ac0074021861609ec1a9400f803a085c0ea84b708ee115c0628013024e0c24078822d01a620d40eb800f021e06da007c01d042e12dc23b8457018a075c0098835024e0c24078810902de115422c849506f6003c1568488801f003c0a28021012e066a015c05503ae049c00e8013061212dc2ad846d066e09e4129821501e2040419e8003000e042c16f840f014a00ac10f40a5858611a405240c58026049c184803680b30164078405580aa00740098127061212dc062828101e2096408580d301ae08ec1a0838710a9031613c81d700aa075400e8013024e0c2425b846101e20334084810b01ae067440485b30b8217642e785d503ce12bc34182f3074a046c22984f9098e153c27a84e3071e06ec0de83d70686055c062833b053606e42a5821701c210641f8842480ab075c0ea801d0026049c18480f10202033406b819d00aa09e42d985c10bb2173c2ea83a502361a0c229854f09f213d406781bb0b56061400d830c80ab004c093830901e2035c069810b003a12dc140825904760a241a08315063a087c1fc402b87e600aa01ec60d058500de02b80f0803b0f2c0eb801d067e09e40ed402b876205fa00ec27304e2007400984b7024e075c237802b0216122c0bf826900da0ed4154822480570c24078401d8026049c184837f04aa1fbc0784013828e004c12a837f0fde049c18484b7079600740ea81d708de1d3c1b3817f0b2600ac133826500da03bc07b80ff007a02ec155402b80aa036c14a80f6803b051c009825506fe09cc01282368027049c0a3801d096e004c13c8273004a08d411b845909da0c5418e8477057a0fe200ec2531099004e0a38127061212dc0768013003a075c1e3826507060bc401580f7039e0a9c276401d828e12dc0938239039e086c2764013896e1254009803708ee04dc0da801d006508e60768147096e049c11c8833043e21540158267055508e607f8239004a0d4211cc30904d6099c1c4823884c7115423b4147828e09cc1d681d701720cfa0a3c3b7028e0fdc0934147876e051c41d8025075a07544268023077a115c0a9846f01360f7413143bd896e0b4423b43b7875a213411f85d0875b09e413b80908713001403c4331822e017426f42d7874a0e9c2d3424f876e07fc127833106520edc0dc81b106ae165c20f81e2849f0e241db838907960ef41d0827904aa0eb4198832903720d5c16b824e877b0eb4198832908e60ef40d882af03710ef61c483b780fa00ba1d6c38900fa0eae0ff802e87130f2c1d58182849f0e2412785ec875707fc1be42a5874e0c0c152863882b301740ac40bb84fe02ea1cac0b90091061e29780fd0ac1020e0c38082870b134c039437d809200ba09cc16302710d9e1e5803686cb15f4034857686ab1784034859e86a71cac12387a2860f0c1c2464295854e0a521a0c80106a211da187c1d702f104fe143834102920c3c09f417590c605d21a6c5fd06ba17ea1a5c35104b10d262c4835d0b0d0cfe16a85c30bde14742ef432b8b8617b42f885ef0bba177a150c41d0691044609b80130542044218cc43906d50b864298028822311cc237844f02d6044216ac5d1072617ba159c59d0b6a17bc07d85f2814b029415941fb83fe05e209ec60106ba17fa087c319027a1fa40a9810e83df07bc0fd42d187961a1a11ec14106a6207c170419d847a0672119c23d04650a3e059828e80b3)))) (q (q (ReplayFast.packedGroup 6 0x1a6202831e80c710142274059880a10b202ac40508810006202800080a7101416e404f880a0a72020c405044d00f620281048057101407f401d880a03da00dc00f009607fc00e84c1025a09e413b82f704d6006c015803d00820ac43b540418082065c15887c280830ac43ec401d880a1304096827705ee09ac00d81ff005611b40208835107e0cdc0c0801d02d613ba020c279008201241704041803604b413b82f703fe10141d9885508da11d40e9812d005a0b0c244816702a60c1c029403d880a074c020804f072e0e6c237803d012a05b40f882ce807b00f40c6404f83a6013c19186f504c5013e2028041012a05b401e82ce8083101404c800d00dd00ae00d827706d5006e202812d05ee09dc016801b07ea0fcc1d8821e8037101413b81ff025a00b42a681d304f2003c02584c1008202f404280ad014600ac0b480c102f60d3c00d80a9050e15c40278028805707fc13b812d001e074c02084c105ee0af441980bd015a0d7c01580a3091101061cb839b0c2e03141ac8372805710141fe808302f6069c0154039880a058c28081790402080c0448040805b05e4005817c8053010c2b4401f866a0dfc1e58255073d002e00f81ff00fa00bc25e802900f605c409481ed005a015418781d3001600e402c821f00c610bc051844f0911018e1dd806b08ed01660b881ff003e04a402a84bd061e01ec014807d005e00b400580b9092e0a8404684ee80ab07fc00f802902e202e402c80550542149202ac05902e207b400f84bd017200a403d81ff00fa00bc0168055066601a40f0823d00c6062c15f80ff015a0d7c22f4063817209e41d0880900c620d443484ee80d307b403d801f097a07fc02a833302e2016405c802900fa00bc01681c90532067c15f82790742088c031883509dd018e04d85d080ab016403d8029003e07fc03e802f005a12f40b88129017207b407b84c500c601a413c82bd0742025c2178055025e13ba04bc0f70926111c3e8886904ea0b042e84069803e12f403e81ff005e05c402c80b903160afc01b835f0146185424440638252025c07881e080b307fc05c807d005e0c6400f885300f600a4016817104120504277402d897a05c409480b903da10340168069051a0c64031805907f6082420e8377038609fa04bc04b02e207440eb80b9056501a625e81ed05da10341f382a101fe070c04c4063897a0c8c04b401f805202ac03180b500d209e405c830d003e05c41ae85a3022a02842ab84e909d6139426b84e109ee201c072840901f205240614063815601a403e827905d600a40b880630726173c2cc85db04fa027c29f4063803e01a413c82eb00c6036c058401f80d209e417580b9003e0c342bd80db001e02ca00fc0ab00d200a40b880b9003e003c2be8589069215dc1b28393094e090c06881610a82151c2bc81370aa213dc15c822b04ba097c2c08583045208640aa81ad01b2157200fc06904f20bac05c83a10062007c1a480b0803f02ac00f80b900d209e401883a105d600a40b88129016202d41d283bf0a8e13dc05b835d0b4502de115825d069a08a406b8553013502d61ae85e4815701a413c82eb0172176405580630b0e003c1d080b3806202c60ff87d680c7018c0ff873a815702e4158408b83fe1c32034c02902e202ac04580b10b46179430082d700d212b408e83bf01a20dc42a380b30b5d02c605c8437011602ac0b88029048615042a3853f09e6154427b880701620d742f0859f05721ff412f85f50b5a086414540b18156022c0588242811705c404580290172178c2ff85a10c0a0c84294880702be052c0e985b8815705c4175802900fa02e405585e30bfe168430283210a52027e403809e815700a40b880ab0be20d7405a859b074e047415d83c0816b09f4058c5470a620c82055c02902e202e42f0813d0c02167c13e84370a8214fc2798551100e1ff415c84090b5a17d409b81ff01e5022e05c80b10156022c2ff40ab817202c405582eb005201f40b883210a5214bc4038543016a178c2d0809f8812057c09b815703fe027a05ac39104fa179a058c02902e202e405886050b46180430482d701f604742dd81e905ce07442c440b1805205c405c843701620aec2f085ff0b3e0d5415280d10a8e16b4059c4f70352104a058c029017202c42f386070382180a058c0b3017202c419040b382e202e409e85ff0b3e0a942a0855107de0dd2058c52d0a5609042a8853d06de181a014c0b104de09cc03e8171017207fc1d582b5016a02cc23d8301099211d4277814100520b1a059c27304de02c403e83ab056a02d405982c6816b05c405c8031016a181c2ff82e303660bfc2dc852b03a213740658586816b02d42cf8603060603ec2a385b709c2074406680cb0b0902d608e849105de18440c485a4816701f41d5820303fe09cc05980a310a60afa059c17103a607fc0948039091102c603e83ab056a05c4139826f0172175c2ec8599023a0e9c1e08371059a00c42968529061e074c26b88070af616cc0ae8149018d025e05a846d07cd0236051885307d500e625e81ed029e02c401c83e1034202cc05b80bb006d02260848096810b12dc400403b8076023203cc3811089002605c8008806f07b40d54025830e212200fc4a709421822004c07d10ce00241d5802502ce00bc0d881b9081a113c00f40258012) (q (ReplayFast.packedGroup 6 0x2401186f880131be400488530e1d002637c8009008e065c38182f90261011e37481570e010046008801300910046008800a80870f340f180310895005e00b803280631534018802f03fe010a018c06f00620fd41f983b10059010e00c803180860fcc1fa883d006215341ec8059005d010e1f983f5107a01ba020c4b900d1006e1e78098802b05ac00a400188f6013c000804f000d002e005801a807f002c03c403d8016064a01bc00b07b900d600580468053002c343402580160a0a00fc24504a2092200cc00b0305004e0098057003d004e00c85c30052009400581ff00260252012c025003e00a60d78007081a05cc1e38036804b009400585730086161408b803509a2135c0058573008616142af85f901f20cc2012c03d0b12002c2b4812100520094190403d801600f42ba8321057614b426b824b018d00f623c804300ba027c2f8401f8b86006600581f500a200641d4801f0ae6010c1d18034803f007c138827703ea002c00c83a9007e07dc27f84d50086017c01e403f83ea002c1d480290b2a15f200cc05103ea002c0208573008600642eb826d0bc2019c200858f019e0194301401980a2010400585730086046c00c81f50372019430181e509fe13540308072803f002c2b8401980a20064255801f008200fa022c04d0fad01060fa800f04ee018a01fc00b0ae6046c0fc80430a6e13ec07e84d701920ad41be40358a3616142f0805f04da175a00fc1f50032014400583a9026a13fc26a801f0ae600d42c2401f803207d400583a9026a13fc26a827704e2007c1ee856f007b146c2e7401f8016037400f82050e3d006601e8051001600642ba857304ee00fc2b74019807a014408f802b003218040328043079a180c2c7832d094a03f4069401980560e5401e8271001e0064038403f84ee12fc1e684470ab6007a00cc271007e09dc25f83cb0772010c1e687070dd2111c38583450ab601043828019008901c600585750c1220c417d85e4807b103420b82c3081a105c01e405185a60ad402882fd00e201d4040407185260b4a028c4b10be602bc1dc85d104da01442ef80710496100203ac065079a102c109832d078e016429984590869014602885ee80c702e403a4051817215c2024c00b050900360df800c807b118c1cc401f825608fc00f82da80630d8401e401b803617cc018826b0bbe17bc2b883910232128403384030a8e135412580768063006c1d080310092092c045401b83fe003c2f780630036174400780dd00a2092c00d85d100be133c273839302b101462b5839300860142027c2d10017002c027817880f30244032c3cb010a0f344018357056a075c007851480c7012c1c6800880af07fc008c05702e6004202bc54d0796015c01980390911015e13b8016802320d43fd80110065014620d8072809b001c3ce870d02720662020c2070dda072c38a401583de069400a403b83fe122200bc8591032081443484ef0422083c00183130346050a003c03b00821dec026800700a209543c983790f320f2c00b886d0f1e093402b8795011a1e7c14f85050a1a08bc12d85090a720c9c031831b07a20ce41f1846108e60c441f8841902220da43b983470f35015e126801905ea1434282820b012e0c9402b879e80c70934049808d0f3e0a5c14f82c90461014600b800700821e6401d886d0f1e09342e84017802e037c0034017800e0f2c028801680af02243cd401780821e3c01d8799049a1dec02680e3002e0024003879f012e065c282850b0f0a1434266806500e20f2c02b82550f2621ac164809d0105015e1d080910af50146043831d00a1010623d80068077001c23d871e800f00ec24480070ff61ba2003c48900ae1224020803b00c6065c003873080c700ec24480a30e7500ee244803b0083214c07a403b8076122403180a300821f5c3868007800e122201dc48900c6028c02081570e021efc003c131025e0c4c18b800701d606440a48847002200ec0d2816b032a0054100807f079e060a031c48900c6015c0ab81970f75018e3e28489032e015e01180be80831fec244401382e60744009402b80960fa4004401d858e0e7200ac02b03860102004c01d0de600243b687190ebe00543b581570ed204e40a48766803b1fec3af401581461d7a004c47b0ebd00061e5800902fa058c2b2838100021854002c54d09dd00061c0805700f2080400e800903a60054002800102fa059c237820300c6058c03d832909dd01ee004817d02c60e04203807b09dd027e1c283048137111c1dd840d033d02661e3802a812f0c9c105400d812e0104006806b02ca0532042c3f307ea02640eb800f010a102c040851481330ec4187409782ce0f82042c471010901a61dd8068812b0b141be408d87be0142044c35f010d013e0ad80b90bde022408d80b901121d4427e8543012a07d42ce85ed009e0cac2ef82d3074a048c15a8081043a0d6c20585f304261534046404f8bda1d4427f8531076a025c2f9826f0ba2205c16c82d305ca17ac15a8479010215fc06b828f0aba029c20584b3009d025e309826f0ba102560448273012a046c2ef83a5017209e416a84c2812b02e42f7408d87e60fd41d8802f08760f6402c40898016170a042c46d0055020e3c9879505961e6203ec1c508ed0006083800080f71014110406f880a087a035c4050129) (ReplayFast.packedGroup 4 0x1fec01740198072006200ac16900d60052005c00b00090066000801780760012007c011001e00aa009c5f30722000e00185ee8017000c0054011800600a2004c0030049001e001802c800b0064001c0170006002400e4003800607fc1e6800302e6153425c8005106a00cc429809a800b00141e5848900260352001c003000e153401f83cd078e12e41e58011008e1222008c03901ce004427740038a9a0f341e3883510a604bc0018047003d001e1e3800700360f140f181d9081a098200dc0210036001c0b183cb0911008601083c708620cba00dc007079a12e400d80470135006e0038021097200c421e8013014a0502003c021079a0f1c009801b000e153427780550096063c09f401b804212e41e587fb106a00cc21e807d0e35001e01083c7079a006c25c8007079610f4029842b09de05d401a834b00a600c40ee4021802e010a00fc0410065006e1368006801309dc003c00703fe011c003c54d000e00dc0044007800e0f2c011801f0fa9005e0ff804680230f0c0dc40078022005c0034011808e05cc0fd8017079612240b988350a9a0044010401780b605cc047874f004e1174138847d079e0f341c5801b002e01240dc8059055e06c2024c431058d005e2a68016808f004c0d84023803e091412387ce80130024000870c8013))) (q (ReplayFast.packedGroup 2 0x1400380170032001400b81ff0062080401e8007002a012c24e800d0011005e0098005003600440518016803700040ff879c801301b400440198012109c03640178ff6004c0008044802b002c0028039000200541e28016802b006c100820303fe006442980a3000e0bb400a8290803707fc01c8001002e) (q (ReplayFast.packedGroup 1 0x2420c800505d600540008013001e00442a6800a8003002420c800505d6000c000835d0161002e00c84ee8013002c2f88009007e005a004c5f1002a) (ReplayFast.packedGroup 0 0xe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13299 : (runProg 6 (evenMask 217) (s13299,get4 s13299 0) p13299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  intro h36 h42 h70 h76 h84 h86 h88 h90 h94 h100 h104 h106 h110
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4561 u36 36) u42 42) u100 100) u106 106)
  have u81 := (R (R (R (R Z4562 u36 36) u42 42) u100 100) u106 106)
  have u33 := (R (R (R (R Z4563 u36 36) u42 42) u100 100) u106 106)
  have u97 := (R (R (R (R Z4564 u36 36) u42 42) u100 100) u106 106)
  have u12 := (R (R (R (R (R Z5014 u36 36) u42 42) u76 76) u100 100) u106 106)
  have u20 := (R (R (R (R (R Z5270 u36 36) u42 42) u84 84) u100 100) u106 106)
  have u22 := (R (R (R (R (R Z5375 u36 36) u42 42) u86 86) u100 100) u106 106)
  have u26 := (R (R (R (R (R Z5544 u36 36) u42 42) u90 90) u100 100) u106 106)
  have u18 := (R u26 (R u22 (R u20 Z875 20) 22) 26)
  have u28 := (R u26 (R u20 (R u12 Z1408 12) 20) 26)
  have good : Claims4 f s13299 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u94 (R u88 Z1646 88) 94),(R u63 Z3024 63),(R (R Z5784 u36 36) u100 100)⟩,⟨Z406,(R u104 (R Z2079 u100 100) 104),(R u63 Z3241 63),(R Z6196 u18 18)⟩,⟨(R u79 Z743 79),Z2477,Z3619,(R Z6781 u28 28)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R u113 Z2733 113),(R (R Z5151 u36 36) u100 100),(R (R Z7198 u18 18) u110 110)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1813 u97 97) u100 100),(R Z3094 u28 28),(R (R Z5839 u42 42) u106 106)⟩,⟨(R u26 (R u12 Z471 12) 26),Z2212,(R u63 Z3266 63),Z6260⟩,⟨(R u15 Z767 15),(R u49 Z2542 49),Z3701,(R (R Z6907 u18 18) u70 70)⟩,⟨Z1377,(R Z2803 u86 86),(R (R Z5470 u36 36) u100 100),(R (R Z7268 u18 18) u110 110)⟩⟩,⟨⟨(R u65 Z130 65),Z1930,Z3116,(R Z5962 u18 18)⟩,⟨(R u12 Z583 12),(R (R Z2291 u76 76) u106 106),(R u127 Z3300 127),Z6572⟩,⟨(R (R Z965 u81 81) u84 84),(R u49 Z2595 49),Z3828,(R Z6993 u70 70)⟩,⟨(R u94 Z1479 94),(R (R Z2884 u24 24) u40 40),(R (R Z5708 u36 36) u100 100),(R Z7433 u28 28)⟩⟩,⟨⟨(R u22 Z263 22),Z2003,Z3177,Z6120⟩,⟨Z671,Z2358,Z3456,Z6688⟩,⟨(R Z1154 u24 24),Z2678,Z3883,(R (R Z7049 u18 18) u110 110)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u113 Z2947 113),(R (R Z5764 u36 36) u100 100),Z7746⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z1736 u33 33) u36 36) u42 42),(R u127 Z3049 127),(R (R Z5788 u36 36) u100 100)⟩,⟨(R u1 Z424 1),Z2096,(R u127 Z3250 127),(R Z6204 u18 18)⟩,⟨(R u79 Z748 79),(R u104 Z2498 104),Z3637,(R Z6824 u28 28)⟩,⟨Z1251,(R u113 Z2744 113),(R (R Z5155 u36 36) u100 100),(R Z7219 u18 18)⟩⟩,⟨⟨(R Z87 u70 70),Z1871,Z3099,(R (R Z5845 u42 42) u106 106)⟩,⟨Z512,Z2223,(R u63 Z3270 63),Z6292⟩,⟨(R u79 Z792 79),(R u113 Z2568 113),Z3758,(R (R Z6914 u18 18) u70 70)⟩,⟨Z1390,(R u63 Z2826 63),Z5589,(R (R Z7287 u18 18) u110 110)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z1934,Z3120,(R Z6032 u70 70)⟩,⟨(R (R u12 Z590 12) u28 28),Z2295,Z3326,Z6608⟩,⟨(R u20 Z980 20),(R u113 Z2621 113),Z3832,(R Z6999 u70 70)⟩,⟨(R u94 Z1483 94),(R u88 Z2898 88),(R (R Z5715 u36 36) u100 100),(R (R Z7648 u28 28) u110 110)⟩⟩,⟨⟨(R u15 Z320 15),Z2029,(R Z3199 u30 30),Z6148⟩,⟨(R Z696 u30 30),Z2368,Z3530,(R (R Z6719 u28 28) u70 70)⟩,⟨(R u88 Z1161 88),(R (R Z2697 u84 84) u100 100),(R (R Z4758 u36 36) u100 100),(R Z7070 u28 28)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u113 Z2956 113),(R (R (R (R Z5768 u36 36) u42 42) u100 100) u106 106),(R Z7813 u110 110)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1760 u97 97) u100 100) u106 106),(R u127 Z3057 127),(R (R Z5798 u42 42) u106 106)⟩,⟨(R u65 Z440 65),(R (R Z2130 u97 97) u106 106),(R u127 Z3254 127),(R (R Z6220 u18 18) u110 110)⟩,⟨(R u79 Z753 79),(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3661,(R Z6844 u110 110)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u22 Z2768 22),(R (R Z5173 u42 42) u106 106),(R (R Z7229 u18 18) u28 28)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1896 u33 33),Z3107,(R (R Z5849 u42 42) u106 106)⟩,⟨(R u79 Z550 79),Z2240,(R u63 Z3274 63),(R Z6436 u110 110)⟩,⟨(R (R (R (R Z912 u81 81) u84 84) u86 86) u90 90),(R u113 Z2572 113),Z3762,(R (R Z6959 u28 28) u70 70)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R u127 Z2847 127),(R (R Z5633 u42 42) u106 106),(R Z7291 u18 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1944,(R u63 Z3128 63),(R Z6064 u70 70)⟩,⟨(R u79 Z645 79),Z2341,Z3394,Z6628⟩,⟨(R (R Z1072 u81 81) u86 86),(R u113 Z2632 113),Z3860,(R Z7014 u70 70)⟩,⟨(R u94 Z1529 94),Z2912,(R (R (R (R Z5754 u36 36) u42 42) u100 100) u106 106),(R Z7679 u28 28)⟩⟩,⟨⟨Z353,(R u104 Z2064 104),(R u94 Z3216 94),Z6168⟩,⟨(R (R Z719 u70 70) u110 110),(R u63 (R u15 Z2420 15) 63),Z3572,(R Z6731 u18 18)⟩,⟨(R u88 Z1216 88),(R u49 Z2706 49),(R (R (R (R Z4861 u36 36) u42 42) u100 100) u106 106),(R Z7175 u18 18)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z2986 u42 42),(R (R (R (R Z5772 u36 36) u42 42) u100 100) u106 106),(R u127 (R u79 Z1598 79) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1765,Z3071,(R (R Z5818 u42 42) u106 106)⟩,⟨(R u65 Z449 65),(R Z2135 u97 97),(R u127 Z3258 127),(R Z6232 u18 18)⟩,⟨(R u15 (R u12 Z763 12) 15),(R u113 Z2530 113),Z3684,(R (R Z6889 u28 28) u70 70)⟩,⟨(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30),Z2793,(R (R Z5464 u36 36) u100 100),(R (R (R Z7234 u18 18) u28 28) u110 110)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1922 u97 97),Z3111,Z5871⟩,⟨(R u79 Z557 79),(R u12 Z2252 12),(R u127 Z3295 127),Z6552⟩,⟨(R u20 Z922 20),(R u113 Z2576 113),Z3774,(R (R (R Z6978 u28 28) u70 70) u110 110)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z2859,(R (R Z5669 u36 36) u100 100),(R Z7341 u28 28)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1975 u70 70) u110 110),(R u127 Z3153 127),(R Z6096 u70 70)⟩,⟨(R u79 Z656 79),Z2350,Z3436,Z6672⟩,⟨(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30),(R u113 Z2636 113),Z3875,(R (R Z7032 u70 70) u110 110)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u49 Z2932 49),(R (R Z5758 u36 36) u100 100),(R Z7686 u28 28)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R u104 Z2071 104),(R u63 Z3233 63),(R Z6182 u18 18)⟩,⟨(R u15 Z731 15),(R u127 (R u79 Z2446 79) 127),Z3614,(R (R Z6752 u18 18) u28 28)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u49 Z2719 49),(R (R Z5117 u36 36) u100 100),(R Z7187 u18 18)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R Z3015 u90 90) u106 106),(R (R Z5779 u36 36) u100 100),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u94 (R u88 Z1647 88) 94),(R u63 Z3025 63),(R (R Z5785 u36 36) u100 100)⟩,⟨(R u1 Z414 1),(R u104 (R Z2081 u100 100) 104),(R u63 Z3247 63),(R Z6198 u18 18)⟩,⟨(R u79 Z745 79),(R Z2478 u40 40),Z3620,(R Z6806 u28 28)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u113 Z2738 113),(R (R Z5152 u36 36) u100 100),(R Z7199 u18 18)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1814 u97 97) u100 100),(R Z3095 u28 28),(R (R Z5841 u42 42) u106 106)⟩,⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z2214,(R u63 Z3267 63),Z6264⟩,⟨(R u15 Z768 15),(R u49 Z2543 49),Z3719,(R (R Z6911 u18 18) u70 70)⟩,⟨Z1381,(R Z2805 u86 86),(R (R Z5471 u36 36) u100 100),(R Z7270 u18 18)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),Z1931,Z3117,Z5968⟩,⟨(R (R u12 Z586 12) u28 28),(R (R (R Z2292 u76 76) u100 100) u106 106),Z3317,Z6584⟩,⟨(R (R Z966 u81 81) u84 84),(R u49 Z2596 49),Z3829,(R Z6996 u70 70)⟩,⟨(R u94 Z1480 94),(R (R Z2885 u24 24) u40 40),(R (R (R (R Z5710 u36 36) u42 42) u100 100) u106 106),(R Z7575 u28 28)⟩⟩,⟨⟨(R u22 Z267 22),(R u104 Z2004 104),Z3183,Z6132⟩,⟨Z689,Z2362,Z3465,(R Z6696 u110 110)⟩,⟨(R u88 Z1156 88),Z2684,Z3884,(R Z7050 u18 18)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u113 Z2952 113),(R (R Z5765 u36 36) u100 100),Z7761⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1737 u33 33) u42 42),(R u127 Z3050 127),(R (R Z5789 u42 42) u106 106)⟩,⟨(R u1 Z426 1),(R (R Z2104 u33 33) u42 42),(R u127 Z3251 127),(R Z6212 u18 18)⟩,⟨(R u79 Z749 79),(R Z2503 u110 110),Z3641,(R Z6826 u28 28)⟩,⟨Z1254,(R u113 Z2745 113),(R (R Z5156 u36 36) u100 100),(R Z7224 u18 18)⟩⟩,⟨⟨Z88,Z1873,Z3100,(R (R Z5846 u42 42) u106 106)⟩,⟨(R u15 (R u12 Z518 12) 15),Z2225,(R u63 Z3271 63),(R Z6336 u110 110)⟩,⟨(R u79 Z793 79),(R u113 Z2569 113),Z3759,(R (R Z6915 u18 18) u70 70)⟩,⟨Z1392,(R u127 Z2834 127),(R (R Z5608 u36 36) u100 100),(R (R Z7288 u18 18) u110 110)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z1941,Z3121,(R (R Z6034 u18 18) u70 70)⟩,⟨(R (R u12 Z591 12) u28 28),Z2300,Z3327,Z6612⟩,⟨(R u22 Z1025 22),(R u113 Z2622 113),Z3842,(R Z7000 u70 70)⟩,⟨Z1490,(R u104 (R u88 Z2901 88) 104),(R (R Z5733 u42 42) u106 106),(R Z7650 u28 28)⟩⟩,⟨⟨(R u79 Z334 79),(R u104 Z2058 104),(R Z3201 u30 30),Z6152⟩,⟨(R Z697 u30 30),(R Z2373 u42 42),Z3533,(R Z6721 u70 70)⟩,⟨(R u88 Z1162 88),(R (R Z2698 u84 84) u100 100),(R (R Z4761 u42 42) u106 106),(R Z7115 u28 28)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R u113 Z2958 113),(R (R (R (R Z5769 u36 36) u42 42) u100 100) u106 106),(R u63 (R u15 Z1573 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1761 u97 97) u100 100),(R u127 Z3061 127),(R (R Z5800 u42 42) u106 106)⟩,⟨(R u65 Z441 65),(R (R Z2131 u97 97) u106 106),(R u127 Z3255 127),(R Z6222 u18 18)⟩,⟨(R u79 Z757 79),(R u113 Z2525 113),Z3665,Z6846⟩,⟨(R (R Z1286 u81 81) u90 90),(R u22 Z2769 22),(R (R Z5174 u42 42) u106 106),(R (R Z7230 u18 18) u28 28)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1918 u97 97),Z3108,(R (R Z5851 u42 42) u106 106)⟩,⟨(R u79 Z551 79),Z2241,(R u127 Z3291 127),(R Z6460 u28 28)⟩,⟨(R (R (R Z914 u81 81) u84 84) u90 90),(R u113 Z2573 113),Z3763,(R (R Z6972 u28 28) u70 70)⟩,⟨(R (R Z1442 u84 84) u90 90),(R u127 Z2850 127),(R (R Z5663 u36 36) u100 100),(R Z7292 u18 18)⟩⟩,⟨⟨(R u65 Z232 65),(R u104 Z1951 104),(R u63 Z3140 63),(R Z6068 u70 70)⟩,⟨(R u79 Z646 79),(R Z2342 u110 110),Z3395,Z6656⟩,⟨(R (R Z1074 u81 81) u86 86),(R u113 Z2633 113),Z3861,(R Z7015 u70 70)⟩,⟨(R u94 Z1530 94),(R u49 Z2920 49),(R (R Z5755 u36 36) u100 100),(R Z7680 u28 28)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R u104 Z2065 104),(R u94 Z3218 94),(R Z6172 u18 18)⟩,⟨(R u15 Z726 15),(R u63 (R u15 Z2421 15) 63),Z3575,(R Z6736 u28 28)⟩,⟨(R u88 Z1217 88),(R u49 Z2707 49),(R (R Z4864 u36 36) u100 100),(R (R Z7176 u18 18) u28 28)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z2992,(R (R (R (R Z5773 u36 36) u42 42) u100 100) u106 106),(R u127 (R u79 Z1599 79) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1783,Z3073,(R (R Z5819 u42 42) u106 106)⟩,⟨(R u65 Z450 65),Z2191,(R u127 Z3259 127),Z6244⟩,⟨(R u15 (R u12 Z764 12) 15),(R u113 Z2531 113),Z3686,(R (R Z6901 u18 18) u70 70)⟩,⟨(R Z1366 u28 28),Z2796,(R (R Z5465 u36 36) u100 100),(R (R Z7235 u18 18) u28 28)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1923 u97 97),Z3112,Z5882⟩,⟨(R Z562 u76 76),(R u12 Z2261 12),(R u127 Z3296 127),(R Z6556 u110 110)⟩,⟨Z960,(R u113 Z2577 113),Z3794,(R (R Z6979 u28 28) u70 70)⟩,⟨(R Z1470 u30 30),(R Z2880 u40 40),(R (R Z5670 u36 36) u100 100),(R Z7411 u28 28)⟩⟩,⟨⟨(R u65 Z239 65),Z1977,(R u127 Z3154 127),(R Z6104 u18 18)⟩,⟨(R u79 Z659 79),Z2351,Z3437,(R Z6676 u110 110)⟩,⟨Z1129,Z2647,Z3878,(R (R Z7033 u70 70) u110 110)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u113 Z2940 113),(R (R Z5759 u36 36) u100 100),(R Z7687 u28 28)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R u104 Z2072 104),(R u63 Z3234 63),(R Z6184 u18 18)⟩,⟨(R u15 Z732 15),(R u127 (R u79 Z2447 79) 127),Z3616,(R (R Z6760 u18 18) u110 110)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u113 Z2727 113),(R (R Z5148 u36 36) u100 100),(R (R Z7190 u18 18) u28 28)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z3016 u90 90) u106 106),(R (R Z5780 u36 36) u100 100),(R (R Z1629 u28 28) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1712,(R u63 Z3037 63),(R (R Z5786 u36 36) u100 100)⟩,⟨(R u1 Z415 1),(R u104 (R Z2082 u100 100) 104),(R u127 Z3248 127),(R Z6200 u18 18)⟩,⟨(R u79 Z746 79),(R Z2479 u40 40),Z3632,(R Z6819 u28 28)⟩,⟨Z1235,(R u113 Z2739 113),(R (R Z5153 u36 36) u100 100),(R (R Z7215 u18 18) u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1815 u97 97) u100 100),(R Z3096 u28 28),(R (R Z5843 u42 42) u106 106)⟩,⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z2218,(R u63 Z3268 63),Z6276⟩,⟨(R u79 Z786 79),(R u49 Z2544 49),Z3722,(R (R Z6912 u18 18) u70 70)⟩,⟨Z1382,(R u63 Z2814 63),(R (R Z5472 u36 36) u100 100),(R Z7281 u18 18)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z1932,Z3118,Z5996⟩,⟨(R (R u12 Z588 12) u28 28),(R (R Z2293 u76 76) u100 100),Z3318,(R Z6588 u110 110)⟩,⟨(R (R Z967 u81 81) u84 84),(R u49 Z2597 49),Z3830,(R (R Z6997 u70 70) u110 110)⟩,⟨(R u94 Z1481 94),(R u88 Z2892 88),(R (R Z5711 u36 36) u100 100),(R Z7576 u28 28)⟩⟩,⟨⟨Z269,(R u104 Z2006 104),Z3189,Z6136⟩,⟨(R Z692 u30 30),Z2363,Z3527,(R Z6700 u110 110)⟩,⟨(R u88 Z1158 88),(R Z2695 u84 84),Z3885,(R Z7051 u18 18)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u113 Z2953 113),(R (R Z5766 u36 36) u100 100),(R Z7764 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1757,(R u127 Z3051 127),(R (R Z5796 u42 42) u106 106)⟩,⟨(R u65 Z434 65),(R (R Z2108 u33 33) u42 42),(R u127 Z3252 127),(R Z6216 u18 18)⟩,⟨(R u79 Z750 79),(R u49 Z2515 49),Z3642,(R Z6827 u28 28)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2753,(R (R Z5158 u42 42) u106 106),(R Z7225 u18 18)⟩⟩,⟨⟨(R u1 Z91 1),Z1885,Z3101,(R (R Z5847 u42 42) u106 106)⟩,⟨(R u15 (R u12 Z519 12) 15),Z2236,(R u63 Z3272 63),Z6416⟩,⟨(R u79 Z794 79),(R u113 Z2570 113),Z3760,(R (R Z6916 u18 18) u70 70)⟩,⟨Z1393,(R u127 Z2837 127),(R (R Z5613 u36 36) u100 100),(R (R Z7289 u18 18) u110 110)⟩⟩,⟨⟨(R u1 Z200 1),Z1942,Z3122,(R (R Z6036 u18 18) u70 70)⟩,⟨Z618,Z2303,Z3380,(R Z6616 u110 110)⟩,⟨(R (R Z1070 u81 81) u86 86),(R u113 Z2623 113),Z3847,(R Z7011 u70 70)⟩,⟨Z1493,(R u104 (R u88 Z2904 88) 104),(R (R Z5734 u42 42) u106 106),(R (R Z7663 u28 28) u110 110)⟩⟩,⟨⟨(R u79 Z346 79),(R u104 Z2059 104),(R u94 Z3210 94),(R Z6156 u110 110)⟩,⟨(R u94 Z703 94),Z2401,Z3536,(R (R Z6727 u70 70) u110 110)⟩,⟨(R u88 Z1165 88),(R (R Z2699 u84 84) u100 100),(R (R Z4828 u36 36) u100 100),(R Z7116 u28 28)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z2965,(R (R (R (R Z5770 u36 36) u42 42) u100 100) u106 106),(R u127 (R u79 Z1589 79) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1762 u97 97) u100 100) u106 106),(R u127 Z3062 127),(R (R Z5801 u42 42) u106 106)⟩,⟨(R u65 Z446 65),(R (R Z2133 u97 97) u106 106),(R u127 Z3256 127),(R Z6226 u18 18)⟩,⟨(R u15 (R u12 Z759 12) 15),(R u113 Z2526 113),Z3666,(R Z6879 u110 110)⟩,⟨(R Z1287 u81 81),(R u22 Z2773 22),(R (R Z5176 u42 42) u106 106),(R (R Z7232 u18 18) u28 28)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1919 u97 97),Z3109,(R (R Z5852 u42 42) u106 106)⟩,⟨(R u79 Z555 79),Z2242,(R u127 Z3292 127),Z6540⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),(R u113 Z2574 113),Z3765,(R (R Z6974 u28 28) u70 70)⟩,⟨(R (R Z1443 u76 76) u90 90),(R u127 Z2852 127),(R (R (R (R Z5665 u36 36) u42 42) u100 100) u106 106),(R Z7295 u28 28)⟩⟩,⟨⟨(R u65 Z233 65),(R u104 Z1953 104),(R u127 Z3151 127),(R Z6072 u70 70)⟩,⟨(R u79 Z647 79),(R Z2344 u110 110),Z3397,(R Z6660 u110 110)⟩,⟨(R Z1075 u81 81),(R u113 Z2634 113),Z3866,(R Z7026 u70 70)⟩,⟨(R u94 Z1536 94),(R u49 Z2921 49),(R (R Z5756 u36 36) u100 100),(R (R Z7683 u28 28) u110 110)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R u104 Z2066 104),(R u94 Z3221 94),(R Z6174 u18 18)⟩,⟨(R u15 Z727 15),(R u127 (R u79 Z2437 79) 127),Z3589,(R Z6749 u18 18)⟩,⟨(R u88 Z1218 88),(R u49 Z2712 49),(R (R Z4866 u36 36) u100 100),(R (R Z7184 u18 18) u110 110)⟩,⟨Z1606,Z3002,(R (R Z5775 u36 36) u100 100),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1788 u33 33) u36 36),Z3082,Z5824⟩,⟨(R u65 Z452 65),Z2192,(R u127 Z3263 127),(R Z6246 u28 28)⟩,⟨(R u15 (R u12 Z765 12) 15),(R u113 Z2534 113),Z3697,(R (R Z6904 u18 18) u70 70)⟩,⟨Z1369,(R Z2801 u86 86),(R (R (R (R Z5466 u36 36) u42 42) u100 100) u106 106),(R (R Z7236 u18 18) u28 28)⟩⟩,⟨⟨(R u65 Z128 65),Z1924,Z3113,Z5902⟩,⟨(R u12 Z574 12),Z2274,(R u127 Z3297 127),Z6564⟩,⟨Z961,Z2593,Z3823,(R (R Z6980 u28 28) u70 70)⟩,⟨(R Z1471 u30 30),(R (R Z2882 u24 24) u40 40),(R (R Z5688 u42 42) u106 106),(R Z7429 u28 28)⟩⟩,⟨⟨(R u22 Z261 22),(R Z2001 u40 40),(R u127 Z3166 127),Z6108⟩,⟨(R u79 Z660 79),Z2352,Z3452,Z6680⟩,⟨(R Z1151 u24 24),(R u20 Z2665 20),Z3880,(R Z7037 u18 18)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R u113 Z2943 113),(R (R Z5760 u36 36) u100 100),Z7743⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R u104 Z2076 104),(R u63 Z3237 63),(R (R Z6186 u18 18) u28 28)⟩,⟨(R u15 Z735 15),Z2454,Z3617,(R Z6762 u18 18)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u113 Z2731 113),(R (R Z5149 u36 36) u100 100),(R Z7196 u18 18)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z3017 u90 90) u106 106),(R (R Z5781 u36 36) u100 100),(R (R Z1630 u24 24) u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1735 u33 33) u36 36),(R u127 Z3045 127),(R (R Z5787 u36 36) u100 100)⟩,⟨(R u1 Z421 1),Z2083,(R u127 Z3249 127),(R Z6202 u18 18)⟩,⟨(R u79 Z747 79),(R u104 Z2497 104),Z3633,(R Z6820 u28 28)⟩,⟨(R u26 Z1236 26),(R u113 Z2743 113),(R (R Z5154 u36 36) u100 100),(R Z7218 u18 18)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1817 u97 97),(R Z3097 u28 28),(R (R Z5844 u42 42) u106 106)⟩,⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z2219,(R u63 Z3269 63),(R Z6280 u110 110)⟩,⟨(R u79 Z788 79),(R u49 Z2549 49),Z3746,(R (R (R Z6913 u18 18) u70 70) u110 110)⟩,⟨Z1389,(R u63 Z2815 63),Z5486,(R Z7285 u18 18)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1933,Z3119,(R Z6016 u110 110)⟩,⟨(R (R u12 Z589 12) u28 28),(R (R (R Z2294 u76 76) u100 100) u106 106),Z3320,Z6600⟩,⟨(R Z969 u81 81),(R u49 Z2598 49),Z3831,(R Z6998 u70 70)⟩,⟨(R u94 Z1482 94),(R u104 (R u88 Z2895 88) 104),(R (R Z5713 u36 36) u100 100),(R Z7644 u28 28)⟩⟩,⟨⟨(R u15 Z309 15),(R u104 Z2007 104),Z3194,Z6140⟩,⟨(R Z694 u30 30),Z2364,Z3528,(R (R Z6714 u18 18) u70 70)⟩,⟨(R u88 Z1159 88),(R (R Z2696 u84 84) u100 100),Z4757,(R Z7056 u28 28)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u113 Z2955 113),(R (R Z5767 u36 36) u100 100),Z7810⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z1759 u97 97) u100 100) u106 106),(R u127 Z3056 127),(R (R Z5797 u42 42) u106 106)⟩,⟨(R u65 Z437 65),Z2122,(R u127 Z3253 127),(R (R Z6218 u18 18) u110 110)⟩,⟨(R u79 Z751 79),(R u49 Z2518 49),Z3644,(R Z6828 u28 28)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u22 Z2766 22),Z5166,(R (R Z7228 u18 18) u28 28)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1894 u33 33),Z3105,(R (R Z5848 u42 42) u106 106)⟩,⟨(R u15 Z525 15),Z2238,(R u63 Z3273 63),Z6428⟩,⟨(R (R (R (R Z911 u81 81) u84 84) u86 86) u90 90),(R u113 Z2571 113),Z3761,(R (R Z6920 u28 28) u70 70)⟩,⟨Z1427,(R u127 Z2841 127),(R (R Z5615 u36 36) u100 100),(R Z7290 u18 18)⟩⟩,⟨⟨(R u1 Z201 1),Z1943,Z3123,(R Z6040 u70 70)⟩,⟨(R u15 Z634 15),Z2338,Z3393,Z6624⟩,⟨(R (R Z1071 u81 81) u86 86),(R u113 Z2624 113),Z3854,(R (R Z7012 u70 70) u110 110)⟩,⟨Z1499,(R u104 (R u88 Z2905 88) 104),(R (R Z5753 u36 36) u100 100),(R Z7665 u28 28)⟩⟩,⟨⟨Z349,(R u104 Z2060 104),(R u94 Z3212 94),Z6164⟩,⟨(R u94 Z709 94),(R u63 (R u15 Z2411 15) 63),Z3566,(R Z6729 u70 70)⟩,⟨Z1181,Z2700,(R (R Z4859 u36 36) u100 100),(R Z7173 u18 18)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R u26 Z2978 26),(R (R (R (R Z5771 u36 36) u42 42) u100 100) u106 106),(R u127 (R u79 Z1595 79) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1763 u97 97) u106 106),(R u127 Z3063 127),(R (R Z5817 u42 42) u106 106)⟩,⟨(R u65 Z447 65),(R (R Z2134 u97 97) u106 106),(R u127 Z3257 127),(R Z6228 u18 18)⟩,⟨(R u15 Z760 15),(R u113 Z2527 113),Z3668,(R (R Z6884 u18 18) u70 70)⟩,⟨(R u26 Z1298 26),Z2787,(R (R Z5177 u42 42) u106 106),(R (R Z7233 u18 18) u28 28)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1920 u97 97),Z3110,Z5853⟩,⟨(R u79 Z556 79),(R u12 Z2249 12),(R u127 Z3293 127),Z6548⟩,⟨Z917,(R u113 Z2575 113),Z3773,(R (R Z6977 u28 28) u70 70)⟩,⟨(R (R Z1445 u76 76) u84 84),Z2855,(R (R Z5668 u36 36) u100 100),(R Z7338 u28 28)⟩⟩,⟨⟨(R u65 Z237 65),(R u104 Z1962 104),(R u127 Z3152 127),(R (R Z6088 u70 70) u110 110)⟩,⟨(R u79 Z648 79),(R Z2345 u110 110),Z3434,Z6668⟩,⟨(R u22 Z1086 22),(R u113 Z2635 113),Z3874,(R Z7029 u70 70)⟩,⟨(R u94 Z1542 94),(R u49 Z2927 49),(R (R Z5757 u36 36) u100 100),(R Z7685 u28 28)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R u104 Z2070 104),(R Z3224 u110 110),(R Z6176 u18 18)⟩,⟨(R u15 Z728 15),(R u127 (R u79 Z2443 79) 127),Z3613,(R Z6751 u18 18)⟩,⟨(R u88 Z1228 88),(R u49 Z2717 49),(R (R Z5092 u36 36) u100 100),(R Z7186 u18 18)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R Z3014 u90 90) u106 106),(R (R Z5777 u36 36) u100 100),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1812 u97 97) u100 100),Z3085,(R (R Z5838 u42 42) u106 106)⟩,⟨Z459,Z2210,(R u63 Z3265 63),(R Z6248 u28 28)⟩,⟨(R u15 Z766 15),(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3699,(R (R (R Z6905 u18 18) u28 28) u70 70)⟩,⟨Z1375,(R Z2802 u86 86),(R (R Z5469 u36 36) u100 100),(R (R Z7237 u18 18) u28 28)⟩⟩,⟨⟨(R u65 Z129 65),Z1929,Z3114,Z5914⟩,⟨(R u12 Z580 12),(R (R (R Z2290 u76 76) u100 100) u106 106),(R u127 Z3298 127),Z6568⟩,⟨(R (R Z964 u81 81) u84 84),Z2594,Z3826,(R (R Z6981 u28 28) u70 70)⟩,⟨(R u94 Z1478 94),(R (R Z2883 u24 24) u40 40),(R (R Z5689 u42 42) u106 106),(R Z7431 u28 28)⟩⟩,⟨⟨Z262,(R Z2002 u40 40),Z3175,Z6112⟩,⟨Z669,Z2357,Z3455,Z6684⟩,⟨(R Z1153 u24 24),(R Z2668 u36 36),Z3881,(R (R Z7041 u18 18) u28 28)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R u113 Z2946 113),(R (R (R (R Z5761 u36 36) u42 42) u100 100) u106 106),(R Z7744 u110 110)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R u104 (R Z2077 u100 100) 104),(R u63 Z3238 63),(R Z6194 u18 18)⟩,⟨(R u15 Z741 15),(R Z2475 u40 40),Z3618,(R Z6763 u18 18)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R u113 Z2732 113),(R (R (R (R Z5150 u36 36) u42 42) u100 100) u106 106),(R Z7197 u18 18)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z3018,(R (R Z5783 u36 36) u100 100),(R u94 (R u88 Z1643 88) 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13299 ok13299)
