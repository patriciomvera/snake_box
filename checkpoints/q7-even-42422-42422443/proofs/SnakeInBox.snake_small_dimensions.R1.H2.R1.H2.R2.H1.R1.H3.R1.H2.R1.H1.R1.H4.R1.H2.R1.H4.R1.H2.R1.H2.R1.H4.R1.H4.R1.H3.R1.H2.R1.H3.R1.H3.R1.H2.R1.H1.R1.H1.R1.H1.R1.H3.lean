import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29871 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 102816485367955) (lf 810733699665920028) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327403610133) (lf 107764957872164) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306045013) (lf 13288128548) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 149534722342924) (lf 123156241842192) (lf 149534722342924) (lf 149534722342924)) (node (lf 1531963) (lf 113262583201856) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 13288333382) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 9002893911361545863218) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 864791194952532022) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 7527136372163099492404) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 9395699724) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 8117513251714218213436) (lf 3285391) (lf 3285391))) (node (node (lf 4362346513) (lf 1080987068958376032) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468941) (lf 1008918473160163404) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429788193594314408036) (lf 7748479269057321205780) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 129756868477016) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 33538661834789) (lf 9150566931048665137180) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415315) (lf 12819185706) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706416615604) (lf 1062970465587003428) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013756563) (lf 89620667662364) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109979) (lf 113263388508236) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718491165) (lf 14967046232) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658419772) (lf 103361072824376) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663780156267462668) (lf 1008913531397734458) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 1008905279020630068) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 8117477196528920117260) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 118760409858116) (lf 3293461) (lf 3293461))) (node (node (lf 1315079680977813508) (lf 688144) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8707854107422429315212) (lf 1117012562409111636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 118757188632596) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 9003002018643323879512) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11476787339) (lf 3309941) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 11677958190) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769431) (lf 1099000916571226162) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 1098987168514752550) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925139) (lf 1597512) (lf 12147925139) (lf 12147925139)) (node (lf 68723570810909) (lf 16643981396) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 1004421478253002834) (lf 778319) (lf 778319)) (node (lf 2105567) (lf 14093533240) (lf 2105567) (lf 2105567))) (node (node (lf 8117288054694580748428) (lf 112155823800355) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745223) (lf 963875879145504832) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 801722100888141844) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 1062957271447568452) (lf 3162407) (lf 3162407))) (node (node (lf 10994736881380117200906) (lf 5637734416) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728595) (lf 891817738975625228) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1098959680724336660) (lf 1974385) (lf 1974385)) (lf 3359055))) (node (node (node (lf 10470137994) (lf 3359103) (lf 10470137994) (lf 10470137994)) (node (lf 65424633258007) (lf 112162400469046) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626206978123) (lf 12819333180) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955257345633878072) (lf 118758665027626) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319061) (lf 16644333688) (lf 1319061) (lf 1319061)) (node (lf 1581247) (lf 6715425586424339398702) (lf 1581247) (lf 1581247)) (node (lf 1153045214564909216) (lf 7748299120674179547148) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034801) (lf 7748515319844572790844) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 119857706909780) (lf 1319067) (lf 1319067)) (node (lf 120410282221707) (lf 113258019799112) (lf 120410282221707) (lf 120410282221707)) (node (lf 7181262891) (lf 93468420816916) (lf 7181262891) (lf 7181262891)) (node (lf 3424565) (lf 13556842570) (lf 3424565) (lf 3424565))) (node (node (lf 16040452239) (lf 95667980976156) (lf 16040452239) (lf 16040452239)) (node (lf 8929206034056095482002) (lf 1004410478975811604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 6979780644) (lf 16577896691) (lf 16577896691)) (lf 3473751)))) (node (node (node (node (lf 90119) (lf 3490145) (lf 90119) (lf 90119)) (node (lf 133602945163411) (lf 864776895999770652) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 1826852) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676557187077582389332) (lf 14093533220) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1204243) (lf 13087506460) (lf 1204243) (lf 1204243)) (node (lf 67623924949035) (lf 131954281152576) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605909) (lf 13556768842) (lf 68725718605909) (lf 68725718605909)) (node (lf 1130536563082215610) (lf 115460666966066) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 8043618171440365453450) (lf 107214598209590) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 8265006135112823734324) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 103363488743436) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 8707836083671761879100) (lf 3244301) (lf 3244301))) (node (node (lf 12953329821) (lf 131954482577520) (lf 12953329821) (lf 12953329821)) (node (lf 112713566560397) (lf 8265123241897275113548) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788193594314358860) (lf 7748515297854340235284) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3440961) (lf 134155183489116) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3342701) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412517) (lf 98967723868206) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 105014769811498) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 1099008059235991588) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 11677491246) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029082) (lf 123158993305676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977997) (lf 1564776) (lf 123709890977997) (lf 123709890977997)) (node (lf 1056887) (lf 13153894456) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186381) (lf 105564055699520) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768226848834) (lf 864791188845625398) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906676933) (lf 118756651761676) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 134153572876356) (lf 3473693) (lf 3473693))) (node (node (lf 10773348927598900822020) (lf 16643981328) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 61028197556239) (lf 9150666042126304673878) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449927727) (lf 134150351650836) (lf 7449927727) (lf 7449927727)) (lf 3375433))) (node (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 12080185396) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426865737) (lf 111063492804664) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528440393785) (lf 14764703782) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 103916399665309) (lf 136353804124246) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827023) (lf 1099000918718709842) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 15838576696) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615890572) (lf 1008918479804039244) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1477237858288345156) (lf 963875879145603136) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 13282196226605860044900) (lf 891794094777729044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3244331) (lf 115462009143366) (lf 3244331) (lf 3244331))) (node (node (lf 129205167022219) (lf 981897974504865808) (lf 129205167022219) (lf 129205167022219)) (node (lf 102158438020456222141603906) (lf 945860934504169484) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657395039200723052) (lf 11408850980) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539279))) (node (node (node (lf 13691486349) (lf 3473791) (lf 13691486349) (lf 13691486349)) (node (lf 104465887019158) (lf 131953610063926) (lf 104465887019158) (lf 104465887019158)) (node (lf 104576584825608357357895706) (lf 1004413780731969604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754200477940) (lf 134151828045866) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 118757994446996) (lf 918841538044854318) (lf 118757994446996) (lf 118757994446996)) (node (lf 1581121) (lf 9150404811357684154414) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 882782497342259212) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 108864268189756) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269911) (lf 131954482479188) (lf 1269911) (lf 1269911)) (node (lf 8634058123378647646346) (lf 136347495596104) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726059) (lf 7305712375291212873748) (lf 15906726059) (lf 15906726059)) (node (lf 3522871) (lf 8707836091368343273546) (lf 3522871) (lf 3522871))) (node (node (lf 1974447) (lf 105563585773596) (lf 1974447) (lf 1974447)) (node (lf 48933972369429) (lf 14966489108) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 972880879511109668) (lf 16577880275) (lf 16577880275)) (lf 3293529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8929043885775664726162) (lf 85770229055516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 134155384815652) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676543674628493180980) (lf 15838576676) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570256915) (lf 864780749122306076) (lf 5570256915) (lf 5570256915)) (node (lf 103916399648939) (lf 13825065032) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 1004423676739420234) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889558125) (lf 129754318340146) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537319477261) (lf 1008913531129298998) (lf 33537319477261) (lf 33537319477261)) (node (lf 46734412128261) (lf 98961684234292) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 7748515293456293724172) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 1098981670956892220) (lf 3375377) (lf 3375377))) (node (node (lf 15101075617) (lf 11677319184) (lf 15101075617) (lf 15101075617)) (node (lf 130306960629957) (lf 1117004866096398412) (lf 130306960629957) (lf 130306960629957)) (node (lf 131957302051044) (lf 8707745989688981749780) (lf 131957302051044) (lf 131957302051044)) (node (lf 3547567) (lf 8117540285406610391122) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 64325524332597) (lf 11677532206) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061571222) (lf 882810542271004722) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130803) (lf 134148203675686) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738222026805) (lf 123159127523406) (lf 35738222026805) (lf 35738222026805)) (node (lf 123160135155916) (lf 15839256684) (lf 123160135155916) (lf 123160135155916)) (node (lf 1007727) (lf 1062957271447273528) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638221) (lf 105564056027200) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023109831) (lf 1116992771199664182) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 134149814779916) (lf 7449944167) (lf 7449944167)) (node (lf 3473695) (lf 8707809066472044118084) (lf 3473695) (lf 3473695))) (node (node (lf 10847144907794593103878) (lf 864790088797028368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339913230) (lf 1117015861212676192) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 8707809040083765051412) (lf 16175194319) (lf 16175194319)) (lf 3162443))) (node (node (node (lf 15944059559941) (lf 3219847) (lf 15944059559941) (lf 15944059559941)) (node (lf 134152566751380) (lf 117659824472116) (lf 134152566751380) (lf 134152566751380)) (node (lf 12691900407449987498068) (lf 778296) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528306077753) (lf 1098993765584617510) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1499287) (lf 14631067738) (lf 1499287) (lf 1499287)) (node (lf 864795044787683484) (lf 136354072559706) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12987084341976450695200) (lf 120959097700444) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 1098997064119550008) (lf 2023615) (lf 2023615))) (node (node (lf 778273) (lf 963883583041880142) (lf 778273) (lf 778273)) (node (lf 99740291233317385855918146) (lf 9150548936441364922432) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196226605860028488) (lf 990873288056274964) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3506479) (lf 129755660517446) (lf 3506479) (lf 3506479))) (node (node (lf 1053944578863022218) (lf 123151745450000) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222074355730) (lf 1099000914021089292) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541484) (lf 882803388063301668) (lf 140753663541484) (lf 140753663541484)) (lf 3277139))) (node (node (node (lf 5301739535) (lf 13086916643) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558581) (lf 12482838586) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733373595) (lf 14966882372) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754200461528) (lf 11945836594) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 6107144219) (lf 1008913530592428078) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 6863008549512073887796) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 106994141370981130044981282) (lf 1098955282677268492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 7969903270327254335548) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237135) (lf 981902379597906006) (lf 1237135) (lf 1237135)) (node (lf 59928551710789) (lf 1008926169741606984) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846250155) (lf 9002812830075578630164) (lf 16846250155) (lf 16846250155)) (node (lf 3359035) (lf 9003074068540780544074) (lf 3359035) (lf 3359035))) (node (node (lf 32439284441139) (lf 10469670940) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 105013293416468) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 909834881834975268) (lf 16309182643) (lf 16309182643)) (lf 3490139)))) (node (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 33538930286643) (lf 918820094212669468) (lf 33538930286643) (lf 33538930286643)) (node (lf 103366625961301253300994070) (lf 860285396771553322) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136355885498596) (lf 1098993765584617508) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 12013707411) (lf 981874339434151964) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 15033172040) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057693) (lf 14093639762) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366077) (lf 1098976173398753330) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 918841538850160698) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681115943859833552900) (lf 918833285667848244) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 9002893890470824935436) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 8117477227315245695044) (lf 3490065) (lf 3490065))) (node (node (lf 352291) (lf 12885426192) (lf 352291) (lf 352291)) (node (lf 1062970472097464516) (lf 981902372551442516) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 131957302001868) (lf 891794097059708948) (lf 131957302001868) (lf 131957302001868)) (node (lf 3260741) (lf 8707854110164899299410) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 117659421818926) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348821) (lf 14966734898) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880279) (lf 945863679390810150) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981059645083369476) (lf 13087752250) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723570860061) (lf 14362001492) (lf 68723570860061) (lf 68723570860061)) (node (lf 123160135041180) (lf 16376127604) (lf 123160135041180) (lf 123160135041180)) (node (lf 115457138689183988937637950) (lf 108858631045176) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572181645) (lf 123158389325896) (lf 121506572181645) (lf 121506572181645)) (node (lf 126458200121538) (lf 963872580610621498) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449927751) (lf 9002983962463372509196) (lf 7449927751) (lf 7449927751)) (node (lf 3227941) (lf 9002983993249698086980) (lf 3227941) (lf 3227941))) (node (node (lf 58827831894059) (lf 105558753935376) (lf 58827831894059) (lf 58827831894059)) (node (lf 999912930287337614) (lf 860280996711710732) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 8707836061681529323540) (lf 16040911055) (lf 16040911055)) (lf 3293515))) (node (node (node (lf 9887797112474236461066) (lf 3441021) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 31339772796967) (lf 136351522422836) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711950553) (lf 12818645048) (lf 16711950553) (lf 16711950553)) (node (lf 113643749955258445950943288) (lf 1098971775351849002) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 16107044899) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 15033401440) (lf 532543) (lf 532543)) (node (lf 1153045214564942040) (lf 666609713080860684) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067577) (lf 134148204068920) (lf 8658067577) (lf 8658067577))) (node (node (lf 188431) (lf 1080977173353726030) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 1116998269026631744) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 882786895388786708) (lf 7315742795) (lf 7315742795)) (node (lf 3227955) (lf 9003002008747719229510) (lf 3227955) (lf 3227955))) (node (node (lf 11142328850567594852366) (lf 119855089664016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970954113218) (lf 105013293023252) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 1098976173398310948) (lf 7852679219) (lf 7852679219)) (lf 3424597))) (node (node (node (lf 13892706443) (lf 105564055535632) (lf 13892706443) (lf 13892706443)) (node (lf 1405158271937331252) (lf 136351925076026) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 9224371956933029675162) (lf 1004421477313478724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 103366038880306) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 918841538447507508) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 8264961099116549947444) (lf 1597507) (lf 1597507)) (node (lf 1876163) (lf 97865930522636) (lf 1876163) (lf 1876163)) (node (lf 1157561459784024256) (lf 12617318460) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 8191210140627507527822) (lf 1008926174237950042) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710733) (lf 136347764326472) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722712141) (lf 945837291111645204) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506491) (lf 129756465823826) (lf 3506491) (lf 3506491))) (node (node (lf 92487031301390908245950482) (lf 131951865233436) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672078421) (lf 122606955348004) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329415221) (lf 990899676335603748) (lf 68727329415221) (lf 68727329415221)) (lf 3277149))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 133603213615283) (lf 810733700471226396) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327672045637) (lf 122608700391460) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305913909) (lf 1098987168514752548) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1224996691971784716) (lf 10939760656) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33539064487979) (lf 12885590080) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 14966898758) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 108863597101106) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 100066497462326) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 7600923348458071916596) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 990868890009927692) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 9002956967253887303740) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 1117015865977405536) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285601153092) (lf 1117004865827668044) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429734148749317144652) (lf 9002857866071852417044) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3350935) (lf 134154915053656) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 33538661834773) (lf 9150593952646429409308) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311441748119) (lf 11409285162) (lf 119311441748119) (lf 119311441748119)) (node (lf 136355885383860) (lf 1098999263142838308) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 14161240211) (lf 107212853706780) (lf 14161240211) (lf 14161240211)) (node (lf 138001260044443) (lf 13690896460) (lf 138001260044443) (lf 138001260044443)) (node (lf 105181121531399715726983244) (lf 14764728412) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792889672658288700) (lf 1098981670956531768) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736230924) (lf 102265521143866) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 98964368687156) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 8707773006888699510796) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 120959433146436) (lf 3326229) (lf 3326229))) (node (node (lf 1315106070263537698) (lf 14362001424) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1062970472097415308) (lf 1117015860944044116) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584210991) (lf 120956211920916) (lf 7584210991) (lf 7584210991)) (node (lf 3227975) (lf 1098997064119681112) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13624270987) (lf 3342709) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 100067638165556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426882121) (lf 122608163455032) (lf 66526426882121) (lf 66526426882121)) (node (lf 9150697582724241866934) (lf 13556596774) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516339626131) (lf 13691543628) (lf 99516339626131) (lf 99516339626131)) (node (lf 11658900734477227950108) (lf 1015892) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1843423) (lf 1004423677276291154) (lf 1843423) (lf 1843423)) (node (lf 2105535) (lf 14496235576) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939732) (lf 112163272949836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745221) (lf 1116998268757803072) (lf 57730333745221) (lf 57730333745221)) (node (lf 135255904018630) (lf 81367618846740) (lf 135255904018630) (lf 135255904018630)) (node (lf 3211559) (lf 1098986069003403332) (lf 3211559) (lf 3211559))) (node (node (lf 102816082649227) (lf 117653516124176) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 909832137485139980) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 311332) (lf 62129856946281) (lf 62129856946281)) (lf 3440975))) (node (node (node (lf 112160656171146) (lf 3383707) (lf 112160656171146) (lf 112160656171146)) (node (lf 65424633159703) (lf 113261912113206) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398212635) (lf 12617244732) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775554777) (lf 120957688315946) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14563942549) (lf 16644595832) (lf 14563942549) (lf 14563942549)) (node (lf 1564859) (lf 7084360467899201519662) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 9002677717688710758412) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 7969876248729490063420) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 119859854393428) (lf 1319063) (lf 1319063)) (node (lf 129207314800843) (lf 117653516222536) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 801722101290909716) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 129755928952906) (lf 3359031) (lf 3359031))) (node (node (lf 131403384971407) (lf 98966515908636) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076883) (lf 891817739512496148) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846332147) (lf 129749620293668) (lf 16846332147) (lf 16846332147)) (lf 3490135)))) (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 133603213598867) (lf 963856087936204828) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400632852) (lf 122609640030244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389300) (lf 14496235556) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1543675923) (lf 878300893853155356) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 136352327729216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 14966931530) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084845) (lf 118759201898546) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1286173) (lf 963870386754863158) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8855301945472603127860) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 7969840193544191967244) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 9002983988851651575868) (lf 3260685) (lf 3260685))) (node (node (lf 15100813469) (lf 136350381604984) (lf 15100813469) (lf 15100813469)) (node (lf 130306960629963) (lf 981896877275037772) (lf 130306960629963) (lf 130306960629963)) (node (lf 132507057873101) (lf 7969876226739257507860) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473729) (lf 15838576744) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412501) (lf 100067235512366) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 1098983323848310826) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 97860293378086) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465171) (lf 13087653934) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150619963546) (lf 131955086458956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890977949) (lf 852063) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 945863679390810168) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230797) (lf 981890282822516800) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 864791189650931766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 120955675049996) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 7969939303522319876164) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 1015824) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339946054) (lf 9150593986731289870426) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449731119) (lf 7969939277134040809492) (lf 7449731119) (lf 7449731119)) (lf 3424585))) (node (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 112162266251316) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526963769417) (lf 122609103093816) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440295481) (lf 852006) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691175955) (lf 1335380) (lf 3691175955) (lf 3691175955)) (node (lf 106115557138589) (lf 14362312790) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843297) (lf 118760074444888) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 16375513144) (lf 2056383) (lf 2056383))) (node (node (lf 270363) (lf 1080976073842098252) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 1008911876090396736) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 9932406804) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309867) (lf 118760544075846) (lf 3309867) (lf 3309867))) (node (node (lf 837765199679471754) (lf 1008919572671741968) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102157552558725185994768402) (lf 972882532268441612) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200723048) (lf 1098971775351734308) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3162451))) (node (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 135252682399922) (lf 136351656640566) (lf 135252682399922) (lf 135252682399922)) (node (lf 121510733439179) (lf 13153894463) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284696) (lf 8117540263416377835562) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1269787) (lf 927848737299611694) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568160) (lf 9150449847353957941294) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942183) (lf 909804095509135372) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 7969885255928744820796) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269903) (lf 136352529055828) (lf 1269903) (lf 1269903)) (node (lf 8634058124478159274122) (lf 8322187336) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 97866467393556) (lf 16040943819) (lf 16040943819)) (node (lf 3178809) (lf 9002983996548232970314) (lf 3178809) (lf 3178809))) (node (node (lf 1974465) (lf 10469572636) (lf 1974465) (lf 1974465)) (node (lf 51132995625029) (lf 945860935041040404) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 990895278289027108) (lf 16577880243) (lf 16577880243)) (lf 3359067)))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 1204363) (lf 1204363)) (node (lf 8929061900174174208146) (lf 918820091528314908) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426915254343) (lf 516134) (lf 65426915254343) (lf 65426915254343)) (node (lf 112434676557187076642734132) (lf 16375513124) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648923) (lf 688200) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 1098989372571549770) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558109) (lf 134152364916786) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 51129505521677) (lf 1116992774085738550) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926681115943860034904130) (lf 963869282075738164) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 7969876222341210996748) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 108864805060676) (lf 3408145) (lf 3408145))) (node (node (lf 1335331) (lf 12080021520) (lf 1335331) (lf 1335331)) (node (lf 121509793800333) (lf 8855419053356566134862) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 9002893894868871446548) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3178821) (lf 8707836095766389784658) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 112161863598126) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 1004410480989077554) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 990895278289027110) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931262867980292) (lf 12215148598) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738222026781) (lf 131955220676686) (lf 35738222026781) (lf 35738222026781)) (node (lf 123160135155868) (lf 15838576735) (lf 123160135155868) (lf 123160135155868)) (node (lf 1007711) (lf 1098986069003108408) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682637) (lf 13086916680) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035945575865442498) (lf 1116992771199762486) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7986815079) (lf 7969939272735994298380) (lf 7986815079) (lf 7986815079)) (node (lf 3490079) (lf 9002956971651933814852) (lf 3490079) (lf 3490079))) (node (node (lf 10847144912192639614982) (lf 98964368424976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813078204559) (lf 1117024657305698416) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 9002956945263654748180) (lf 16175194287) (lf 16175194287)) (lf 3195211))) (node (node (node (lf 42333143965709) (lf 3375485) (lf 42333143965709) (lf 42333143965709)) (node (lf 1098981675319574676) (lf 119858847760436) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 136904298930391) (lf 1826872) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528305946681) (lf 1098999263142838310) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1761431) (lf 14631329882) (lf 1761431) (lf 1761431)) (node (lf 105565801365660) (lf 14630748250) (lf 105565801365660) (lf 105565801365660)) (node (lf 12987084341976450662432) (lf 129755190755432) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1958079) (lf 120953259130936) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 981897979403911246) (lf 221207) (lf 221207)) (node (lf 99739700883462732043010058) (lf 963875881695756352) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 81370840072212) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 134153707094086) (lf 3522863) (lf 3522863))) (node (node (lf 8633913991695749628042) (lf 136347495596048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 122605478903828) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 891810587452260388) (lf 1990771) (lf 1990771)) (lf 3293523))) (node (node (node (lf 3154239495) (lf 1335312) (lf 3154239495) (lf 3154239495)) (node (lf 66524279136309) (lf 12482936890) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003407855819) (lf 945863686705791044) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 972875381952938034) (lf 2056315) (lf 2056315))) (node (node (lf 3959644179) (lf 1080971124630487086) (lf 3959644179) (lf 3959644179)) (node (lf 12953559201) (lf 7084369478396991160372) (lf 12953559201) (lf 12953559201)) (node (lf 1892581) (lf 9395552268) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 115461338054716) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564823) (lf 1008923977362178134) (lf 1564823) (lf 1564823)) (node (lf 42336231399437) (lf 119855089664072) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 846758097833099284) (lf 15772246187) (lf 15772246187)) (node (lf 3391803) (lf 118761349382226) (lf 3391803) (lf 3391803))) (node (node (lf 63225878470707) (lf 117658213859356) (lf 63225878470707) (lf 63225878470707)) (node (lf 46734814781461) (lf 1062954525352886292) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 13153894436) (lf 2007157) (lf 2007157)) (lf 3539291)))) (node (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 31339638579237) (lf 1008892084881096732) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 105014769418282) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117027414004498612) (lf 990910671452045348) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161191059) (lf 1008895937198424092) (lf 14161191059) (lf 14161191059)) (node (lf 138001394393243) (lf 16107044936) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718556749) (lf 14966997074) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727329235005) (lf 12616958008) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 927843788759089210) (lf 51131384569869) (lf 51131384569869)) (node (lf 13691822274) (lf 8265060178308352278580) (lf 13691822274) (lf 13691822274)) (node (lf 7852630117) (lf 108861046964236) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 8707773037675025088580) (lf 3522833) (lf 3522833))) (node (node (lf 417827) (lf 589840) (lf 417827) (lf 417827)) (node (lf 990904631520952460) (lf 1008923970718318676) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 9002902902068126203924) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 9003002015344788996178) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10403029131) (lf 3178869) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299813) (lf 123156980039726) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106603593) (lf 990896933328093234) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880247) (lf 1098986069003108390) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371454885892) (lf 12886237248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738221977629) (lf 14630469716) (lf 35738221977629) (lf 35738221977629)) (node (lf 794719) (lf 16375513183) (lf 794719) (lf 794719)) (node (lf 2105595) (lf 13556596792) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730837) (lf 136352529055816) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575865442498) (lf 102262903570490) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7986798631) (lf 8707854071681992327180) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 990899677141106756) (lf 3260709) (lf 3260709))) (node (node (lf 10994520702000933650442) (lf 1008911876090232848) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1071978770998050958) (lf 860285394758287372) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911023) (lf 9002983966861419020308) (lf 16040911023) (lf 16040911023)) (lf 3342667))) (node (node (node (lf 9887797112474035109892) (lf 3473789) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 65424767508531) (lf 12080611380) (lf 65424767508531) (lf 65424767508531)) (node (lf 136354476007638) (lf 129755190755384) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643749955258445950812216) (lf 107763548586026) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237141) (lf 16107462768) (lf 1237141) (lf 1237141)) (node (lf 516155) (lf 136355548954736) (lf 516155) (lf 516155)) (node (lf 1013431976714764448) (lf 666609714423037964) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067569) (lf 1099008059235991608) (lf 8658067569) (lf 8658067569))) (node (node (lf 778263) (lf 113260637421646) (lf 778263) (lf 778263)) (node (lf 120410416455883) (lf 112155823800392) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742763) (lf 9932423188) (lf 7315742763) (lf 7315742763)) (node (lf 3277107) (lf 115462277578826) (lf 3277107) (lf 3277107))) (node (node (lf 11142328850567594819598) (lf 1117015860944044048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 981902380672499858) (lf 122605479067668) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 103358120001572) (lf 7986896947) (lf 7986896947)) (lf 3359063))) (node (node (node (lf 13892968591) (lf 10939432976) (lf 13892968591) (lf 13892968591)) (node (lf 11511308769138242404404) (lf 12483264570) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 9224371956933029609626) (lf 1004423676336767044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 8117414167024857743410) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550643867) (lf 107214463991860) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 7084387492795500675124) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 846753699786588172) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 129754989428796) (lf 3162371) (lf 3162371))) (node (node (lf 2214830097) (lf 1008926176385433690) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468997) (lf 927853679062138956) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930661) (lf 990873288056438804) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522875) (lf 134154512400466) (lf 3522875) (lf 3522875))) (node (node (lf 92487031319405306755432466) (lf 136349911810076) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076821) (lf 122607492284452) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867109) (lf 107759119400996) (lf 68727597867109) (lf 68727597867109)) (lf 3293533))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 133602810945683) (lf 837755298235498524) (lf 133602810945683) (lf 133602810945683)) (node (lf 51132995510293) (lf 1564708) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329300533) (lf 13556596772) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 149535729000462) (lf 13087244304) (lf 149535729000462) (lf 149535729000462)) (node (lf 67624059232299) (lf 117660629778496) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555816989) (lf 1004423676470984774) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 9002902918560800620594) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 918841538581725238) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 864790090139303988) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1062926485121597452) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 8117540273311982485564) (lf 3318163) (lf 3318163))) (node (node (lf 6510092321) (lf 123156242071648) (lf 6510092321) (lf 6510092321)) (node (lf 121509793849541) (lf 112158508220492) (lf 121509793849541) (lf 121509793849541)) (node (lf 13429788193594314408012) (lf 7305793440084505690132) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3375425) (lf 14764802140) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 2483200005) (lf 2483200005)) (node (lf 64325524299827) (lf 1008892086760243228) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804250415303) (lf 14966669354) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 129749620686884) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 11677319203) (lf 14161436819) (lf 14161436819)) (node (lf 7010609527555859234970) (lf 117661435084876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 105180088500219139439820828) (lf 14967079004) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852675792889672121417788) (lf 891820483057057848) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86322065875085) (lf 107214866972730) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687948871) (lf 8265105214304626065460) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 9002920912068589207564) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 13154189380) (lf 3375389) (lf 3375389))) (node (node (lf 1315106069256880132) (lf 15033171984) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 123153624596564) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 9932963860) (lf 7449960527) (lf 7449960527)) (node (lf 3260743) (lf 9003074078436385194076) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11476885643) (lf 3252619) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995733) (lf 102266661453876) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287332425) (lf 107764957872184) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 14093533222) (lf 2039929) (lf 2039929))) (node (node (lf 12147990677) (lf 13691805772) (lf 12147990677) (lf 12147990677)) (node (lf 106115557187765) (lf 123159664394326) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827035) (lf 115461539561554) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 14764703800) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615939724) (lf 963882483530252364) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1477229061188665412) (lf 105561438355520) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 66528037642343) (lf 846758097832935444) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 9003074065242245660740) (lf 3309863) (lf 3309863))) (node (node (lf 129205167055019) (lf 136347495497744) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026216531) (lf 12818939916) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084186217) (lf 93462246801444) (lf 70926084186217) (lf 70926084186217)) (lf 3457359))) (node (node (node (lf 13691363466) (lf 3408255) (lf 13691363466) (lf 13691363466)) (node (lf 93696104730989123407855654) (lf 12214501430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 105015977771068) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141303956283609) (lf 11409358890) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1777813) (lf 1335420) (lf 1777813) (lf 1777813)) (node (lf 1564855) (lf 810743596075876398) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 801717702841630732) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 882808888037507132) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 123156241842260) (lf 1319055) (lf 1319055)) (node (lf 8634058124478226456770) (lf 119852807913544) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846266603) (lf 6936777493816350752788) (lf 16846266603) (lf 16846266603)) (node (lf 3408183) (lf 134153975529546) (lf 3408183) (lf 3408183))) (node (node (lf 1071961176664260750) (lf 100066027552796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369477) (lf 12819005460) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 134148203675684) (lf 16443662547) (lf 16443662547)) (lf 3211609)))) (node (node (node (node (lf 155659) (lf 3539297) (lf 155659) (lf 155659)) (node (lf 6863008549520194945170) (lf 1008892084880998428) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762974726248130400518164) (lf 12818645028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434676557187077582258228) (lf 14764703780) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 3422724115) (lf 878301993364799516) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 12885917760) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 1004418179181199434) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084829) (lf 120958225186866) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 15944730714125) (lf 963877534855512118) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 864790092823658548) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990819) (lf 7453367388276404027404) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 990895279094595644) (lf 3293453) (lf 3293453))) (node (node (lf 1581217) (lf 10469212176) (lf 1581217) (lf 1581217)) (node (lf 121509793849485) (lf 9150593979034708475980) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057823949) (lf 8117450179329202356244) (lf 132507057823949) (lf 132507057823949)) (node (lf 3506497) (lf 16375513192) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 3375473) (lf 2617434119) (lf 2617434119)) (node (lf 33538930286629) (lf 102266258800686) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116164759) (lf 122607492333618) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986798647) (lf 11945787430) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190509587) (lf 12080930868) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227823600260169882) (lf 136353133035596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733389981) (lf 1826920) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056863) (lf 990899676335603768) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730843) (lf 1008911880586788928) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217785703672605851654) (lf 8265006136212335362102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134156258156740) (lf 9396092940) (lf 134156258156740) (lf 134156258156740)) (node (lf 3522845) (lf 8117513256112264724548) (lf 3522845) (lf 3522845))) (node (node (lf 56628540137479) (lf 819754091852234768) (lf 56628540137479) (lf 56628540137479)) (node (lf 12322848423038629232654) (lf 1117012562677792858) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194347) (lf 8117513229723985657876) (lf 16175194347) (lf 16175194347)) (lf 3457353))) (node (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 103366241173652) (lf 113261777895476) (lf 103366241173652) (lf 103366241173652)) (node (lf 103972048137830297584173128) (lf 516152) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 70926621122617) (lf 15838576678) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5838921751) (lf 1597524) (lf 5838921751) (lf 5838921751)) (node (lf 864795044787683484) (lf 123159932829786) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12987084341976450695256) (lf 1098997069152944216) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023663) (lf 1098993765584617528) (lf 2023663) (lf 2023663))) (node (node (lf 270359) (lf 112163273277516) (lf 270359) (lf 270359)) (node (lf 50033081294923) (lf 1116998268757901376) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004680) (lf 945837291111481364) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3326251) (lf 120959567364166) (lf 3326251) (lf 3326251))) (node (node (lf 1053944579064422562) (lf 117653516222480) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438002440724053245970) (lf 990896930777956364) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 97860293378084) (lf 16175194349) (lf 16175194349)) (lf 3195219))) (node (node (node (lf 1140973575) (lf 3539327) (lf 1140973575) (lf 1140973575)) (node (lf 1107989974220161174) (lf 12214829110) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003542139091) (lf 13154902084) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905708437720) (lf 9003001993354556440618) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1946378259) (lf 107214061338670) (lf 1946378259) (lf 1946378259)) (node (lf 96718788228421268288241696) (lf 864786794288775214) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 9395535884) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 891816087292264508) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 10939760724) (lf 1564827) (lf 1564827)) (node (lf 1679437) (lf 1008923970718318664) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 7748434233061047418900) (lf 16040943787) (lf 16040943787)) (node (lf 3211577) (lf 8707854105766852788298) (lf 3211577) (lf 3211577))) (node (node (lf 16107700398) (lf 112160655638556) (lf 16107700398) (lf 16107700398)) (node (lf 64327672045651) (lf 972882532805312532) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 103361072824356) (lf 16846315731) (lf 16846315731)) (lf 3391835)))) (node (node (node (node (lf 1335435) (lf 3309923) (lf 1335435) (lf 1335435)) (node (lf 8929061901273685835922) (lf 8265060165114212745244) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106488855) (lf 1564710) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641320629) (lf 972892974139195428) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 107212853379100) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393267) (lf 14362001480) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057741) (lf 1099000918181838922) (lf 68725987057741) (lf 68725987057741)) (node (lf 70926889492541) (lf 8117540267814424346674) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537050976269) (lf 864793393975787578) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681079912863791333380) (lf 1008905279020531764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 8117450174931155845132) (lf 7852597349) (lf 7852597349)) (node (lf 3440913) (lf 111063828348996) (lf 3440913) (lf 3440913))) (node (node (lf 303139) (lf 12214255632) (lf 303139) (lf 303139)) (node (lf 130305886822541) (lf 8855446074954330406990) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957302051020) (lf 108861583835156) (lf 131957302051020) (lf 131957302051020)) (node (lf 3195205) (lf 9002984000946279481426) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033271307) (lf 3506545) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864357) (lf 113261375242286) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 12819251250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 891820483057057830) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 13087719478) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311931) (lf 136353267253326) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008927827197264028) (lf 15839518828) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 974959) (lf 13288128568) (lf 974959) (lf 974959))) (node (node (lf 121508719763613) (lf 117660831105096) (lf 121508719763613) (lf 121508719763613)) (node (lf 117661570228418) (lf 9150593966940080570422) (lf 117661570228418) (lf 117661570228418)) (node (lf 7047274567) (lf 9002956940865608237068) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 8117540277710028996676) (lf 3178789) (lf 3178789))) (node (node (lf 1400875) (lf 864791188308672528) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 860268902083624972) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 8117540251321749930004) (lf 16040943823) (lf 16040943823)) (lf 3244363))) (node (node (node (lf 9887580933094851559428) (lf 3391869) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134153036538004) (lf 123157382692916) (lf 134153036538004) (lf 134153036538004)) (node (lf 15101272279) (lf 118760074313784) (lf 15101272279) (lf 15101272279)) (node (lf 66527500640313) (lf 801734195918815274) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159251) (lf 15033720928) (lf 12282159251) (lf 12282159251)) (node (lf 103916332548252) (lf 131956428636256) (lf 103916332548252) (lf 103916332548252)) (node (lf 141302345474265) (lf 134153237332072) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445859000902036996286) (lf 1098999263142838328) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 981897981551394894) (lf 221199) (lf 221199)) (node (lf 99740291179273090748661770) (lf 9150593972437638709312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 1062930883167944724) (lf 7449976939) (lf 7449976939)) (node (lf 3162419) (lf 9002956972751445442630) (lf 3162419) (lf 3162419))) (node (node (lf 1433647) (lf 8322187280) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 860280997248581652) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255348851) (lf 11945787428) (lf 8255348851) (lf 8255348851)) (lf 3342675))) (node (node (node (lf 5301985295) (lf 1597456) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 123157785346106) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 1004418178778546244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 1062947375842525234) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107389979) (lf 107214061666350) (lf 6107389979) (lf 6107389979)) (node (lf 17248559293) (lf 819754093060210740) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 93467883945996) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 118759872987196) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826967) (lf 1117010368419266646) (lf 1826967) (lf 1826967)) (node (lf 59929625469003) (lf 1117015860944044104) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 882786895388934164) (lf 1941613) (lf 1941613)) (node (lf 3440955) (lf 120960372670546) (lf 3440955) (lf 3440955))) (node (node (lf 92484965266054652776169490) (lf 119857237147676) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135158293) (lf 1098983322371915796) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 945863679390810148) (lf 68727597867123) (lf 68727597867123)) (lf 3178845)))) (node (node (node (node (lf 106663500726410) (lf 3342697) (lf 106663500726410) (lf 106663500726410)) (node (lf 31339638579221) (lf 85770229153820) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215052822) (lf 882810541734133802) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136355885498548) (lf 118754235842596) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 16643981384) (lf 102816351084699) (lf 102816351084699)) (node (lf 51132995575837) (lf 14497079384) (lf 51132995575837) (lf 51132995575837)) (node (lf 68726792364093) (lf 972880879511109688) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280084) (lf 107214866645050) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15302435010) (lf 918833288352202804) (lf 15302435010) (lf 15302435010)) (node (lf 7315693637) (lf 111060070252556) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 9002920942854914785348) (lf 3178773) (lf 3178773))) (node (node (lf 1400995) (lf 13690830864) (lf 1400995) (lf 1400995)) (node (lf 1062962225558880396) (lf 1117010363385823316) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211051) (lf 111060607123476) (lf 7584211051) (lf 7584211051)) (node (lf 3342661) (lf 1098993765584797778) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11476770955) (lf 3195253) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299797) (lf 131953073193006) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882133) (lf 105015306682418) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 13288128550) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645553156100) (lf 13087801408) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 68723839311925) (lf 15033172052) (lf 68723839311925) (lf 68723839311925)) (node (lf 778331) (lf 16376389748) (lf 778331) (lf 778331)) (node (lf 2105591) (lf 1062960569982206008) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730829) (lf 13087244360) (lf 121508719730829) (lf 121508719730829)) (node (lf 48933166964805) (lf 918839882200711232) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 9003074034455920082956) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 8707854102468317904964) (lf 3309861) (lf 3309861))) (node (node (lf 10994736881380318601250) (lf 1116998268757737488) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998018190) (lf 105012756152332) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040714415) (lf 990873288862040084) (lf 16040714415) (lf 16040714415)) (lf 3391821))) (node (node (node (lf 9887797112474236461060) (lf 3506557) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 65424767508519) (lf 105565330604086) (lf 65424767508519) (lf 65424767508519)) (node (lf 1794139) (lf 134153237332024) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 108863060230186) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14563860629) (lf 16107044931) (lf 14563860629) (lf 14563860629)) (node (lf 516151) (lf 16107143280) (lf 516151) (lf 516151)) (node (lf 9445746397716005191840) (lf 7231790286609372577804) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067553) (lf 7305793462074738245692) (lf 8658067553) (lf 8658067553))) (node (node (lf 778255) (lf 113262784905294) (lf 778255) (lf 778255)) (node (lf 129206509478091) (lf 963882476215304264) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960491) (lf 945837291111497748) (lf 7449960491) (lf 7449960491)) (node (lf 3309875) (lf 118760812511306) (lf 3309875) (lf 3309875))) (node (node (lf 11745452175) (lf 123153624596496) (lf 11745452175) (lf 11745452175)) (node (lf 1089988771729391762) (lf 1004406080929234964) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 458788) (lf 7718199347) (lf 7718199347)) (lf 3408215))) (node (node (node (lf 113261375774858) (lf 13086916624) (lf 113261375774858) (lf 113261375774858)) (node (lf 1405189058262908980) (lf 12885491776) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 9224371956382669815962) (lf 107764958167108) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 9002857882564526833714) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 963877534721294388) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 837768492375031860) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 882782497342423052) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 134153036005436) (lf 3187075) (lf 3187075))) (node (node (lf 4362346525) (lf 119857707188314) (lf 4362346525) (lf 4362346525)) (node (lf 51132458639373) (lf 963882476215369804) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930637) (lf 1098959680723943444) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178813) (lf 120960775323736) (lf 3178813) (lf 3178813))) (node (node (lf 102816619602099) (lf 10469998620) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327403610181) (lf 14965735460) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 1062957271447273508) (lf 68727597867093) (lf 68727597867093)) (lf 3342685))))) (node (node (node (node (node (lf 286725) (lf 3473761) (lf 286725) (lf 286725)) (node (lf 102816619585683) (lf 864776895194464284) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 778276) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 1062960569982205988) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 149535729000460) (lf 10940022812) (lf 149535729000460) (lf 149535729000460)) (node (lf 32439015923739) (lf 123158187999296) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398294605) (lf 13557555274) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846119099) (lf 111062620389426) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 927848737836482614) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 7896071253637961613364) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 1098955282677432332) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 972880880585080892) (lf 3178765) (lf 3178765))) (node (node (lf 1319069) (lf 123158389555296) (lf 1319069) (lf 1319069)) (node (lf 130305886871749) (lf 8265105227498765598796) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429788191944845590604) (lf 107762072190996) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408193) (lf 129757136912476) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 4630683653) (lf 4630683653)) (node (lf 29140480991253) (lf 1116978477817331740) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441649815) (lf 945860936517435434) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147507) (lf 134148204068900) (lf 8121147507) (lf 8121147507))) (node (node (lf 7748434236364146507923) (lf 11678277678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 119860458373196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105181121531399715726917660) (lf 852031) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 114852675792886373586534460) (lf 909834881834975288) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506572230805) (lf 105564055601216) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834057990151) (lf 1008905280899776564) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 115458116829196) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 129755526299716) (lf 3391773) (lf 3391773))) (node (node (lf 10773348927598900822020) (lf 16107044880) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 61028197556295) (lf 1008923972597448790) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927759) (lf 129752305074196) (lf 7449927759) (lf 7449927759)) (node (lf 3293511) (lf 1099008059235991656) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624369291) (lf 3375481) (lf 13624369291) (lf 13624369291)) (node (lf 134702859460787) (lf 105565196386356) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526963769429) (lf 122608700391480) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440393833) (lf 14496235558) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 98966516703378) (lf 13825761358) (lf 98966516703378) (lf 98966516703378)) (node (lf 106115557187741) (lf 131955757547606) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827031) (lf 1098993770618060882) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 852024) (lf 2056431) (lf 2056431))) (node (node (lf 8117414155484147122316) (lf 981896882039767116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1477237858288345158) (lf 927847084676726848) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 66528037642313) (lf 882786895388770324) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162411) (lf 111063962566726) (lf 3162411) (lf 3162411))) (node (node (lf 129204361715851) (lf 113255335444496) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618214931) (lf 9396019212) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242088) (lf 909820588183601188) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490127))) (node (node (node (lf 112160656171146) (lf 3441023) (lf 112160656171146) (lf 112160656171146)) (node (lf 93696104730989123407855638) (lf 123157516910646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 891820491177246788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284696) (lf 129753781469226) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1777825) (lf 1597564) (lf 1777825) (lf 1777825)) (node (lf 1564847) (lf 7084369475098456277038) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 76969572335628) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 9002893916859104002108) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 123158389325908) (lf 1564833) (lf 1564833)) (node (lf 8634004080183119200394) (lf 123151745450056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 7231925398996240449556) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 9002956974950468698186) (lf 3424567) (lf 3424567))) (node (node (lf 1581231) (lf 102265050841116) (lf 1581231) (lf 1581231)) (node (lf 64327403610195) (lf 9932890132) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 12616957988) (lf 16443662515) (lf 16443662515)) (lf 3277145)))) (node (node (node (node (lf 548883) (lf 3162467) (lf 548883) (lf 548883)) (node (lf 8929061901273753084066) (lf 1116978477548503068) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761367) (lf 129757338239012) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 852004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570207763) (lf 837759151358033948) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124557991190806554) (lf 13690830920) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555767885) (lf 1004421477716131914) (lf 53332555767885) (lf 53332555767885)) (node (lf 68727732019293) (lf 11946229810) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 18143888187405) (lf 981891933365026870) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 918833285130944564) (lf 55531042086981) (lf 55531042086981)) (node (lf 8929278100447367282850) (lf 107761535320076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 9003002003250161090620) (lf 3326221) (lf 3326221))) (node (node (lf 1843361) (lf 85767544340496) (lf 1843361) (lf 1843361)) (node (lf 130305886871693) (lf 1008918475039309900) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 882786897804951572) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3522881) (lf 134156257230956) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 4765048839) (lf 4765048839)) (node (lf 33538930286613) (lf 105564793733166) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 1004406082942500914) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986667575) (lf 458790) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509573) (lf 12080144436) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548349) (lf 13825114190) (lf 1548349) (lf 1548349)) (node (lf 123709890863261) (lf 15838576703) (lf 123709890863261) (lf 123709890863261)) (node (lf 1007735) (lf 107759119401016) (lf 1007735) (lf 1007735))) (node (node (lf 88521223348365) (lf 1116998271643877440) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 864791192335286326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 129751768203276) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 945863680867319876) (lf 3359007) (lf 3359007))) (node (node (lf 10847144912193109418018) (lf 837768490630152208) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12322920488879339945998) (lf 1080987064193646688) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 945837292588253204) (lf 16175194343) (lf 16175194343)) (lf 3490121))) (node (node (node (lf 15944059559947) (lf 3187075) (lf 15944059559947) (lf 15944059559947)) (node (lf 134153036538034) (lf 12080283700) (lf 134153036538034) (lf 134153036538034)) (node (lf 12691792317210438565960) (lf 1564728) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528306077785) (lf 16375513126) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237139) (lf 14362894422) (lf 1237139) (lf 1237139)) (node (lf 105565801365684) (lf 131956025983066) (lf 105565801365684) (lf 105565801365684)) (node (lf 106390194929471084095537184) (lf 1099000919121363032) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 118754235842616) (lf 2023647) (lf 2023647))) (node (node (lf 270351) (lf 113262784577614) (lf 270351) (lf 270351)) (node (lf 58829979639883) (lf 105561438453824) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044872) (lf 972858889278357524) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359023) (lf 13288407110) (lf 3359023) (lf 3359023))) (node (node (lf 1053937981793255562) (lf 119852807913488) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020455122562727954) (lf 1098983321835044876) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 846774590507466788) (lf 17248952557) (lf 17248952557)) (lf 3227987))) (node (node (node (lf 3154255887) (lf 1335363) (lf 3154255887) (lf 3154255887)) (node (lf 135252682399894) (lf 105565599039546) (lf 135252682399894) (lf 135252682399894)) (node (lf 138003542139083) (lf 13154115652) (lf 138003542139083) (lf 138003542139083)) (node (lf 140754200477912) (lf 846774590507515954) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 3959660571) (lf 963877534318641198) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 963865983540854830) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942147) (lf 1062926485121433612) (lf 942147) (lf 942147)) (node (lf 17249018081) (lf 111063291478076) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826971) (lf 13087244372) (lf 1826971) (lf 1826971)) (node (lf 51132458688581) (lf 1117010363385823304) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250187) (lf 801722104512135188) (lf 16846250187) (lf 16846250187)) (node (lf 3277113) (lf 9003002010946742485066) (lf 3277113) (lf 3277113))) (node (node (lf 1466419) (lf 113260167282716) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 990896931314827284) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 1098981670956531748) (lf 16846315699) (lf 16846315699)) (lf 3440987)))) (node (node (node (node (lf 1597579) (lf 3342691) (lf 1597579) (lf 1597579)) (node (lf 1482805) (lf 9150503880653881835548) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 778278) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641205941) (lf 990907372917112868) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 14630469704) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555702301) (lf 14094426194) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727329366109) (lf 9003001997752602951730) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 107214866546746) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681115941660810297348) (lf 98964368588852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 8707745985290935238668) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 7969903274725300846660) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 12482723856) (lf 319523) (lf 319523)) (node (lf 130306960629901) (lf 1117005965608026190) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307833233612) (lf 7969885233938512265236) (lf 130307833233612) (lf 130307833233612)) (node (lf 3227973) (lf 990907373722501202) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033517067) (lf 3539313) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 11677630510) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 11946156082) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 13153894438) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981059645553156114) (lf 12483584058) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 68723570860085) (lf 13825441870) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510666272924) (lf 16375513151) (lf 121510666272924) (lf 121510666272924)) (node (lf 909407) (lf 990900775847247928) (lf 909407) (lf 909407))) (node (node (lf 103914386137229) (lf 119859854393416) (lf 103914386137229) (lf 103914386137229)) (node (lf 126457663250626) (lf 864793388674187322) (lf 126457663250626) (lf 126457663250626)) (node (lf 7047274535) (lf 8707836057283482812428) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 8707836088069808390212) (lf 3195173) (lf 3195173))) (node (node (lf 32438747488267) (lf 1116992771199516688) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998051014) (lf 122604942032908) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943791) (lf 972858890352525332) (lf 16040943791) (lf 16040943791)) (lf 3260747))) (node (node (node (lf 9887797105876965343236) (lf 3416479) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1499191) (lf 131953475846196) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 120959097602104) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950943320) (lf 11408965674) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642899) (lf 15033983072) (lf 14429642899) (lf 14429642899)) (node (lf 105565801316508) (lf 136354475212896) (lf 105565801316508) (lf 105565801316508)) (node (lf 141302345474209) (lf 1099008064269221996) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105473) (lf 129749620686904) (lf 2105473) (lf 2105473))) (node (node (lf 778267) (lf 1008919579315667022) (lf 778267) (lf 778267)) (node (lf 99740291233316286277107722) (lf 1008911877969543232) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255283307) (lf 1098959680723779604) (lf 8255283307) (lf 8255283307)) (node (lf 3195187) (lf 9002983994349209714758) (lf 3195187) (lf 3195187))) (node (node (lf 61026049810471) (lf 1008926169741606928) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361344659) (lf 860285395295158292) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679251) (lf 97863514603556) (lf 7852679251) (lf 7852679251)) (lf 3391829))) (node (node (node (lf 11745222795) (lf 102265520603152) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023605) (lf 131953878499386) (lf 66524816023605) (lf 66524816023605)) (node (lf 8191345281055680184474) (lf 972885284470063172) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 1098976173398360114) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361555) (lf 878301994975412276) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151776) (lf 819754093865517108) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990885) (lf 801717703244398604) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 120958896275516) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564815) (lf 117660831416406) (lf 1564815) (lf 1564815)) (node (lf 51132458688525) (lf 123153624596552) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930667) (lf 9932570644) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473723) (lf 14093713490) (lf 3473723) (lf 3473723))) (node (node (lf 92487031319406406334308386) (lf 123155772080156) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133264076869) (lf 1099000914557960212) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329415253) (lf 972885277557686308) (lf 68727329415253) (lf 68727329415253)) (lf 3244381)))) (node (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864371) (lf 8265105201110486532124) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748167) (lf 11409023018) (lf 119311441748167) (lf 119311441748167)) (node (lf 1117027414004498612) (lf 1098997064119549988) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109995) (lf 1015880) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718556701) (lf 14496292952) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419804) (lf 990895278289027128) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280076) (lf 963877535123947578) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125358017388738) (lf 963869282075836468) (lf 125358017388738) (lf 125358017388738)) (node (lf 7315693605) (lf 7969903243938975268876) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 115461874925636) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 13825064976) (lf 1466531) (lf 1466531)) (node (lf 1062970472097464460) (lf 1008926169741606996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211047) (lf 115458653700116) (lf 7584211047) (lf 7584211047)) (node (lf 3162439) (lf 8707854113463434182744) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13624254603) (lf 3277173) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 136351119769646) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 1062954527366152242) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 945864778902454310) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 1335368) (lf 10537312403) (lf 10537312403)) (node (lf 68723839311901) (lf 16107044948) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 972892981051457618) (lf 778327) (lf 778327)) (node (lf 2105583) (lf 1098989367538040888) (lf 2105583) (lf 2105583))) (node (node (lf 6936696433977169445004) (lf 927853686511222860) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 105558754000960) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 765693303332306964) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 9003002007648207601732) (lf 3326245) (lf 3326245))) (node (node (lf 10994736874783047434250) (lf 112155286896656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092016033906830) (lf 882810539720867852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 9003001981259928535060) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490125))) (node (node (node (lf 112710479093899) (lf 3539325) (lf 112710479093899) (lf 112710479093899)) (node (lf 30239992635415) (lf 12214403126) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 1004410481660166204) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 111062083518506) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1777815) (lf 16107724912) (lf 1777815) (lf 1777815)) (node (lf 516143) (lf 16644014200) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 81373255860236) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 107764756545596) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 117660831105108) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813212455051) (lf 1117004865827602504) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255266859) (lf 1098959680723795988) (lf 8255266859) (lf 8255266859)) (node (lf 3375413) (lf 120959835799626) (lf 3375413) (lf 3375413))) (node (node (lf 16040452267) (lf 136347764326416) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970752647314) (lf 882810540257738772) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 111830139851395719213236274) (lf 120952453529636) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3424599))) (node (node (node (lf 1224996691971784716) (lf 119857706909712) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1405189058732695604) (lf 112163071557696) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1810525) (lf 1099000917779185732) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 107764085456946) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 1008913530995081268) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 864790089333997620) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 909804095509299212) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 7969939299124273365052) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 119859854671962) (lf 6509830173) (lf 6509830173)) (node (lf 59928551661581) (lf 981896874993287244) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623630630988) (lf 103364025614356) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3244349) (lf 14496366680) (lf 3244349) (lf 3244349))) (node (node (lf 100617462112403) (lf 6715425576528734748700) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972254741) (lf 122608163455012) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867061) (lf 1098986069003108388) (lf 68727597867061) (lf 68727597867061)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p29871 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11e6262847888ef131423b447b898a11ea758c3071d61136e26184da89b3130c26c44df8986137a842c309210941f60ce907c8293067c0a44ffd85ca3ff2857c027062d42b627f861a8fc7202c3f1476790961d9a6afc08d1ca135666ac8d5ea157077402081cea1531c844204fcf8a523f3a853c07700390c5e17d83169c730b9431b80d104d936ae25d86eb099d35766ae83e708020ff46c44d5d9aba0fd41f88d8a9abb36ac2048f2a87bb0c241ee4d599ab235742048e389ab30fd41f88d58a14b03bc08e50a387ea3cb2850c40907ea3cba84fc6e3097e385c1e187eb0fda218c42b88010fba417c0a6841aa13b05fc406811d0e5b1e44396508f830a423a70bc0f50cfa0f0c2334df99c2e37d46a383ef1bf1134e25d84d2a137131c261845aa13316bc2d6850ea12f0b940688268a12b12ec371905f0cae424e402884990962122692c37106fe3492846cd931e720fa479950679b7e3cfc1f98f9a9ca30bec01380b920ce0c5a1eec5f107b938ee84689fa9abf357c72883f31c7542466c18f0307e63b9a1eec0a507b9423e25d86eb099e40a4177508d95160acc53c42a985c60aa23a6c55b006613c40df88170f061d32845c18702d2050a844c09b07bd421e10a801d0386040c1555085898a131c1ec41f9833607e2841cac907862b42840c30901360f7270bce171a9a0fac6a84e17880a0fcc70b4fdb86120f723a7cfdb0e9d41fe03781da85570b8c155414581f6051283ec5730092074269dc6d90bfe1a8a383c7071a2d348e28b854c8377066401981ba9a4316ec2db850e9a2f066401981c089c31bcc2704d0d9a1a345c68a83711a75345e6868d2106de345a690c3751a1b348c690837b1a191c1e7e98706a0f71b1435d866ea0f31b6c351507781a610c283ac2e30bc6179c1564f3d86ee0dcc79e5073804641ba838c199006e0702837c51d06311d1e1bf851d0ab60bec0cc8033004607043a383188f371ffc3cd506d811e009411f83f51fda41ae7f380b88e431ffc39050698a4e186a833c79d0e471e0c391506589fa13fc344506389ea13dc34450618162047282fc447099d417617086f703220bda82dc4bf0f821f1443188330e221f84041814d0839416637b84dea0af060c82ac06f0e2f201c41987170109414e2d182df00de0762828c6df05d9413e25d86e709a1413628d86990b0d412e28f855b033200cc80881bf20933f4c39a433b860a1324263833aa08b1bdc8225047806e06fa3aac84f0ea94116261819109c1410e05283e084cf0b74133502785b2409a104c01d1f7208241364599898e166400e80f702f14106431874ea07f200c81ec8570e4d40ee7ed87c0a07340dc79390331e2940de81b837306e234ba81bcf6306fe347281ac155010540ce1bc83711a1d0eee264807b077540c601f8368a05f40bc793837d1a5d40be1bd83811a1d40b66958f8706fe3c8a815c4bb030a409c26890298f1a20264058808a04f061417850258cfa03d4145502385c61a142d686d4a043131417186870da905262f880a50421051e0a381610291407e1158409011a02ea0d3c519034d407629e802f065d406e09b80c68ce3042c22e84b68cdb19c435e866c8b0b3ebc2c2901990461ce280bc6970702161a80ac6fd0f25404e34b84070c2140460ca80210351403e2ac8582a01b042c05d500b832a08ec0d450098ab6160a803c18d01d140160c380e8a0071e5c411c8451045400609880609ff708ec34c86108e8f3fec3a347058f361c147ffc73d1f5d1c06380883f0c213ff632080d904d91ec63d88ffb909e1e4a7fcc11700b53fde3d8884f0e69069601181990a4a06927fac0e101b605e27f9c521004e102418c4ff18bde1a1c1094fef87ea023c05d4fed8a4608fc0d44feb82fe057c267872f10c620027f4c3010bae023c1e74fe78e761c7e415871e9fcb00f40304fd9898613822c4c3071fb116162c484e50b093f862ac83750b0d3f662b9804906cd001e00380051fc1025604b809502f13f5e3aa884f10751d0629b8fd90a9a3f5c3a043bb8b7a0eea7f1c4c90b7a0efa18dc30306353af60cf82491d793f862ec81f89fbf13241dd47a78ffe1e9a7eec6b90b9621847edc86310591e7e42787b0863f0c0c18f46fd8dfa1e7a7ecc007000214dc0d84fd7909e20627eac3951c213f1e1818fc69b8f156c2ac8dc69fa7213c3a34fd181a605e23b5c76b04f91f4638087d09f9f0e4418f481b8a9a1bfe37f881a8f43153427586088eb71c043ad47578dfe1e8218ec30306391d0e3a188510ead3f362c38fcb8f62213c40f4fc98db6172a7e3c52b063d3f1604c80c68f731c143dc4fc3909e1d023acc741109e1daa3a4c759108a1d227e0c5370a993efe04d80c69f7b201c7ddc8330e2d166606b801c8b2b166427a85949f73035400e4fb7819e00727dac06f01093ece262835b0775188e3b8886310a50bbe16c82ee8c3b188c27b861c9d7b02642f382109d6303e407e83689d4f3ac475e837f1d4d3ac61bc83731d613ec60b2816b02893ebe0ca81a49bb73ebc7d88dda9f5b3eb47d98219045a37527d9ce790436379a7d8cfb11bde086c73e4faf9f5e08c410c822d1bb13ec610f82351b9d376e6ed8faf9f5e089411d8dcc9f5f37941108e769bb7376c73782291d453eb67388ddd04423a6a7d5c3e507ee36b27d4c18505d9) (ReplayFast.packedGroup 6 0x3dc07c801ca2470ae4891514387620d042e551418bca420289fcfbb0e5d44f641685c8a27718e436a5139869a44de2d583ae8bd717ac36a41d98b56076289ac54d22671bfc39b51318bb2203a897c78d1012134a3dcc7b90e6144b6011805aa25701bc2d19058a1e30afc87845a9857216a2894c06f0105449e24c91258dba1342882c2bf2209448e33d828ca2431bcc26f511f8ad2073288ec52b06393f462638fd0a2371b7c88cc2ef0d4a20fc3c347ad8f5a201a88bc7df083944560c290d6a197432c2e45113831e137a888c6ff1041443e0d4910d8e7e1e72885cfbd09a54426820871088d319f41a68468a20f01d41d8510582fa126486b51038d0e11f2076c0ed0239440621f83230c5b18bc066841c8b5319ec07782db09321b740bf84bb1002200c3b8903d107e0a34145811d023e1a9435190170066156c2ec808d00a6160c40f8fd30eaa203c0df81f90c5a16a440950d58b42435287fc06f21fb0bbc86d808284171a0407f820b055943ee396885ea1f302fc00e50f781a209ba87ac35b08ed427e84f84d0a1e714a418f50f18dbe0bba877c18b095e137a876c0fd08f543ae078848d21d319e423450e78a3e42c4872d0190b0d438e1af804aa1c320d42e550df820e1a1c23d50dd8dd20bba86dc7190f19436637582eea1af1bac177902909a1435603883aea1a700fc03350d1823e40fc26850cf8b42433619183b0a197430c269503b8646172c81d83b0a19303c433c83c308cd431e25483d8a18b1344861c8091069430641b8084a17f1f0438850bd810a20dc2e550bb9f761ca285cc7d10f3142de33c8466a16b0dcc6f9509f8d4a425641f8802a11b1c5c85950878f361cc283fc3a3073a0d6c259507390262002837c04100923f7a836c0110e61417e0af8816a0b3020c2e488378e3620da828c5b10ba1411e0388084a05b1b7424c84cea0571dec406501f814a17c410950178d46146c3525013833e421a3a6c1990e99082617282089fd712ec7f547a18a2a1e82805c629213d3fee22390949fdb35748464fa98dc6417a79ec51b2025385e2918ffa90db146c80b486b85b240aa434d02f2059219e25e8e1690cb0de479e486386fe41ca42bc2df20fd2156261905890a30b64828484f832a41b2425c2fb20dd21162b09046906700947f6480b8a46402a0d3c195034d1ffe013901e83eb066c0fa41a1832a0682178c2d905e1076616f81d8837b06640de41c1833207020dfc199037d0d6617f83588fe306047da44d189761342194c2fd06510cbe17e832e8367065c0d941af832e06ba0d8c1970361076e16f81da86ab0bfc1aa426585ba09920d1c195034506a60ca81a883f7066c0fd41f7833607da3c8c2d91f510bb616c82ec85d70b64175431585f60c52189c2fb06250c6617d8318879b0c041e6432b85fa0caa196c2fd06590f2618083c887a30c041e843cb86020f2a234c4bd08d10ebe26083ae88cb12f4232478f8f221e3a3bdc7910ef51da63c887688ea71e443a9471b8f221c6a0afc80b02bd1cae405872a8f7f202c3df47c790161f1a3d7c80b0fe11c6640587188f07202c3d7473f8f061cfa387c7830e1d00463ff80108ff71ffc3fd47e98ffe1fa2386c7ff0e191f4e3ff87d2906320cc41847c590661f123d6c8330f59177e42585de8fb3212c3ec476190961d823efc84b0fbd1eae42587aa907f215c42a47ed90ae1fb23ebc8570fad1ef642b87bc8ee7215c3b9481390c6204a381c8630e051fae43187ea8fb7218c3ed47c190c61f023b8c8630ee11d8e4318762905720ac41f47f990561fe23f3c82b0fcd1e0641587808edf20ac3b747f7908a1fda3dac8450f691dfe422877e8e13211438447e590a21f923b6c8510ed9203e427880e8df7213c37d47cb909e1f2a35cc8690d71218643686b89073219435c481790d61ae240ac8670d71204e43086b88bbf20e42ef44f1902613c2408c81109e1203e40784f08e67205c2784731902a13c20afc73302bd1cbe398815e8e071cbc0af40118e06004237dc6fb00211c9e0bf84bb09a2200c42b872701de047442a867b0d462004431877104560a2a147c2db051d0a2e16d828a851b0b6c1464467897a119a20bc4bf082d106e25f841a883312fc20c441d897e10721d6c4c107590eae26083aa876313041d8435385fe0d4a1abc2ff06ad0d4617f8350879f0c041e744cf8976133a266c4bb09993eae1ff8faaa15706748554fcf86063f3a6d5c1851b55138626184e0a0ef131c83b508986124222859c183209d409e3759026a0e3158483850438be2410a818c30720613fce17d8ff2a163147c8084ff1833e3fc2812c2db2049407617e901c83cb0b9c0f243bf89920efa0e5c19d0395073e0ce81ce839b06740e64475898a11d21b5c30706d50d961838364877313241dc43b789920eda1dec4c9077909ae172826a84df0b9413743d986120f62156c2e305590a9e17182a6854b0b8c15241d1833a0742106c19f041908460cf821087c30c241f043db86120f6a19cc305067110d626384348867131c2194431898e10c2134c2e504d109b6172826c842b067c10a420f833e083a109c19f0425074e0ce81d2866f0c1419b4333860a0cca19ac30506690d9e183836686d30c1c1b443df86120f7a217c4c7085d0bde17082f689bb130c26e4fb38b623eca23ec4c508f9)) (q (ReplayFast.packedGroup 6 0x4a4e1418a44909b1e3c426529190562092914c38d24514a3e372865b109a1e3c178528d857e29ea91dc46b24760f7a945c79d0e4602d2944c37b109548de27a8af18a0a18624ffc2e305ca0b845788af3056627fa65fc45f079d2cde15c8b3699271c8c05c4c5d98ba301263ecfc3036131766008c7d197e324c9098bf1198a3174014923698bb484c66283f3011e00a462e91dea50f004c0324c5d85c60b9410b8233041e179c62e52678632400c2c15237847e48da63ecc9318f948de0d483f5011e41aa65fcc93197e31f270bc1ab0372203a65fc2e505c6461410b8029197e334e91b8842997f0b941719185048a49ac75e9213197e335463285d30052202c70b873d0f360c641b68cd3199b13dc9334cbf997e331c1f280e5199932fe1fe83f101ca32fa649d21305c60b94636802919263af493591850ba6085c0d3873b1056325c65c8c4f250b0fc466bc6510c1d324e5f28c6d0052484c66b81a70e7a1c846498409192e4a0e04780b899272f1464992051841324e01481a72426325c39e879b0e42305429b82e305ca023c1f980bb0632042c1b68c932503085491dc01300c5324e2e985e71925335e17182e5042e08fc10785e71971324e17d8c15032e1cd439e87cb101e1e6c1e7855b0ac20c6422e8cd719260db491d527f871e48ea928c2e305ce15a4928527d8ab621b280cd0190b0549ee9258828a4f319542a6527785061d228f3c6d30d86479a93ac5350a9549ce2f28fdaa4731a7491c5271846a06a2937c4fd0b2d300693785190a2e3002937cc7d0a4a3032936c6ff0a9149ae17182e524d3026410a474fa39e1d3c42b52678a0a165a932c5270c31498e08584b8a4c311ac1ec525f8d861b443344d5f8812357a92ac02924aa06a292ec65114b1496e322861ca4b319440d19257a266152292ac7370dfe47a2929d149035139461f98e50a4a300f40e9524f8066015a926c6ff0a95492e39f8faea4930b8c17385730092074a923d1d71e794916899854aa487156c40752418ac20d5291fc519226a069a91ec523045206a28f7c4c100ea057a665c08d044e47ba008c0110e79315662a923d199a1944665523d8caa194c66a4c5598aa31643278c5ca477159c81852398a3e06a480c8fe0a21f443c18c52378e7e06a2869c13921a548d62c19233905248c639f81a2a45f00d4916c73d0e1a016a915c535065148a62359030a44f107c19c5225806e15841ab5223806a016a59dc2b3057e2cea910c13d243f0b8c17082d2a43b193c200860ea4370ae453752198e7620ac30552178bca186290ac0250171484e17182e5242302942f88214a41f159c2c7520d90461602905c70900ad48261ca831e8e93000c00281c10e9207ea903c46b096d481617182e723e1480e17182e7223d1d762ec808d240607e48ee875ca40709d4900c0b92152183a8ffc137059947f62f3820ea3f700cc02d51f9850647de2ad8d168e131c2439c51f58272031a8f9c5e50c4147c601e81caa3df02e47f381a6a3db00948ef51eb9fce06a28f4c33f0a6a348a8f3c5d123cb0b9c17081eca3c7107c84051e18d861b4433751dfa0d606a28eec7210171476e0d491d98c1e475e415873aa3ab016c08582d0a3a7176430751d19f7a46c28e7c5a30b91473616d867b1025472e37490fd830243f21eac3d5086917ae2f785eaa39319ec35251c79aee3b2c11f8ddca38b081405385e504a1470e01281a0a38318a42218656a37f168c2e5471d8e3a02e289bc075226d46f60218039073946ee03887e10fb61f1440083b10d5646c28dcc3431a4546de083868708f145ee36e917aa1b7436c178485581de19ec1454191832221528dac6dd090613428d9c6eb2361452e0c1914aa363060c26947338e7e1cca129c5f304a546be29283169f733ee400e81ff04d946b68d68ed70ca63e9a8d6c64f0caa3b6a8d5d1a915a612144fe51a9890612644fa51a781b210d27b6c6290cb53c6668688651e320dfc7b64f698146027c0bc4d379ed234dc1b98f36a34b15f456f51a3892a125c2478a1ca34303ec164813ea33f0b8c07d8178a33b12ac26f519b81f60aaa8b1c1cf0b6a458a8ccc5bd00f60ef2871c07921c5465e10b91851bb546563b98786a32700f48c85169a2d20c528c8c569039d43660c290d8936f09c44db512b82f61b6c029912aa27b204c89e518f80a605ec893918d9f7a020a89fd13f0105462e2b881d0971b19e43524a17942e288c2508b8c942f126424a8a169fe31b147f8826ca2ff12448bf518981aa09a28c3c7c5100d461604c820ca3071dc4812518181b210ca8bfd079212a42ca8bec0d3086545ee2679179a12a1a8a84fc6dd213d45de184830708ed45d607d8142a2db0d84082847aa287168438887190f8220d48a1511786b645b23e1d1170f8545ce066862f20bd45c60808178a2df42fc042516d8d761afc23d816b1fbd1ee687d811e8e4f126439343af87620ebc29a87b906ad45ae387879c81db00443a540ab815603b28b4c54d22cf1bfc3ca5121831644828b2d095099d458e2b98fdea2c30344074515f89ea141430f515d830e050a8adc7df100945661c78594a2af1b1c2e8515582c20bda8a9c7ed100545460c584af2241453e1e18464a29b0bbc08f872b0f19452e0388082a293443418b512b8afa44aa8a3c0d30869448e0779122a28b) (ReplayFast.packedGroup 6 0x131428c8021096212cc1b6810b02762df43ce8c3f18d230cc62f80350442016c3849010987f0c545d0c33f255a320a5bec02116f71464925494198122a9c7e78940954f179c1248ae4928332b428c80211f5e1cec415873d0f36410c36086cf0cd22dec4a08c8d189632542eb823525092506553909b12812dee28c84c7098a31fc63a8c470bae08d432890830c1d2a9e1b983430629250663c8c8f199e33041f892a8878b45ac18a432797d2499c64d8327194a0f141f68cbc878b0c9c6528c8b08be0f141938cad197a194462946c980e2060c264d10b01090f1636086cf0cd20f121e3d26718e90f162628ba0867702641094327809a447464886c918f60e6c1b98023195a145c9108cc3006a0bfc26384c509922a9c5be8b7f16f6250418c83c5078e0d3c3c986fb101e0c9c19d4aa786e6488466184c7098a2a9c1e18aa48d93324491086c925824b0c64d83eb187d4b0e1bb92210d92130c2628c7508be30fc5c4849117154b06026839aa57f15a42c852bda1861722648d221009a32346488c6906fa0fac1cd84c3098a2dfc5c0848317094aee0108faea02314648084c8588be2bf219dc52f0676321295cc28320e14ade2f380990492084a95ad1fb22d6212a959c65710922052196c02f0a7a0cb2904c52924114ac609d82d6a55f0dc42ac87cf0fa21ed43cc83570006212a956c4c709920cd2955c7010f3149be279926ea5530dcc18c52a789fe0842952c4c509924a8e024857306d54a862f38212a53f0e1426284c906ca13d418f529d85220b3a821c4c7098a410a928c02924a14a6e1be8318a53342a430852978bce18820ecc07503b14a560bf929309a1113e22787e58fca1e52949d0c30b95499e26384c5243d48862f29084a43f026c1ed50438612410a90ec13b096547ae26284c9234f159c1b246a78dba1a9a8a6c687020e0aaa88cc6df0cf24462849c559209314749334fffa126196a7e6c6ed0cdd33468b3854a99270d0c28b9278990f145490e4c77805e06c2639c77305151c2e38f870a98cf1c347ff4c498e4202d22c2c6970b09311636685d0987f0f0423f847508be0ddc5bf4c3b88be2dfa61ac5191f5d30c62b38366983315cc1b44bf5a2663eba5f7c03506f2015a5f6c4b101fa12e25f5c4b109722f8e07e847c97bf0a441094bd9845235aa5ebc0350ab20de41aa4bd599261f525e7c55b1f5e412468b4bcd81a610ba5e5c37f06292f2632091a68eff00d42ac83791f9a0d523adc1a905861dfc39c4749812608840fd8bb5035107d63a484e703461cd47e9875503e91d260fb87490eb61cec0d04bc1a1720c625dfc46b211107d60fb81f509da00340e04bbd8a4a2eee01481a893ff1b940f9c2ed109a196a0dbcc0518ba06dc6188bbf17be0094113808d03e631dc4ff8bbb0e6a30040d44bbb982a05dc17382e11f861d540fc84eb0ba617740d98c73005e319c20f81ed07b23f6c19a8fb3250d2ee629185d9035207e45dac7550e6927fe62e8c31182a096462241f3886e05cc0b380e8836f27fc6028c5d182a05cc0b380290a4a07cc5dd8bb5044e02340db8bb9177a09640d487351f861d540fc84eb0ba617740d98bc9005e2f0407482e305ce107c19c8fdb09fa004c0e941b7844e06dc61f4bc3a1e21c0c3c241b7811a089c292802907e610141ff840917922f345e58bcf0bca2ef460a825903521cd47e187550f3e07e40fa84ed09d606bc0d981b7005e2f0420f833507b20e9422e846b06b22f0a0f9c2e305c207cc5ec8bd7080a2f5461d4bd983e62f645f1840517e12f8e0f98bd9244233425eccc1917b248845f74bd9982a14dc292802902ee0b9417382e108060fac1fb8bf517d62fb42f28bd904b2086c0d487351f8606cc0178be3083e0cd40f68a5f07b23ecc1868a60983314940148227011a06a439e8721243e042c0594bf382fa45325eac13d05a507ce90281f317aa48149498c1883e730d40f98be517e630fe292802923d52fce114822717e907ce0f98bf317ae305461f825917b12fce2928029182a0b8c1708bf3044e023461f825905a6042c09e80bb18ae1c7c1b78799063130fe1728a6497e7149401482e305c20b3c1698217027a30ec1b7910e83e7321c0f98c4917e630fc949c5250052089c8f5c1a920d702348354e17a3d602ea0f9c525005207cc5eb8c1b0e6a1cf43e5879b06320db41bd8bef027a12dc22e846b17d62bf60498afc983714940148fae83e7149401482fb1836385c9498227035207cc39a52938a4a00a461d837b24a31c1418c4e1785c60b8409e82d098371494014821703521cd439e87cb0f360c641b6837b183630541728c3b18ae09645324c1b827a12dc22e846b192e023c61a8afd8bba0f3a4ffc9ff18c12b96293862083e730540cb82e305ca0b9c57b8afd15ca07cc70b49ff980a31740b3816d18362eec09f8221049a30544ff8259177947ce01881d2983b02340594c1b980a317460d824d18ba30c411082e3240a4a4c60e4c5b84b209f260dc24d18353126293838f184f159c2cb4c1b85c6306c6138bd704422bf41419296984f08e45274c1b986a30541728221252a4a5c1f98409183609645214c1b984e149401482e305c2306c62d855906e206a439c88230b0e2914615c2b5148d309e9288c2b184e149c8f94c1b983649246245297a40a2f5294ac22105c6))) (q (q (ReplayFast.packedGroup 6 0x4cfe07e8140a67b0ad433d933b8bfa1a8a99cc07d02f14cde30380b108154cd624a84cca6670a445ec53318082073a997cb7916d6180c58b532d9722180c58e4f4b9efe3c8419f8f4aa65701d43e1c0cd0f854ca633c80f121f71a8c87d811ca64f181c52c47c3864618bc3e153259d8e3ad419f8ea8a647023c70b5321857e27da98fc0fd095a11ea98ec6e309a54c6e02989eaa2cb004c03e4ffd83fa3ff2353d1650d4d4276066841a9baf1afc36686689ad342742684c5998b235a46eb8e2697b32f647098d4b0456375298cc2c5042a094298bcd2d0ca234c26ebc22b047e375a98ac6dd0922133a3e1c7c3076136de29b85489b2f4c4c7074d8b9b16365c19f8db69cbb397419f8e5a9adf35bc79453139b3637ca988c47b08ea04047ed530f8dce134a986c6e7099935a662c8d529a9335a46a4530b82b20ec2984c535247d3a9e01483189a0b094410082d299ff3a9c6828cfd06e233fa983c10701fe0f7a06cc0d904dd31f663e87348f070d243c188348e0b00a4382520da41a1ce2982c183089646342694c778a7a31da981c0c500c14bee05092faa60305f415f8850a5ff1fb43c34ff78bee203a382c7051141319e0108c67249d01660108c6700b12e3607887b91719381e7fb835682470a4412841218242052c09147278dba1c9a701c47d096526d64da827313612f7e1238bde9ba70e4c18d4d499c0635241158dd28f4f00ec3d34cef9bfa33bc1b98e06a5fb041c15642ed85da213432f4fff8bfe3ffc26952fb8526084a97cc6d90bfe196a80ece13043e375252eca5d14d609c454547a7825201823a2c7450f4e407297bc45522f91f6e20e87db0f514bd635f86cd0c2e19a2979c7ad09a54bc614b81d094bb09cc13b8a5ca5df296c2be8a4aa5db0c8c20e52eb81320842974c13d00d14b9e5278ac30bfe2b02972c01300c10176315865e80b301740018058a10f421c7f94df181f60aa253dc849105d29be53782bd056229ea537ca6f056e2a32675cceb1be20de46744ceb86fe0dc46754f71807a01927a2c6070c062b7a69ecf451ee20dcc69e52e3813a0842668ccd106294b862a485f5101d02ee05d92df801a016a96ec08d23d54aa607b80a696fb145c5be52358a3e48d23a4c5dd0e911d7611b875c8413142c1044cd78a2a335a612c0331849182628d86089917145c6454bb984522ee2849c3712125332e0128cca8e9f168c3a752558a2e495287fc18121fd402e220900a8e4f0adc39352538306494a94dc525221d45ae012916aa3df149c2c8519d80464aa265fc3ef197d324e29b8c92a273008c94d512985be47ba893c075227111a607a8468a1e3060489450d78306435a864c48b21913ea625d8fa89143149445043d58c720f5242ac2b910a9248e0c5919c922b05f4878486382fe449a422c2fb10c506660cc88449067065441947918dd61e42450c0290629224629a85371c79223e448888f12460acc450488f856a0afc4474891922a24c415c8890a5b7067c0ce92d9859e0b5c07d82aca5af00cc2ad81bea5ab11ac1b452d3812a031a5ddc51717754606320918098b7086c62d52d18c56099a967c4ab22414b36268918707614b2e07e8478a593062c26d52c782d2058c0a052c58ad60daa74cc4ad07bd3a1629f83369b7b100c2048dbc9b370cfc7004d6f9ea60cfc7c641b18a6e06c25eccbd9044e08fc7494bd997b236a26b4cd690452089c6cd4d699ad208fc7424c5998b23a6411f8d6e98b308a41138dc083eb305462c8c29187a0a0c12c81f4a5871fdc3e752c183e2090a952c071253f1e34942c719010949ee2da850ea22f12a41ad911709be05840b2847b0d8e3f7a929c06f231a42ca435c6eb10d5492e03885a1076149162f3861888e3011c2388368a21f00a48875243807a07428b8c4c522e148760c482f698eb0fa420083ff18ea31fa8dac183236947ae2ec81f8997f023c65f4c75a44231d270bc0251c2d477e09b8fe4a3731c1418b51a98a4e4afa8b5c2330351310e11982391885442e29390690a0a164284dc29105a9421684284f70639333e000831699873f9c90a4cc1a48a06a265ac13700c1325604783e9017132461fa860e991f009404791de991b208c2bf4c8b80520d0c9294c2f807a073a616cc2d043608b46174c2d988608846164c3b87d60dbc61d4c7b8332144c9214c7984b206ba634c2110559309608d805a864f0c9c60446098d2e18225bec3432372459c18a49418bae183a193c941196a30941938c69195a2df41c0837f194a4a7c6384b7d8042130c2628b7d0e7a1c348fd810b096a31e2634cc25004232b428c836d18d2042c63d4c6986da30940108cad0a3231a463dcc6723f531a66348c2498f3008428c8ca524f6156c26184c50b0e123424c849f173d31a61b68033004232b428c8c6918f23eba634c36d0ab6146463d858718d2329263dc0210a3249ea634c4c3098a12348d48acc984b0c9c9528c2496fb008463d4941864e47ac1c3836d004232b428c89410f3a2df24a0c02116f632b2193c327128232d46348c8b006a0de463c8c8d181131e626184c50e7a1c3463c4c8d995a32d46348c7b8a263eba63ccc3f00b531a60108c0898bf08d452c4c4b8a6e152a623c4c3098a48724a0c32717d225046044c3f821612ca619c56903a12df661f8c70928325047e78cad0986) (ReplayFast.packedGroup 6 0x4a48a890fd01ca370278dc3bb20fa07926e0c147028203ec07c80f7059e007427d819f0a1a18641284dbd8a8e4d944604d95895e45440c881ec9b0306041774a7b8a8e168c53d91c091c7060437492a505dd230637093a08f872a7456487c314d521362d5913727a2076a355c48907863e6a094c4af032204a232ec5a10dc2151c2e5882f106a1f7c9f142ed8a8e3c6a158cd951b4907ce01281a91fce02ca094c4c322a24f6422c81ed01ca0b9c22a8437009a12bc0c586ab0252050c07d80fd01ee0f6c46093691b7a197417689a715122b1c55f8a7714ae060437286290c0609dc15881f285db1b841768a4914fa29c44cd8a951526180c13b82b103023db442682ea8cbb2b0452c8a8b210629e41588d811e02101477042ed8a8e0bb455c89a314a22a14301827703021972176c5470c52238c1764dbd80be0c7427d801c91c7151c25788e31b1e3cec1f78f2e85db293c54189a127be09dc0c082ec91c7151c2578dbd0c3a3702460c30311be230446688e311a6233c2a383c31b5e3e5c2028f2e825304a406f81788d5701ac0b5807b02860abc81d89a715122acc3558a9aa077416c4cc899b1352268c4cf86e90a8e168481d505ba3962a2c5428a7d150218a482d51c58a1647129f1c7c72615471628691c500392bc62938af10b2143f618383030a0e13e42c88398a19b13cc5d4c339076d1aae038818121fa020c35586e50e222ea43e090cca7c317941ec53df9506293c1588a72a7bb151c32f505b8646416a9edcdc11e854f6625792c8a7af292453e82bd153d416e82d90cea7ab18a422192ec917f22fc460801ca7a7179c10a53cd89e613f42c84f1ba79a172a53dca7b0b9530ae2d08660948b29146158a5a8ecb15942c8414d859648720a5c14d02961d92133c7890f0a1d9c3b88f1b04cd4e8e37093a283b3076489b93d18f8e1d42647c18f08b21bbc7ec40bd8a4a0fcc64740b7817a001405b40118022068294ac6e7252936566c3833f1b294f3e2049148a79b29ec32b53cb9d520d0c763500b8902402a9d9c52527652d5e3718b56a20f16ac8834b758a3e4aea101c6810405036632080d887ab035c1ea4b6d811e47725b1cb6316da2dd421c8b6ea7933b24680837f1d514f1e2bf900306252db65b1844716d92d8e5b38b6908822d8a9e1d3c31e260d0479253c5808a0a740508108a7870cf41a18f4ea7833fb46ae83ff07ca36ca9dfd07d07354ef60d191d70c254eee294831ca773128c3cbc7f70f2d3e761b78d1c9a230fd46884dc19f3a0fcc6e04e19a77238646ab53b987e210246a653b7804e00a46a552bd8dce4af498650c58dce43142e45241806e49028a4cbbd0a4a00a48a453b58a42389a6bccd751afa0fc46bc4e51811e3942886cbbd221a22829d9c51d0a2e38927a0c5190a3e14947a04ecd9c220dc47024eab9d5610241f98ecc9d573acc1fa8eaaa0db00bc0cb803720d938661f98e18a763176430853af8bae18429d6cdf51a8e0fd46ff4b6d887a2db29d5c5d70c1526f62f889bca753147c0d453a794fa27ac1598a708cbb1b9432e82f0a74b3da41ed53a3a61e151c94953a18a8e172a6d6cdad07e23632897c6e905e11c162928704a04f44bc81350cb8dce432a9cfc1850dd6134c81490d8a73b14dc91f4c8b87fa322a9cdc629082d40ae431902b22454e660c786bf08aa3f629cbc3731d753ffe3718ffe809705a40b8804b1f6d1d963b292d08ed30b6c315827303e221843b4877b21a34b4478dc15305153c660c190d09a1b17f4223849122f521966868f1910ca0e041be8f1aa12b425469d50d180a6125c868465d909a19723b9c77310a931ce01781b28ecb31cc3b253958afa47229c9c4ab21d94e46391881c96af1b945ab538f909a3db29c6c45501d14e2e11c8da8a7133b1c3278ecaa31b3b0c7c186511efd2c365868273165d42ee0c284d295d320fc34f4ae1a31a134203fd0bb00fd26f605283de936f09dc13a8ae0936b09c457449ad935a26d44de49ad936e09dc13a89ac936f26dc52c5387866e10d29b3c1fd26ce0aa2966c6dd25994e160c58fd8a7073c847c083711eb94e0689981a2a6ff0cfc93a4b578db22d5a979d2f3068d3bc66858ef106e63b8a9bec57d213d4dee2f3821085db1b9417653798a7e0cca9bbcd9d1b4e0dc46c34c3b84ee2cc25a8cf5d1e423dcc61d8f7c96932d245a88443087a2cfa577c44b08822bba9bac56b06cd4dce01d803902f14c2e3148323261610729b8c56d039d4dbe0228178a187430c9864b51968610ec5a64b4996a22d042248b48a6db16bc2d886cd26954dae3149356a6d3061c062814301ee03e400e819f04994d9e0b4826ca6cb29ec32e4df18ada0732101c2c9040637c29b1c32309a6461c8835361813247d29afc06f146916fe27f85050b7d4d7626084690cfa4d4a9adc61b1bb543ee24f90faa6b3158c2c85357a39a19ec15c935590a61a8a9a9c7ed107149ee2dc927aa6a327e415f8adc9b631b642fe865a9b2336c41f28d90a69f005c033534d858227a2354c6a9152a2a7421e8a92a6970cdc97b53498d7e1b3430a8668a68f2384471850e91af235446b850e80bb09d402e5345a68a2b5c21f8ac8a68b112c2218ac48d531aa4221843b15811aa655c84491591198603887c28cbb1984354865ca68711245a5534181fa0f7a99ac6dd2669)) (q (ReplayFast.packedGroup 6 0xd126c8c5b11d09359e6b38d90a8bf158c2b286d4a6734dcc99c51b98a4a46e2a2ec46b0965516e1b88eba9c2b1bbc9c24df79bee38541f98d4ea8ab08cc1ff914881af035ca2a4f418d9a1afc3374dfd9e824ecc6fe85131bf546e601491b8a49b1cdc274924ca5831bc49604d33830e062c07447098e1234cc1f88d38a8b304ec06343338a8218d419954579eda34b2a2ac6350861015e01a8056a48b49141264ecf9d9e0ff476c41fb8bb207eaa29c5170a6e33425b6c3e916d9483e1c5920ea8a3034c31a84570861461e038843f219e461c9b2531d83064c726c8cd911bfd513e23589bca89b1a1415652798a6e49e2a25c37f1cfa39fa98dd31b13355126331845a88df15bc23783688ae701242b981ce9cfb0db418d4d838bca11ac1ef4d65845208ec11f8d649ae335c411382391cf935c66c182211ae14f76314844327b9511e07782b9023d2e362468b8ca7e31bc4a1c53b589ea14143105299880644e28ffc2e305c247fa8fcd1f904423f4c39a90b0835b1d540cb85d9011a203c37d81ad23d539be0f88e6ea277131c89d52018bd60852149cddb14b1053e2eb808f2401021e1498214810302040a780868cbf1b843c4878b109220c494c865ea75f17ec2bd869e8faf05a4154440d899e10343eb8802a72f1b7c078848d17e5472e03891caa72b01c48b7924aa6df11fc0c8532d8db64e52995c4f309fe188297cc2b701954b4e378921ca5a3072c020936ea58318dc33752938b461b9c94993649d5711b41ec4d799d5635e27c9cf931a612e0e5c1932726592e861b68303174240e28d2c09327e12ed60498bb527e1434628c81a2a16b42d47024f939e520dfc7c74f6d9e4a0dfc7c54f378ace0da2798c50909f6165a740cd01272e3aa26dcc39b1eda0e8a6c8cd671d02089c6c94cd38a2e4ed263ec37f1c211c261f283fd1a69015601081a90e120152624d1a515b52e8628384f90b1d2d2e0ce81e494c318dc1364a1383fe09a2428d145027d211e0af878d102e211c59790dd0b01211e36f86d904f51dd600f811500b51da628f901916e91d9e5308a7f04ea2ab2093d2d3024e3fd23b1c7631b723cdc1f98f928ec736441ff83e91e611d7e2d5932a8b0f156c2c3470b94262e1424c8b808d4f14dc12c854d10323f0c3aa81b3001607e2350c70b017119665d08cac879f148c66993ae84cf1b743534265811e0fd4120c5d7079d052e294920e81e731f47d740cb84e607c4315867b0db217fc3b1875f108e214c960824125f2196435186a107f6144c065877510aa0a2c07980251f5e312439e40cb8bfe19ec36c81f104e61d8c42986a10d4611fc31588470cb2144c3af92c125f20fec21b8241004a02a4133814b10a21d9c13292d10a6e03240ad80cb0ed2170c86893eb200e2d2a9c8c18f01d143461fd8499089602d49c8854a829709cc0f8814a8ec71d8c3b890d0a2f712640bf917aa0534d94814912ea88b122443347ed8fda1f72a21c2cb20b950c60829430a88351042e847978f2e12923dcc7b90d4551063768618a0d7470c012906aa87f21246d8543d863e40e2a1dc1070d0e0aa2a1cc18d05ed50de42f94358f1e0bbaa19c4fb0a1a1862a0dc3070a4e506aa18c101003950be0b583b308f950b60c784e09fb3063c7ec4435876e0ee43668171086950ae0b5847ca8531b1435d8668a207041c88154278cfe1a0c28754258b623f7aa11c52307da1a6c11d93ae973f11545cf5421883e11ac96a850507b1507e04491eca83b1fe425244d98dde1362a0dc5670a1d506601183530f620c52a0bc5cd0da950563e9884086b3130425e80370ac20d62a09c23719ad1fd69fd87f52805504637685d0a81f0ecc19b540d8efe181c858540b871e502601f806486a7130425e8352a80712f425d9402a58712f425f85d70791128e25e84bf0bae0fb425192c30791128e25e84bb0d2e0fb42515407807e0072a02c03b1fe9500625e84bf07e2175ca00884aa8071a5c2515401a1720f229ffc6fd06551e963f387a4a7fb00e401f8fdea7f7130425e855906a148ae26084bf24550d4e01a8352a7f3045c25253f7897a12fc04783ca8feb1e7c3fa53f5813600729f9c6f320a14fc62ee81f8a7df15641ab515b88ae416a20ed30f22b61072837c5b120de4642426c6990a36160203ac07510994fb617286370da930660248c18a7d7063c26d53e98c6a19a2997c6f30b62137c0b283bc9ba300540324d679ba208fc1148d66a3170a648c54dd19a8e08ac6e84b11a65e4c9c58885ff16d1476e29191daa64f17f499351238bda17a436a4b83970a2c642ff8b828c471b6433d91230c461a8a9c7c5e30bc21b52178c1810dca4e3c17853e78cf2122434f53e58552029c343868107b145e636e84910c0e19ec8bc84cca04f061481353e38c6618c428748378dd21fc441b91bea7bf15a492153d18de2053286dc18121b542f60c080710dd2168485e50dba1b602129d0c63721ed3c6e0f6807b0b7a3c6a9b2c6e723614ad637091b1100a201c42488310cae4a6635a85caa383315452c508388560ce282dc63508650f5e1eb847c8fff14843ff85d9253140ee164919a9f2f0dfc95a4f6d8ace0daa79dc33326f23cbe2a086d49b830e7c9dd839a8cbb110c32e44dd8dde116426e418b817e0b9c853817901f243e2094cd9503ce12bc0c593d908b2) (ReplayFast.packedGroup 6 0x25ec488872da9b21fb4a224475890e11d438ec97129aa239c36c867b05b624e4a4089671212032e38e894f0e5a1e3440b85ab11da523c15a80ca890f535447386d90cf60b6c49c830506122f244b884872902259c38e894f0e5a205c2d588ed291e0ad4847472d9012133238ec939237635c4476887d12d24d942d19072890f0c141848bc912e2535447386d90cf6142c27c861905b60c1c2fe848712e652544bd944507861ebc7b38f55102e0e9c4b589571ae22602243c30506122f2423ac8cf29aa402c469415b88fe521424340cb84ea1e42045c8e702160c1c184808b08fe2274246849f12c645dc23a81610d76137a045c2b929aa0a04285801b29ba022c10988fb0196425c484408ba9ba085c045817b10f9022e045949729ba253ca4082b929aa1b64a68815b11da523c38e85a10b4a169ca1a94dd10e20ae4a6a86d90cf653441b682f910be1a8c80b91c90bea204441185828e3b0ae436c867b01de0b6c43093570e5a1e3c3bd85fb023e4294980875d10a9056e15c867b01de0b6c18183070b56218441c872d107e047ca6991c881175374a4082b929aa1b6433d94d101de0b6c17c91bb1ae223b443e896902f601bc2d18feb02b621849ab872d0ea61dec2fd811f214a414c0ed88550066007c04581b9035a1c727f5c939060a0c1c1848feb12ce445c21a83b712e2166c82f54dd8a1613e430c94d129aa537418182b90bfa0c24848810b0502538417482d2a9c3042c27c80170a0e0c0c18388bd03d6537e2c880610739537649c80e51ed525364a684a1093a25ba4a6c94d093e250aa68c8c502164d3a9b5c4bf26d5531e1fa94d0a6a718a49a98866a903535418283092901224e18283070b3616841db8892a927343ca638d2691d31b84182830911d2205c314862b29262512a6dc81310021332a6cc3c321395206314862b290123ce2d085ab11e552de18283090c5218aca5b54d7860e0c2423e8bed08e9535628584f90a0e14049a354d38aea01341ce54d186060c2478f84091ef5533e6d483f11b0d53361f88da8a9970c8c7a454c980a6343aa63c3f11a610eb640087c1100a1f7c9ea832302b20eb253dc6e114f5531615e82770f212f3618383091026473433c8bcc91ef0c1418486290c5623daa61d19b0d764872a60c2bd116152fe2d193a2a6c716ac9b154bd8c562432a5dc6f50299525618283090c5218aca4a5175859245d24b8c4bf097a25c29a7c36d09f2141c18183070b2e4d3a852c2b92149241e1828309120e2f244a854b983d61642446c305061218a4315888ca96f25c45e4890e95d32ba440154b587d23cb2a59c3e31b114e5e15f93969307061c09f897582d203a249dc6df21b524e649d8975130624e2a58c2d905be523c478497592ea10fc21c8932a20f0c8c8834bcd92f6440c49049839306259a4b5c5a10b46255c8dd88f0927725d449d843b088625aa49dc933087a323c49d4ba1860e2e824bac437179a52c44b9895f126a11246478974a963257c22289349e073c0c1f28ee692d7323c4b549598b462562a57c91f220625c2a56c17d01e20472a55c6790dbe1a8a8cac0350ac207025e6c30506122f3247ed19510a905be0b786d491ef23dc5e488fc978300a4292836f17823212a54d48f11d91d7600f875ca46303ec1524eeb9dd60cfc7834f6ba4623daa928c08f03e548c618183051e95048625f84bd07a101fe090817b00fd3c5e6b8858e9da348c44214d37832a147c2ac87330351347e2929250927f0c0c183893f1e71344e69b8d1f1e2e0de46894e739ce608a476854a79ee60fcc6d04d1f86e2347a7b5c017003622fa68fc37f1a3d34e62ac83710b051f5e0fe826b04d21b143eb493f9a720dcc7b548e98b46168447491bb127d529680a831698e714f463954a386060c246ae8f391b7736ec1f98f94a94307ac45e53c1886e4f02041c1830105527e376866895c3060c570549d8b2e40e2a4dc183218943f625790fca93311fc352493781a624da8a9c49902fe1b7421c90c922a6133a9a7d34f207135c61828307290535966b28d70a92f0c1418484bb097e13044ab895108aa2f3249bc305061211542174917860e0c2448b9103126d52564888bc912e5524e5e48904a9230dc47af548f83ce22f2446c88d1792225a44ec89d093e12644b3489d912a124444e548d89f2141c2cb85d0a91702c430390faa91312aca4253a388964e8a26ec18f09b9472615c91c8a37716f4a4451018646440421f91baa9130c14183807b077d521e072866c9e6b3e4479a83f11f41260e1848445089210ec4c1945112e5521607e9176890f126c243897ea90716c41db50fda2a243f27f1c07b1fc552064848bc912bd51fe0f481cea6ab19e486486d90bfa1fac9aa40f781ee030c0a14f999e5a43cc7cc547d8bda0f628cfc57d2189048e091825499df061c8cf4ceb99d633ba99fc187267d285624f8a1481eb03d4874547b856a34329a1cecb1c2608b477e4dd9889611145a64d57a6862d526a0c0d308ae03a2112c225047635c2112cdd91aae08946a04dd9844608f46ec54798c2e19b2a3bc0d128eb09bca39c5410c820ce2a38cff5028151be373854708964bcaa36cf211f0610246d0546b88aa41126b4c17f090a35a2a34cf2928cf36a41f98f7aa8cb0ad48e4509f893205fc84f54638a8218d419c5461861a)))) (q (q (q (ReplayFast.packedGroup 6 0xc1c18489192206251a17cc3c303a7106c0a990b6819701fc28584f90c3224e4181830901963ca47bd8f8307e60394a6740cb83a601fc03394d5060a0c1c18485fd0c02032c492895d130e440c8dd8d71076e25fc47a88851312166c240925303061dfc86241d383a601fc28584f90c3224e418183051ade3d2c07294c70561074e49b809180fe142c27c861900ce5354184893d03a60c3a03fc06729aa0c1c1849481123a25bc88186d912c612f433c834d00fe253c8dd8d7111da25a42d18fdd0a8e24ca03fc93308ea0c1c182807f1e8e0cfc7b0407f88ea53544b786d906120c1c033891d2206258c33c8091069a12f4a408017128621c428584f90c320be4182834f0b4a17ec2fa84691e92117c7a684af112a0eb42d385ab0752203c21a88ed0f26523c43e919d057e01fa1d6c34d06120c1c033891d2206258c33c84bd29aa1b64a408939102e1f8c3e3930b0759169649c83051ea60e9c19f92b288eb024418183051e2624cc234c323075b24dc4af4091860e0c0c2348f1508d224e4a6a896f06120c1c033891d2206258c4b38483029a20043f590e90cf2119404884bd0db252041a688130b4e1694438801705f211d42fd85f5101e1cc43c987d306260eb41e644758a1613e430c808a88d3259c49c94d512de0c241838067123a440c4b18483029a12f436c88010cf252041a688130b4e169428584f90c320c141d383a908d23d4ca6a86d9002e21c417c85fb0bea203c3c98313233a4c1443e446986060c1478944358bf617d4843434d85b20b7ca5441d3926a0f0c48b415b8aea0e0a0a6c6e30999005e00b88cd0a1613e418380cb0c323d92065c303060e0c2478a83f11eb5022e1838f64802f23341b6806729aa142c27c8017060e0c2404580cb2206522430c89250bfa018c0ad40cb811605346b888cd06da535428584f90c32032c2fe815b002e074c890806283a70c0c18484b7027251a20adc30303a6056a065c97f069a2572045c8cd019653540338309060e10d488189210dc624e4466836d0a1613e4181861929ae249433985fd01163ca221ac14d1ae20db421a846912aa12c423a453d8c5609d432d448787863dea23ad4d50dc6233449c850b09f20c0c30c895d0bfa19e40458f3e88d30d34466836d29aa142c27c8619096225fc2fe8f88886b25ec1a68956861f17f47bd41d386e63ca20adc3030612524a0a6c36d002e01945d040cb86da253424d815b1145019e03388cc811712541b88ae92669019e06588e70a1613e430c828129aa006c00b850705f20c0c1828307061217f424d8067042a022c234948f03a60c3ca6a88e70196126c033808b08d222f41b684b10972535c35d814d086911a63a994950db224e43a9933d1222216413a943e886b022c065836d0972239ca6a85fd0a1613e430c8474862334f46928f1d06f23462045d4d511ce032c033934f29120a0400d850b042a126c2fe84f90c32005c28382f906060c14183830908d2022c21a948f03a611d4187cf6f1f363cfc7ac8e971cda394c2ee8093061e0c4429e856120d911d61b684f90a0e0c0c183949d00360c0c184813d23ea424415b88b088d317f418186290c561e4221ad4890116510c45e408b893617f436c8939267a21644248db104ea243c49b84871219019e2348067290a10d2033c47508d20c141848bc90196239c24d94d50bfa0db436c867b0116142c27c861905b624e400b88612912225c25f875d1026224c033893e9127166c1b684d51126523444f4861860a0c245e480cb11ce53542fe836d0a1613e430c84b908b624e449f8139294511d6234830911ce5354045801b060e2234a448be3292a1d4c45e86bb08e911a612b80cb11ce53542fe850b09f2186418184690c521e46a5b8f29060e3d941b684f90a0e0d341b889071e2e3e3a234c0cb11ce126ca6a85fd06da142c27c86190a0e0c0c18384691ede3cfc1b885971f4911a618283091792239ca6a85fd01960db428584f90c3224e418184b7096211a45d0813d0272528c84884d5056a487445e44699ae211a4469475d8bfa1b6433d8853267a1a8c45e86ab855e4172234c49b0bfa1b6416d848712a211a49ae85ab0fd623bc429933d291d121e24d867b06060c1c18483c3288a3ccc7b387eb06e2214c34f40cba9aa239c36c867b0a1613e430c82db12720c1418480cb086a52242438943128e17f425e84890eba2f244a286290d560f0ca228f950fd61ebc26a885311d2205c34f894b0b361dee2ba85d08ebb121c4a188e7019610d4a44894729aa24e4482862b0e5a24dc4a24487819643f421a40cb819610d6045888881971c7406588c5119a5214a6a88e70a1613e430c82810036005c2838303060e0c242fe84910ea6419c243948f042a074c74b8e6d05063c3c09b839a81970c1c18480cb09622f8c35d94d511ce250c4a48753117a006c21a847581a205347f84435860e0c2406584b117c61aeca6a88e7128625243a988bd120a4be40a688f8819711fca6a88e70db219ec16d8939095a121c21a948112ce242425d80ca886b11fc256847529aa239c18283090e3a10d43129146886b11fc21a84bb0db219ec16d893929b510d63a9948f060a0c1c184875d086a23cc4ac88ea8ebb52843a9c67b030a51ea38ec50b09f2141c28088d688eb121c47394d512721c7423a8973292a) (ReplayFast.packedGroup 6 0x23ae30384910d4505be0b6816e90c31b7c4304753857e1d4a27cc3f909f123a61f58bc091cf1b7ca324225855e0892470c6e127b9237e1b9941891a7061481448cf8a3249c2104c50d0411233621f875e91934b6c30d48c58dd642ea45ec5ed1d55021e05080869017008440548b98a424a6245ac52519a522c628c916a91570354509414b870e052a1ebc10107ad229e01e918a9147005c0ea86ef214d227e2469328841318ec104489d887e4d8a44dc6df26790176372805c913322ec88a88d4912f1bbc44ac1d503d921c644a849910e1225644c8483113521c624689788e631e14820878d05be01bc0c0885704c6057a30dc61b033e22ec47286df10e21cc4443817d122a1e1c41f8895115a093412780a90be61d4c4688107116e19ec07790fb1195225630d88bb11ca21c43988887122a1e1c41f819f1bb622542f98e390ea622cc468889d020e22da398c897116e186c47288711176067c39888ad112a227471c88b28e63067c398489d84e239ba44bc19f033a48c2438c8bb033e067443882bf054a03ec44348958a1a067c27d821726b5224e0cf8e3890e321c445d47498bba49dc3a4488f915a238497c88b68c37067c30d824f27e250ca30dc8ad0a1a067c27d8ddb27e2186a446c16305ed222e077948a90eb034c8ad47919f76411a377c8730dde229c0f388ba8ddf1bbc453887503061e4486c92a5118d22260cf80c904be221613488b290eb21d415a88e490eb229c37781830f2221d488a90d9254a246c08389530906256a43ac2af10ea22da377c6ef11a921ee248887a90cf519488c886690fb37546ee821d1a9521de248892890e30ad445b47e3830244ba377c7e302521bbc00a80608ddf21dc0cf88710d76067445386bf03ca05ac15686ef0dee1f8c43e888f2866239447088cb0bfa3bf243ec4af1f6121de3f18129033e21c435d819d114e1afc0f2816b055a1bdc1694871914e21c43f14875833e067415282a702d61b1c5a54871831e1e4487781e909f6005428484df09520c741b584fb002a1424a6f47e3914e230c0f487910fc5219e43f810710ed218615a8d808fc7142427d85931ba200541b3943c8f2301ec2de8b4a8eff1fb4433472d8c5e1cb23b6c67b22351d7628684fb0c411d4e24694aa8e6303141264469833e358c1148d42820f041c234471d8b6e079238bc6c50d7a0b148aa82a8812302448d9465b858e4532300c2a9054a15c461745fb8cc6199436a45a78a6e14642a6450b804e142a2d2c6330a85142e94583168a0f35747f693c11b7514067bd85dd1d2513e61fe83e71e5913261fc83f707c63cca243cd091dee045c6bf447582fe05f40bd89ba88d3067c0ce8687055910d600b817100f24fd407443ad875a0af415d8a1c875b2c8c15f8a028753148418b43a78dda199a187c6eb204d0c260a681a2860f18bca6c401787520e9c18780171272142c27c85070a020c1c18488df119a235c473945109220614467930d211e200440382af29820ad415f87eb1f7622e4444910301f6061c06288d3027e0f0c02690b7206a21d21d4c3a7061e24e428584f90a0e140443a88cd11ae239c0c08491262a423c40382af29820ad415f8fbb1172222407d8187018a04fc6b8804d22962322187c30f10e90e9e6478016861f005ca50948f1272142c27c85070a023dac45588df08b201bc46b830583061c5c9b2430380e21322178c79f24810b663f8910910ad05363b6873681971bc437681ec81233ef43f8408b85b203c45e1407f8c6e09ba033c2c72439006e301827705e1005e00b8309060e019c492910312fe01fc00d89770786032c18294cb0121006e00b814d126e261a00bc017061e01fca6a85fd0a1613e430c8469126e006a00bd4d50196130436c86790a1613e430c807f0bfa0c3c2448cb706064f9c429846901160e9c409862b0c52005c1d4893712190c3e181807f29aa17f436c814d0196130428584f90c32019c182830706122484a589495220625ec9f38f5310a62f341d38f6486070c1c18183ad08fe15d403f848907320c3a1d6c3ad002f142c27c861900fe53542fe8435196e022c0658469074e1b642608937003619e4351801710a6204c31494bc8037032c033801b0646024200dc307061252ba00bc4350a1613e430c807f29aa17f465b808b019611a41d386d909821a8c4298813126e01fc28584f90c32005c03394d500361894314826b123e25140fe812911ee031c44680b11b5111a61828f52886b01fca6a85fd0db2053406584c100ce24e41838309124252c4a4a910312f619e4351885910a621245e68db10b5623c4a47827704ea23fc48881fd212d0eb61d6814d0e390eb61578435126e0afc03f94d50bfa032c28584f90c320c0c182830908ea0eb21d4c2af00fe53542fe80cb0a1613e430c8303060a0c245e483a908d2417445e82bf08eb3ca47a98f7b01220fcca668323018a225a234c2af075a10d682e88bc875b005c15e82bf11f243f444543a9860a0c245e4807f29aa17f40a6850b09f218640338307124225cc881848712f505361828309029a2f2449c84cb08b63daa1a7c1fd04d5053603388b91272535403f88e709220534402884910121b8c06584c1060e0c2488188b505ba18ac6d88275291e22f41d4834f102d0ea60f588f2869f19e4469434d8a8e4a4a187c01700ce)) (q (ReplayFast.packedGroup 6 0x186c37788db2256221c0c9c2cb1159041e45d861b055e041c46a40c9832609840cf80c903d6076c0f888ef04ee425c48941f184ae09cc2a841db833e13ec449949f0cda518c0728d4918b20c746b3833f124e09c44814107892a4452064c193042e032437a83ae8193064c0f581930116414406481f10326085c30d82af0aea3cc446482cf22a21b14339810703b624b44c289790302446c244896483b715d4130861b055e060c0ed892b12621b7424186a510ba202426784370cce24bc48f892883b715d40c1861b055e0bac3c3883f0dd6076c4be88eb12c1076e0c1861b055e0bac3c3883f0f1a2024375819304c2076c352908f086e0e9c4c58fa912d9076e240848312d903260f88193042e07ac1d781db042e064c1d788790c36220c79882cf22a2041c440887f030a03221d7c6bb1191076e43c81930116076c0c293f31101076e04581930b62085c30d8883059e041c0ed887e8193022c0c985b1090603220f8c2170c3624f40c941b999ce341c1148cf683572f5c7e5900e83270ebc31382610c36225c17a846300ce1ae4313819f03261184234822b047e37320c9c4fb0a1216441308627082a0ebc377819f032622cc45b886f11ca07c40dc85f90c0a373467b8e2b1cea06ac3998b748d73067c73b88b303e222da231c2170c360b5414084628d1f1b6c2be91ce875f0ebc28684fb0a12140c44993468c4f0ebc286819f09f6142428186271c724d1a313c3af0d1e189c46d468f8a1a13ec2848503268d189e30d86ef03aa07b417a8261033e006427d80150c4e19b433480e528c60c746b38d49067e22fa313c46310e6239437785a30db61a3c41688b303e2189a347c6db237e1bba313c67b0c360abc37790410ee2215c145825d02ae4732301c491123915464898271125d118e37788730c360abc0ea81ed11b622dc43d82c7110e23940bd80f10db6239a1d7c3af04e6067c84b88b288c3186c00a8cb4875f0ebc30188ca875f098443986ef03aa067c73b8de5044e07b410b819f075e425c30d82af11b622cc44386e103e205ec43d889f11c90ebe322819f212e0eba20ac19f033a39546e282291cb1104e03381ec875f186c163888e865f36d47d58d8c86071b9c2e5426380de2472130c2170eb9076e064847f0906448444040c990f21b7c30d82af05de1e1c41f877b10cd022e377808b075e03240c1806f22dd03263988261075e256c04581830dde1b9c25d85a321aa492c313912701924314865846108c61542064c6ef00de2474377868f0306121423084630192452c20a8fbb100e4c3a064c1830dde01bc373830306421b9c25d86ef0b460b7c0cf8437065e172c7ee8835105a189420991292082032413181da865f144c29a83411fc2207c41388210dfa1c3437f91fb0a9a0004220832e8d1f060c0379053250a1d422a8c43706421bbc2d182df033e1d3c2e4913d106a189420991290192098e131826d0866242a20ac1830dde01bc37384bb0b460b7c8a5913f0e22450c20a90411026076c13185508c4f0ebc398826112b6435404586ef0dce168c3138751106a414c8e785cb0a261a3c1ba837924a51a3e2c38fcb2449189e377818300de4a121d7c88304c321cc04581830e621b9c377826100de168c86085c884c31bbc2d1806f0dce231c13090e10dde01bc0c1916f0dde01bc13086ef0ea2414c86a803705fe492c03785a303b614dc2bb857b0306245c37384bb05be064c181891d0682120c3479225075e205c3d98627103509860c192848117098446a808b002a186c2848887059624d41b38dd1126e24e2130c6ef0e62170444a408b90e61cc404588c711ca1b6c26088b70cf603bc0bd86ef00de168c16f819f0f221ddc39786b910aa0324130888481172394439893f0216186c45682c5011524fe39886db0502186c157887302f621ec07888e78cf2522c465487b916e041c46847318e6207ac46d47318e62186c15788e7110221e488a887b1105239e46a86ef0c360abc45d90d90f1a1c643f8488f91ca223c459473191b621cc47381eb0117186c16981070dde01bc16f88d1110e239446388bb097a19e4078817b122a16ac36f808b0f0a032440986250e6209bc459493d83d60b5a49cc75d1e62230c4728939115924de27d831e91cf24dc284801506ce24f443988c3118e22ec47286ef0c360abc36f90ff1b021e343c387c7107e449c89b88d106f20ddc08388e7116d24f66e8861b09f60b2c798875d11862394456831f12730c4430388ca926f1bbc0ea8d94926b1bdc8774933920e0502492c6bb22ad24866f7822b1b9d247e0c18d0c911719ec445491d8306423248dc523046a3b4466b40b98002002c05c47d38fa6209a3afcae315fe2c0c579875f160d00460ca8010923310e49cf4917892a467a3a2d0c1118115463a28c728a9f1544271854e8a7f14fc79747ed9f8606c437d81d523e51dfe3bf830688cb4e6c3f68464802f005c6994911802e4fd2487c017280d243600b94269213005ca184851802e2142483c0172289241600b93e28317005c0c5404b802e012a480c0171f7123fe00b936891f7005c93d48f9802e43e247bc0171a4123d600b909891e7005c8094599802e166235ac0171f6d007600b801c8a1f005c28745c78b8e1ad432b48f1a4fa4a4430448ef833e425c48048ed8c6a350422b824b0cd5) (ReplayFast.packedGroup 6 0x2ca41398b42840716dc47b820303a1261e020807c92e325c44c38f110ca63c1a4c3c6510caa3c2a4c2c187027d26064c08ee506823b724c0c33d06863bb24bfcedf1df20cfc774497d9cba39924bdc41f066925e6482866892ef0374071817892e74c5c68049719d463a843278e9c92df21e42cb4601807a18040e5496d807601824b5c16b02ca050a4b4c133025605e24b3d02109612596275854a92c724fc6a549618a4e165a4afc53512bd24b64968efc92bf145c668495d81be039c0bc42f185e220624adc7ff00c925667e6866d0a4e241220cc90702f1105e04c801c82a7201440087df0fd6105c20c86af02a6119a383c707249d255e0b58171014d255617182010ffe00724a9c6b5200925461398b2c929f29745218a4704ea29624a6ccc32385252e4cc899504ea26a205dc0bb0e7925264848478928f45f44814945846608dc70f40bb803e1c8438680ba92874844128493f846608dc709493da45a068249cc69d0d363e3a02bc02100ad1e963d2844c926f15643b449318ab2381a497c0470086199a496c23f1afd24ae2f5821092530a8c0e849279c22383434e8de692432b2c54f8ab714822b644668a6c8e63243423d44f18a36156417f845f0bae204427887b50fa21cc2350c01f0d422fba489c1030039242e4858233043635aa485cd77044e39c21b0c36108ed240e9a28b6291df040c07f801c91cf19ac31882108beb13ac2fa854891cb036c461c0e11185236e023836891af4f0c7a548d581aa029a468c2e501a205e2465d14d137923261738187120e3f42341c0c111450efe6b289211a890d8e1b1868328560efa1d3c1fd058a0e9a463c291203d230e04587ff11f2018a45fc49f098d22ee0c780d3271922de162905c9167149475348ad914607923bbc21f0eed06ae2eb81aa913f007c08b8fee913314547e04897a12e225606c83dc912704940bc488f911e224c6d984031b11224e1f583ed1b25223e6d68dbe911b01140bc48898cf60ae48bd4885831203ec163813e91072a6c547857d153d220611f93ce8bc3149c57293b50bc2178c17585908a7f147c0d1417582ea14fa175c17505d517ee0ba85fa90ff05d499c487b82ea51c243cc17528bd21de0ba8cee802f05d400b487382ea4b42438c175240121be0ba9404824f05d4093486782ea4e920c5c17503151ffe0ba93728ebb05d489146d582ea4e3a367c1751e751b060ba93ec8ccf05d47fa45eb82ea17aa32cc1751ed1189e0ba9022812b05d404a45f982ea1b520bcc17502f1131e36c933a8987061c96380e888230eec8b1417582ea196420843c78bce2f7a0bac17519421044656851701ca1d720baccad08220d0c1e38c0902ea10421e3c41106160f1c1f28626882331c42618ca10822421464d44c38ffe1b0426184c70d9e17e2208c7ff197a4ab4641841107ce32b421b87ff197a1b0426386cf0c9e199c5ce4827a416404240dc13d00c11ffe88e8c7082eb05d48a4475d97d205d47288c9b2442410c65e875d18711ece0788d688f23111c21e8b2488832c842208b1e878f31d41e38c7f17ee0f949338cc8878f31d41fe83e7078e2f823aec5210f6515462ec825925ba3f5ca0944c586fe1c120bac17518a50c9e04c9458843b004c0e841758d9e05d413783270f221544652875d2442085c26184c509662fa4085813d046608745db8c0b17f6007c2f3862115ca083c2958c0f0522300c5fc83f31f2d1d763ae8c11046e2f4a3aec233046a2fda193c6cf02ea09bc3ff875d0aa232940548217064e206c11a8bd126c2310240dc0a9064e15446528bb726c22fea3ffc551194a3af46238c2d17f608645ff47b38456357a3c8c79118862f6c1168bdc8f232ff45e9822f17fd1dde12c91a48ebb087c10d8c108ea31494119910e8e930a0c3a4474f8042476a399ca5314aa120c52d4731a7de0034120472f8a4608a49d847178476068c39d87391056208c30884ed20991c0e11587fe8d73145c01383188c4f488464d46058a3207ca2fcc66908b515462a88605091217e42618ad88c0b17e426184c5159917e62a884c5099d15462628abb1586130c2418abc8a132b0c2418aba899f12442408ad288d3273c24889d888c700f40f481ca88c307ac1674415882a2e245c784891701105620a849109022e2a20acb8509062dfa1e6c607093e1a8a17cc85d0f5e21643ef82f8875f18bc84e43a78e2e4d9c13686bb11190bae2e7941684c3162c2c6850e83e3185c30a850e83b704c47f241ab811e0fcc1e641938a42100c1bd86972556212a083c38d25d103260a491028117239443980c90c3606ac0c981eb020e0324045861b03b622b416281f111a2445c377806f0a1a13ec284850311b6247446b41f18dde01bc30d82af05be12f433c88db110e22dc2d1817b01e2098481281f120821c0c444885683e3186c157819f0e4a07c2130c61b055e067c3bc87710e5607c6429811d20f202a40f841db802a018404584fb0a1211fc0c8887106b652e41cf41ab912e06ac0ed82610dbe060430d82af05de1e3438c8fb50ddd098643b892c83b7076c44b41f18be609420edc1ab0c360abc44c41ab8b82041c1b6808b074a186c1579151222e22ec44388d103021b7c1779397091a19e43c6878722361ebc41f90eb202e06aa083c08b1186076c08388971e624fca0edc1eb0192))) (q (q (ReplayFast.packedGroup 6 0x16d654c8a9308722a520e3c1c703c911062208a588b5316a42da426f8c7609ba755c0d906693a9e2de807b03c93a9618e839c9d47145c28e8ed69d3b2254908461399c60852084c29d0211183630984e70c193a5e11d8e9a9cf328445724d95807a30ee0ef9370969f3b2c1148ddc968b18d47e6421399c6084a59dc8fb076d0eb61d68c3b16090aee15d8b450582281a197cfab065e0feca59432f9f5652d41974b379d0639fc19f8e8e942314146ca4a059676281459b8b4e85770af415d8a1082eb05d419c4e778686383a5b9c38b08e11206240849116e539be73c82271afd39b670483f31a95397636e86c89c3308ec9c5492d925a379a59dcb3b1409362670c93ac998314dc6604cf799ee0dde6c4837690d72a0c4358abc97df2fbc6ea4e598a463e9a72acf29045239fa196c6fd0659363677388f387fa0f9c77043bf99c623ca112c225077d2e9637386db174934560498021177133766c68d15023233726c6c11b022a36320bad06502e936261be8f9c988331041ce413582d23622096c135025a05e2729c90908f9082e07f820a9c5713cc8564e1f803a338e04e8ce29713098458bc5af0a85223e58b888f080e2e22703c519226a3eba1b2c56b06c937be9bd85e711ab028404e88d5041d2c0e6f98c7d19d915be58188a08ad715ac2b74dd988d60f6a383c55b0e0d0dde68783771e29374679487051c25169e2d38bf58a322fd26e7cd1b06e63d1a6ddcf251b763d822c4c5890ae537366e68eaf067a3ae26e6c34106863a926d8c0291b61371664d8a7c9b7f3bdc69581151b4536ee1b98d2c9b6b2ef46d881a09b6715c42fd4589a3321622480c25512020942607c023181d36c6010802519b936b66d08d29022a3bd2581d015065928761ce8b03074528261f58f94940b281450e82b51411365627b85909b272a2c88a8ad69b13058c09f45f58a2a17d22a8c2370aa1222e24f9336856f0adc445401b887a006a1e6c2c107990be624482f891d71b74475443582ca10d2437c03910dd214630d88508317061c0c5449d892e12722c3c51f0b0d14f6372853c8e0710243814cd18bde33425a5c6e1169516d60bf902c86c716d41b14361820a0d826b8c029235d098604582609ad30e3486943d78cfe0f5a6b3c46b070a13d41b480131acb13dc1ef4d63897e45ca6afc2c12915053e1fa814e9abb03fc9f24d49858e530a6a2c48b26a9350e37093ae9a830adc8bc46238572188a69ec8f50a85289624d8a249437286424e8a1a997b32f45454d37a8b63b2269ac5d90e9934ce4b191c69a4b4a6c790408784a2021c12a4d2196ae1b745ac4d0d8c3623e44c24cf79ebe34ac1b98f2297130fbc5c48f3298772d3c1608a08931326241388c3a99df3b24754837b1d89338e050817898d3004c0818c6889430304074449d893a12845d24b6384020a9259fcdd91686111c59f4b17a0ce2d8c851888e9433132c8d18a189403280457f82bf162d2866385849109262862574c6dd15d21342670ca7d153a09dc5244cd9953a29f413a8a5e995b0cfc7694b2d965a17e2537ca5b195a291a522ca6f1489320e641934d151932966528a8699a72a641878a7c99a30a541074cc988da12c2661c49915bd311e6238cc31532112456b4cc3888a111c54e4cbd93f60afc56f4cb785664a32656c2bf13c532969908ad899430ad453a4c9b953e0afc4f54c83857a0aec4fe4c7f818200724a3c437128d31d62fe8eca904f00844134bff920e2ffa638d20d0351316653e939f1531246653e8a99152a246454945ad8b5a16bc0f88dd698a746dc1ee8bcc988f2a4c560844b157931160ba833898870bfc69b4c418ba241449624b5389122b325a3c1fd05492cbe2938c2c95db242446d48cd968a2d1c5978b53119a2bb261cc29b05a603f48314c0385ae0b4c1368c02985b1b5430c4c11868632a2607c02719b118f631e8542981742d467648d585c605e20ffc1ff11a92f0609b8bc105ad1b0e36186d30ba1302635e8c44980707f41564bc1848a2f025ffc8ef05a52ff627984ff0c312fee7a88f27067e3e2a5fcc51d08061a5c9e34bf78d6a007404a80e897df17647094b15962a423c57f46cfa8524fa436742a388fe44520b7c2a302dd2fa62f7824e97c715942cb496392c624fe49f82351b512f862b2868897bf01149784bdd885217e25d7c04503a12d2e37186d9175d24060fe82d28c83190448046278c4e2d2a4ddc9bb10e52f6e75486511e5106ae6bb8ec11d963aa47f990b903552f4e2938bd190f216425e6c68725f92f2636a906897871d747ed4bc1855a0b4a5dbc35f1fbd2e86937833684db1b1414a826c973b13fc7ed4b8b8b66075437782e70dda24142fc4b89880a223a5b1c88f0812419a5aac56516971a042874b2da27618f4287495192a22d52592c62b04e63ffa342c6b5238911a6234848109062752105c20b055a1a142874b1f84160ab434383d8960f3e3c3288f8a960711ac9514af387e6102469a4ad38cb23f6a565ccdd19c60fc46704abb897251741ce4a6d94da10142038eb294db3ab42048ed48c7f100c6bd463b8c7e18ec287429783aa1bbc17381c3052e1ad40bc447b921211ea509c1d10a0a08522b7c56f0bf121ee0c3887a9407346c687833f1a5927662b4850e928724444a142cd852e0b324ddc29702f1262e2f786889313) (ReplayFast.packedGroup 6 0xc447708cea9cd71b1435d8bd282130b944688ce30211389670d8e250a36389a70dc5190a2a144c71442219cd63c1474a8f9f1c363e442ad822082130114084465f8a8e197a72cc1a9275239625d5caa5155a2a3c555865d1541275e8d589d684472eac6ea82231bcd3a5e0b880a7167938fe36e84d29c6b27dc56c82b914e936fe1b684b8826701a4099895a9a9b145c1894225859e0892660cced1a6208fc66f4b7d94122df2495cf9512552e460058e168e9303bc3a44b7d9b122d646608d58942f031425c44b5896a0b4224bca17092e2e42593c537164319545be4b1d87ca3532513c6bd1e711a7e36c869e921b01c45704497942e289c24b8bb08a8717e42a1890c96333ea424dc23114b1123e2478b21164e126c58d448f891e2c642488b1c891f123c24a8b229ae72414a4f4d6382ca05c434180e897f3491412a495783ca255c4564b4b811e0fbc70b4a238a6e14d471a83e51c7d276628c93810a99080e0ce820289e30dd427847178d321c5a197d1971259082e21b832e8033006410547ed87ba288a31ec5b90c7915b62658b4a838f01dc0e341e38ada078a20bc19f082d1a160ce89d88a1b065c3f6422b8a1a1a120d6c22b03591b3e92f86ce963f1bc44bc420384064dc24aac19f12a913c61f684f08e2f146c38b474985ba358a110c2210e912b361bd8bf89447028c58f4a218b3a167c40749d795b22b3424689f6840b2cec1dc8205167912164eb84f72101120e2428a23144e120c5104cfb8bfa27f266dc49915792eb650d811b0232336a49ec0211279277652d89e309322952242c9dd093212145d64487890e36fa50dcd731d3e045c67d420d81324bac50d820c91a727a44fb89f911a6263267ec0531341087610e85f899cf33f48a48ce683c7078c99841e183c207b246dc8db1e5a3cda44cc65111312c265848eca84633a5c9a18231046a379a7d5d0a90c193ea68c68fa927113a5e9a18e971bb93ea632986551f192d565aa82aa97b72f6c79246d399c608320bbc1770da63f7a7d3cfdf077216e419c4eeb9dd6101c1f68d9e91f72cf447d8fde9b1b36347d2c01f004a33b26c6cd4b0042337a243cd8d090d3e766a58e0907ea384a7b3ceeb1eea0fd46d14eeb9b523dec1f78f8893af487c07e8f6688d311a44eb4dff9efa3e0c1f68f72930326047758ee29bf73fcc1584a09941222d46ff85151bf53e6e2a38b589f2f2cf41de4e559caa37ca7cac2e304193dbe0ce8bb7254534966928e0a976f007459e8bb69e0717641148ef1a432068a737c127027d0326064820e9b1b046408d8cde9ad731b48dc8c04975739bc11c82211ad52dae35890c493af275c4e849dd97562ec24ebc9dd0912275a479c8f31e0513263ae84c88e133bc43848d8c8bdb17b45b54f6b95a62faa7b4cbed1a1a12e27b3d081243e13fc39846d1883e0f7227cd0770da213e2618c0431861088e1118d4a9767151c95a4b4b96961b743738bb29e87475c3064f3f877a01e479b4f398d7e150a31ec3310c793cd6507843d14152f7645e8c448e131c241f283fd06e63d9a1ebc3d704191326844846d17ba1322795c5471b493c5e4dc89d5057e263a73bc5231c3348640d44daf9e4a3ddc1f88f8c998f0ff41f28cc6971f0bec1808f1e965b14dc0794a1b8bde466a150c1790542084a112c20f0449282645a85230a323d0a264c75d21010a9e15384c91412100c5c74a098992282479c45ed89062d9227cc0d308621af459642a5a29a26f415242a79e6a13e479f83e51f350a9615382a50bda4c1a385ca1b0e152cb636286cd1659346673b8df29a23008c6764c1198da304464e48db8ace236a46ac8d504212e3e1f68f2a9197232c908492d925a3864709823d1a952dce6188cf696bf07f41a786c5054d04ae099812b10fd0c5618a858296b34f6c8508daf07e2363a5a6c2c527e12cae6e2891892530114494421d8ae20a7c10e8870961b15647834af796562bdc13b827116652bce5868b5895972bcc5654b2b95ee2cac1398b4c95e72bcc6888d1895f33c5c57c4b099d520fc47604af9934a014c4fb4a15943228545c7447da4e611f24a8c95114b22c2413a8af895ef2964582827515ed2d765438ad704ea299a5adc179066e2cf603c801c92a32544138827716692c3e18694c8937f159c5b9463b8c7643da00dcb3d16b626fc5af8b5d00362c3a7acca65158209d45414aff93122bfa446c04111192bfe52c8af504ea2bfa646cc8d0e7126ee99889ba9eab017c35a4f5181ba3d2e3ff80609e8f2f342b991029e774c6c5474f3394fa29c415a8a9e9e63349c1f98cde9afb0ce459d430f951a0c3c56c45ad811616b4a084d75a08e4d7c0424be997d23ba2536c55b1e0d28061bf8f3085770aec500463f94da35d431f8d7c9e63008c8244f2f8ab641221b4c04306d10c5680183149e5b010c0bc4f1da292377278bd39f1e2327a40298998975712345d54f0f9d5244346ee4f0b8ffe018a783c51f203206a277fc75d07b13bb67858ee307e23bfa774c24f24d2095225acbcd09691e4691a8f808b0b147c2c2444194b21e442204ee79d763b241ba8ec49dcb48347d74d379a6e3aa2770c65318bd053613f814d035110b62168ad29dbb04e40344ed799c6084276ac39700d12d3e5a78e709da7092c30e4eb9831a1bd417b4eb3842e0b5a757c55b0ed1)) (q (ReplayFast.packedGroup 6 0x11544f9832306360cd4789415b8516056c4f6428b93e203d44fb810913f2063c270845513e618a4379911308fe27ac224805d222e27d44fe867905f217f4138c77b0d3d056e4f880f513ee04244fc818f09c211544f9862913d61124808805d13e204244fc80f513ee1bcc4f5911308fe056c186818f09c211544f9898d03021fc404289e102b2466419087db0689056e18687150e261eac3de946106420edc2e8834b02b504264f880f513ee063c4c6805d021227b41a389e9051627ec4f5830d0892151c1388349217a20dc13b82750f521eac4f789e113c627943b8882f00f623440f288c101d6425c0da86b103de07f414789e6868f16cc4f880f513ee07141a3854713d50d1e37089f1021227b42e5882f0f5627ac1868449069104264f58109051627ec3708547068d042608489e913e203d44fb86b10b42168c4f789e1222e46641dd8c8f208a0644a3589f506420d2c4fd843708fe27cc1e18464868f27c407a89f7021227a44f5898d0b9620bc41a87ab0f5e1f1c14589fb08920d1c19083af13de01c486789f319f60d3a1d7c9f101ea27dc02e819128d60edc4fe847f20090d3e3d58849068e195c190862525ed04264f5898d13e203d44fb818f00ba323c4fd84490a8e09c485e883704ea27bc4f089e5222e01ec0f28109212d0a2e4f880f5113909c632f87e2838b323c4fd40f581ea11144f540f5931a060c07a89f913fa38fc4038fbb038a27840f587f113d109b631a84570cdd071633080f581ea27ec4c68183261e20343c789fd038a278ca6289e903ce26340c1930f100e3eec22141c5838a279413680d913e509b607a89fb0c5207144f289fd01ea27ec4c68183261e200c41f88010dce132c25d89f11a2609b44f48fcb1136279c15787d684db0e9c0f389e71fea47320e2c0f513f626340c1930f13fa2014424898d20ae27844f885fd0a7a079c4f440f5931a060c987880d0f1e201c7dd88010fd61f043b888050fbe1b9c2e084cb110e09b44f280f513d2234c6c08271055e278c4fe886113ce415c4f0828b13e6034c31a845710ea514419082a5249607144f7843303e219b2145c9f11a2627f44c683af060e0f044fa9103236e0d2c25c90d5200627ba07ac98d03064c3c4008771100e3eec406878f04da2794401883f100a1f7c4fe834f0c6a27cc1d783c10516279c33d80f485171a3c4f693f1055e1f044c68b4d13c60a2c33c89f522060d2c1ad90d513dd0d3e4fe93f1055e1bc4170898d03064c3c4008771100e3eec406878f04da2794401883f100a1f7c02e85f90ce603d45a689e3051723ac4f840f593fa1a3c4f686f127e2063416e87eb0dce12ec4f382d511da27cc317862d10260c842d185a113c227bc7f1834b06b627d48d580f484db1b9c4c6818300ba034471c863703de0d3c9f886f1055e1b04339826d13ce0a2c404c15501090d3e4c689e91b0227a44c689fd14de21841a789e68dc719a42e886310c660982330c1e913f116ce2d18ffe88873ed44f0405d8b6627ec4f5805d0896110c4fb880913e5017602e89f90b6227bc4c689eb0b361b3437189f7101227cc33090f713c9202602e936d13f11b8e02e89f90b6227bc4c685b313f61b8c364405d8b6627ec4f5859b0d9a230441a88090f8e263402e865d249627cc190917d25ee10dc9b289f68b6716cc44ecc8f13ed16ce26585b31a2627c22d9c98d13d616cc4fc8f4108ae27cc8c389ef0b7a098c4f045b393fa26342d889ef00e216cc4f0818313d6166c36e92cd113a0c8443a89f280bb27bc2d889f90b36017480989f680bb16f44f082df0b6227e4370859b0d9a4e644f589f3088623042a384bf0c5220bc7ee884911c243dc4f2805d04e627a44f188b713ce19ec4fe501383064e8c4f5501183d627a2802c9f320070d2c1ad89f50cf2453a347c98d092a1b740c184d1100e20c43478fff83ce27827fac5a313c10f1601183c52259303e6d88c0e91fb23f448a4ef18a463bc27a1c73b1056183c8e985d71d113ab67a188329bbf377c68f8eac8d4b1b7c3524ff39e4e3c541ba8f229fe30deca484fbd9f7a02027f6c3b7077a05c446d4feb9fb6420404f80e89fd309147e24913920610dca164877833a1ad443b48cb81ba02fc0c3819d10ee01040c5891290ef07440e788a310ed225644a88ca9a4b51b46924433866210ca7b3c16b1d2d3b5e0b4905a9b7b168c6de46d3957e151c56046818da6235407d86811dae0aaa5aad3cd257e2d52775ceeb1ecd3f5e009820118653f2e4fb939f13d12a16540865d15093f069a88a888e634f343984fb988462b4a7dbd21b151906ce29b81b29f6323e40744b01a22a2c021f1c3e307f23dea250c0cf09413e565d781e49f23147c8728b749e8b18843364ecd9d9a37ca712c51f1c4930c69e48c311d013ce61008d5c9e6f00d49f74f2d9aee3aa41f98ec09dc34c9c7a28a5a9a27344c249849113f93b5e61786010a0a235274ad31904a92f565ea8fe89a272b6424f89f696ab186c5aa491381ba067404a8977122621ca671c0d92742116a1b3c50506cd297e13a8a8094272af49cf8a82941b28349cf8a06808b0114671829d14251dfe5388a9314be2a543bf8a968b7f338c2df4a6f990629ba495c37b1a3d242e1ce9039149516fe76b85bf125521f6485887c99ff240416b4ceb846e4972188cd1319fe) (q (ReplayFast.packedGroup 6 0x3042106c4cf16a62b620e4d43b1489056e5248a4d1326290c52b8c2b14a105160ad8df681bb2c0458d4041830e010406e80e922c219b483d8171028a3d0410686ed01161ad40e489590ba10836020818701ba03a48b0866d20f605c40a2820d1306221414b81ec841b022c7aa8f70828b03ec81d814482a7274488a89b8808303740458271008218dc065866e808303ec06e80bf03c20104062866d20f641d4634404185c603ec05f81e102a600f4020887a83c3022c00e4153818a02fc06e80fb02764fc49d0815303da04e409d80c5017e03ec1718187114639ba0a9c6ed20f60aa475e88e681bb039406e845708b203ec171818702a608340f0836309623d1c03d895c86c7054c1b591990196037422c81e1030e054c1b584b108ae08341b183b927420eba1dcc08b09ee179c4bc43af85c6037422c81e1030e054c1b584b10d0e466422b820d2206162481d865b06c6022c46a83b50bf617e418d89790a5a0fa40f6436b83c2037422c84b102a6115c0c382e3067216e427f93a108b203741068687285e17ec46a82c904a907860c3845908ae03740a9820d01f605048ba814308660b1c1b581e106724e8495341e1830e10cc22b808b121e3e9c1db948303c10dae8db836b075e30640f143afa5b251343639031076d0dae8db808b067213cc27e84ff206223ea106c0fb07ba083421983db1fb61a1c5e690ed09fe0ce42c4420d87ba3324258846b055a0eec0f1833909fa4cc47d341e3876e078c1dc415381ba115c0c3820d02a60f7421983db066a1a1c5e6858921d9054e106815302e2115c1ee80dd08b203ec171818719920ab444681dd00f9083607d82e312ba037407d82e3030e05c4106895b0281083610682c900d6037422c82e308fe12c4343910300864dd42fd807d1a6607a452a8993123a295a106c17101ba03ec1718187028604cc09f415381f6054a06ec0fb01ba054e171895c828b37bc15640dd81ba01ec065814501ba01ec209414581ba022c37685b100f603ec17190510dc641bc2f08b3d05922d8a06ec0dd01f6061c0a2814100be27bc0c380dd01f605140a182c7055e115c22c84371426083488e8152841b3bac0f681dd0fda228a0a9c18701ba03ec0a28143058e0abc0a0804d075e061c06e80fb028a050c163817108ae0b8c08581e103da0774451833501121fb4232932505620a542fd8d97111e258c5048e16828b037422b82e3021612b40a282c7059204f4106815311960dac0f081ed03ba0cd499282b11b2e228c4ab823301120a540f985fb14110dae06e84ad028a04f4164820d02a6022c1b5858b0b1a241437682c905c61784334415388fe116422b84372742226c88e8d3314a6293452a8a5b132629448da83c30646054a48cc31d0a56527a465d47d07b20f6c3f6850509ee27c450e8b8b257d08360a282c7055e08321b5c6ed237a3102106c45708b22462103cb591ab24e747ce414588b205140c380dd01f604fc0f488a302e2115c6ae820707ba3ce40448335072e374c026810b041a226c79682b112fe08bc6fe81f31b2d08369f893d7075d05160c380dd01f604fc02f807c81bb03ec171808b017e25dc4518b3d028a12b409c80dd08ae03ec1718977017e228c0458b3d06d6031491893a10419037606e81872546232c446919109ea3a920a2c45701f60b8c4bb80bf1146022c59e836b01ba061c43f814486d704dc09d8dc1008615cc629836b1b7213d418e49f187b21fb4282933093df07a403e43e98c6218cc36282e308ae116413084b90962061c19c89ef229a115c31984590c62098425882e30d8a12e40c3833913de2f341ee8fcf0c6e51242e08645027a04ec1f48a0916b22b2c6ac8d890a6e15240108bf493df15a42c490ab1ed50fa6376806708b22af4541847f086e36ac22b8459211e0abc4d0889b01f60b8c04589ef017e0fa24f7c8071f7603ec0c3813f13db013404049eb9d363be43288efc93d3008492749e7842e4ed24f2c19f2492012470f49e3842e426c49645a78042169a4f0c50f11ee071a4eec50716d1263652785fd14b519f62eb8c9089170b6c245867d097a4d4a476d0b10e7a1c3439a879f0042156401a835700b6117461f48e192c233342b1926511a7149c5f185fa91a305c44ad489d866e235a095c12b00d1226e54989a114ca2af455c9101155d221e79f91a690c30e1c879483782ca05c4074482f84723bd20e1c013038622b2071c0e301ba3c2a3edce2b066d1ef611980bc8f57045402e43fb87f6046405b47a9804208d41a484ed21cd1dee0f9871582160182389d47304d51b060718f508d3f02fc972468f9fce02da330cb750ed21cdc274926c8cbf0c742798339244e514232bc5130a9644448044047808e2572316d3d103d916ce33d82b9213d14f670d851f1f15119605f92a883ff190c1ec81fe8887147c772443381164a1c49943e9967a25da1d7ca9114fa266c8e58a9a869f008491792ba8693148c11a8e18868f291c52a89dd14de4452147ccfd15450a2e0b580fb1f2909c606d818a838b29bc4b8415b82b60ffc58e415b9bea0fa46a341098dda03d64b785d080bb27c407a89f7038a27c407a89f7021227e44f586f300ba11240ad89ed285a444c4fe845508fe12a42fe89f313ea18a433c82f904e1056e4f880f513ee04244fc89eb061a0db40ad89ef285a) (ReplayFast.packedGroup 6 0x1e047e9873b03460684272800303810b9e11c80250eb50b967f88f6306de3e1a0f1d1990ae6078a171c38928110b862018da8839f04fc0e7411f891a19e4078817d0f1a1e1c39587af107e52b408f90e908ce1a9469d808f0d410a3e1fa928284e30a3c02e41f79dc63c242628de883eb22c439d882b0466194420386970c1906de3288da8827f04fc9dd91e6834b1cec415867c82e70c7427b91e2809f013c37d4167870a239209fcca9189e305429b8c6d0a2e04fc0b9816705ca0b9c17081b723ce10bc8f285c1180a30840d287370dfe324c2a48c9d0c8a19440728a5d19722f9429380bd242e325a0e6c41f08b505b628b9168827f07349018c4f180231b409f8c65181a00a47d787350eaa05b462e8c65181a08b46369213198a07d405e8bf083eb484c17280e5193a3af49358cc719aa31542e9874e82db08b46148c15187a07d412c828309da07da09fcc6d036e305429b8023027e039464e86550686381c602413f82ce05b4026813f07d201720e6c1b719620b8c17382710aa6156c0e68c2084e331b40118ca904e220a439f8c35180909c66368ca90a2e0dfc2c185c123c906de5e28271036d27be2f291e293c307947538e849377107c93949b9a5be02d24b1c41f12c525e618b87950dfe1e64415860f09d6348a4b1cdd9002650824abc08f17a924ce68781151dbd24c618e84f3244d23f61c992e891cb359c18f45898b123d841b888e51e4923ee12392a091cb374c7b083751f09232e13287d50e7e20ca461c73d004a08fc5b645898b1234b2084c4050211005600a89e08d6b147c35a46c184e21b02449c51d1a7121ee28b937e8d9709c446142a18d960a82216c163085921be13888e4905f09c44374465819e11923f6c30b181d16de2b490aa838f16dc0e3467380c204bc1388892877f0b9c1df465f861637ea102c19f040918b67b78c18862b147418a45ef86fe3cc22dcc5231e050a862f782a08b2709c47a5442d82e210b20aac1551e31073e44681ce8a071b8436d8b78899f4f7c9df4475975a286c68181151af510be2b4920313750ede218842f0a820cda1ccc21726550d1ea3c831c866301746898cdb158505de0c3893282130dbc35c40f59b4220bc70540dd89e60c7406e84fd09e6164407a80dd021216e47ef8079076e15040bb83bb0a0613fc27e84f305d641bc4ac8d73068e01841cd847f0c4207ac19881ef048e0e6402e85f3086e19cc2ba83bb222e453423a859315d2133a2c9ca8715b223f453a4399991e12ca198c0f50b720edc19881771fbe05ac03c80dd021213f427985031ae6173c1a38061073613fc3108bdd18fe3a5a1a3d26f01b904262dc83b701ba1fb408580f50c8a3f7c03c854102ee0eec297850309fe13f427983a5279a1704175906f05e22f8c1b688f9003a35cc0448ae5042e0422178c2f11c1e145c6f942f18a3214947924109821207cc6d28d870a9244cc5dd41099c1e372470282f10a91037607a85b91fbe01e40b88165076e0cc40bb83bb01ba0d1c07480650cbe0e640308041095a032c0ba40dd919616e41db80f509e60eec0bb85411fbe059418f903900f205ac1d2834701ba050464790391b1a042426fca150e1504267c28f5f1a5638342c98f8681bb0d1c279810901b90d1e28184ff09e631fc0728f4481bb11fc647850309fa13cc7b484b9055e18b49958b1f1a66037207ac3bb01ea16e47ef807902e205941db83310a0613f4279887b068e137c46548e7a3a2020a465c4f31d490d1e27e84f30b2213cc18e85030b720edc0bb854106623f7c0b2807901ea05c417585cf068e137e03088f909bd0d1e2dc83b707760cc47ef816b02ca05c403c80f503d613cc27e84ff0a061504137887b07360d1c2dc83b7066203d422d43478c320d1c686813b01d10d1e259902105a60cbc5f4834690f70c8418f80650b2e40e443d81eb1206226e4ce8a7f14660244554487b933a2ab45478aa91556060ca3745938cd22f5a270cddd1a3e3aa226fc45b01d112be63f825481eb13cc2dc83b7063a3f7c03c8165066215040bb83bb09fa21ec25784e101ea164c81c84f3063a140c63f854109e603d427f84df0dee07b226fc0f509be2f7430c8a8f15562ab47cd8aa281eb1bcc07a44e189e616e41db831d095e3f7c03c887b066215040bb850309fa0e7488b859117fa1bcc2fc817518fe094414a8254895f16e47ef83bb02ca12bc270904503d921ee030812900c912be07284af09fa13cc2dc83b71fbe05c4281826f02d60cc42a08177077607b482e81910dee2f742fc8cd11d2d12be27985b9076e3f7c0b2817109fa140c137854102ee1bcc2e884df12de12bc0f58a6f05ae253c74d47ed89e60c72361c2510246484235ac379006a2dd4498855906f20d3c2468f908cd32dec3dd465b84363a4a1ebc1490192440c1eb458986f23d82267ca8d148202444d5443382d63ac47d34413834e146439b86ff0a9649d429b8e4087d32f9408a8c60877305ac0b28140875f17947dc436b9d4e0cd21b1c58d1a7a0982138c27123c90aa624884951a3d09c602686c304e2482462e427184e2497c17182e5055247fc072832f23810aa690282710d9605b41708bc1049d0a5e09c8ed484e309c40728c9c84e310dc88e8c6d04e20a5c1b68d6b07ee0b9417091e119b23b7462b4297980a1c146364271886e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xea61d48c888cd74eec1d4815d095632ea32fc799022e5072255cbc7191231bc29084090c250ea60ae8cbb178e0ea44308c6e875332ac32f8ca30716333460383a908120fc45f38bbf19310ea601183a9190219ac39d84aa8cd712fc25d87d10fce4b0c64c8963193e193c1a1844c8cbf008c45c879d0e7e12ac603437d897a12ec45c837d08064ee2309c37306a61ec48ce456b8a4225e2219cbc719460df463743a9867e0ea41acd01524550576219815d197615ac309859506da0e5c6118ca31912100c1ac879f0f26190e4598c068c2716541ca8c6e8ad710cc8ac452d867e48aa219d2090866301a255c8cf18a110ce63785c118a200a465d8cab0a2a1d8c29b8c1682bb464c0f48575009a10cc0ae803d0ad242aca05841082bb1adc260815102ba1ab425d89cb20b22e52219d193009a15d435b84c1097a05440ae86ad095616541c783bb0866272482c8b92895707a48c94433a7be1a1c86f93931da90da628e8bca86cf0dc49fd40478086011a1b2c6131c6d08169778a5683ff1a5c1fc872e82873ba4522412b8b123e2a094c96b16c5049e07d82c70285006e21987090036115409481270256006c09480df030e256c00d8129063610cc22c81ff0c3a08145c18d6f151d08160c381290036037c18d820503fe049c219870908b2165430e93c91f2633ac1588b10840b515c46d8dba83ff510c00d80df024e1c2422a818716c621440ff93e1048e119433541ff824e04a438481870b2a006c045817709aa037c5b1816b2342510c18d843308aa116410284fd0a0a0d9481c856b008607fc00e43659e362eaa102c59506d240e42968251040a2eaa095c4ab01fa248c99f81910d764e4c23c803f250e07b47ed919906cd049e37992cf224210cc00d84590252049c0f5905103d230241b280df063604ac87b9039151e104e3b39324824f197c09492cf030e10cc2e68a53234e49bc666801b11c243cc0f481eb0a224b3c00d84550de6293489084590826190c2fc906308661c2400d84590252061c06f8b6300fa04ac3ad91a1052a25bc6b78bd9024d25be5888aff1d95104e89085c108661c24094810b04ae034409584128cbf006c22a86f3025249bc666845912de190c068865f10ff05ac5b1465f825249bc666801b08b2115437985cd12de190c0688709030e095c967843314a6469c52688e121e6170408581e910fe2824209c65f1ab22d646bc8d890a6e36c43b18da91ade08cc20947638ca2495c467465f94122a4c6b793251b2e36c411a81a90e7a1cec390879b0ede02dc13e86511b76197c6c7443380361154219812908e110ce384801b08aa04a40c380df06720cd427e843312b60502384c0e5003519ae45181ec824f263452c401b830e1d8c0b880e9011623e449792c9027641742558127243e04e4062866b02522c6c59793d7191e1874384801a965f061c3b1817101d24b2409d905d024e03145b683350cd62cbc5228980965f1d8c0c3817101d24b2409d808b002e2db44c3919b0d763f6258dd2c9030e1d8c0b880e9027641740628b6d024e0cd43358a9313022cbc5414763a592049c58d833516f212ac0c388670cd604a4a16859511ae1d8c5494b1ba85a061c9648b7901d2033c2558127208a4e147d386bf0c5a2c6c1de476391061d8a5bdcd850682363a5bcc08b01b610625b6c187011605c403c8fb096c7022c20c466b82520c6a31cc6310cd5049e255808b030e034c45d80c5017e049c59e83b7211213fc31c934a96b7034c20c4b53925e2442597cac3057a293a596c22720d52c7e28f90e51f5d2c760d38e5896370dac0f64b0180ba05f40bd899895a7037419c9482937f25744df942488e30cd419c84fd01ba11c4565c3b312b9184e679837f1c9904fe09f8612875f04fc1d7492f827e24ba071c13f01c5011e09f8046825704fc095488d827e2232468c13f11a1238609f88e094a704fc7f64681827e1a02022c13f008916fe09f85be826704fc0994a51827e2cba2a1c13f0a85236e09f88da843b04fc10e44c9827e1322526c13f1dfd25a609f896892b704fc4ad4a43827e2d6a216c13f085905d609f8174943b04fc5e14213827e084a096c13f0259286e09f8bd0942b04fc73549fd827e2b4a2b5c13f0ad50d9609f836493f704fc5e949f9827e30b24fbc13f188927d609f8bf693e704fc5e44977827e25da4aec13f12b925be09f896e8bc304fc2f042eb827e0baa2fdc13f0bf521fe09f887e90f304fc43c4873827e21ca438c13f10e1049e09f812690cf04fc43347ff827e1ffa3aec13f0eb91b5609f86d490ef04fc8b84667827e3f4232cc13f0ccd17ae09f85ea8c2f04fc32c4599827e166204ac13f012917e609f85f882f304fc0bc42038de60806254911283a300f44f99303007a01847b889f303a248dc921803d10ee0b24100824c83a304fc01e819d0c2e3f940c38f550082031410180e91b6607424f9c03d0c3a4ed4921804100c127c624c817f10c640fca2342e1880a0b82472ca591492295c526865d14a11b4e3698a9291a705c49c3478180820b3a3bec34328a91d6e09f81870ffe0dba3a7c0c513051bee02e86a5996e3eda313c6c50c4d1a8609f8fcd11a6527a129c1ef04a5139628c8b2c88cf04fc4468bf6883304fc0c38418885f34cc8fe887c87d30ff41ff8da886df061c42841a18efa) (ReplayFast.packedGroup 6 0xec0af4363807620e21acc03b102d0d4e01d88128657061c0a092c710fd04ce06881328653034420c420b9a0a0b5a090c0bb0a4e022c0908fcd20f6256431886330c6a159c2c58069250e05a41f0832924124ed46be889d15262d44062820a865304847e686350c62022c4ac858b250e02ec83d856700d205a41f08e1517d505a607e847c824302ec29386ed0cc621e42cb8121011602ec3318261071e0d8c06e815788ae0cd2090c0bb0cc6178c17540bba8520bac318863304c20544336403b98a200ec64f8cab0946048405d8c81180e03945f388b10e6a1f2c0ab8c99244e107c4dd833501462b2c06e41518432019201dccab0076128c1ff8027097e12ec1a1844f02b900ee251832917ce0544070803a82a30544045809b0072007201dc151065605a401d8672865702ec2f2866721010ca66558c07068612fc25d8c9907ca35c43cc87e7089a19546284219807200ec4ae4121894e04840a880bb18de326410c84f50a4e32cc6558c07067e14b43d186fd0f6a1e4c1b388a119120dec9148ca28433129c63787b104321bf440c81211932129c6378cab0a6a348c322921701750866253835318dd04862538c6f098212f425f812107ca0cf419483cb0792001410c4329898212fc3e687d10eae1e64194832b09c6333a090c37307d60fcc1be835902410df65f38151017630dc651824926c10dce1ac93f706f90d663e6875706a714b465542198016139ca52832a82af0fcc9fb415189460d4c5f3815102ae32aa0a8c15119662f1c251837f0e0a301a0abc34301ca327a0a8c15702a232620abc35906e632aa0a8c35306b2054463180bb17ce2a9c61b84a3097a12fc04985dd07a21f5439f8cab18a208645dd8c0682a302ec5f385f30d66055c0a886ad097e12ec15783c51da604eca288c8f174e287c87d8b9a86b30d4c5f384a3061602ec25e84bf08660d6465983a9078e318c12583c5180e326445987930f960f242e98ae4878f0ea465184a3061610cc5e384bd0976046c25584a4878b17941e243a986b232cc651835317ce128c05d83eb193217941d483c584962b921d4cc6319462f1c08d84a307d632641fb8c9f06a62f9c05d85e523c6320418584330f62301c2518bc7098212fc29288a1078a1e4c00493fe86b3328c251835317ce02ec1d483f707d6327c64c85e523c632041ac8caa8753128c18585750746328c219835317ce2f1c05d84bb108a1e643fc83a918c6092c1e38c990bca42045c0861d08aa13621e3c4a3178e21143c987cb017612f425f83cb15fa022461b88fb078e0a043a38c2286a72f1c2518023097a12ec35b8cb306fe0d4c65184050cbe4a221a9c4a30d6e32cc28e835319322f1c25e8cab09aa327c1ff83430c2632242358b6489ab1adc6598cab06b2320405d835319322f1c251837f0bca0c2c25f84bb083e498445e839d170e13544fb4359978e128c011833f06b11ade65583531932128c1858bc7097a12ec28b83730866328c20281170f2e44e21b9c4a30a2e02ec2938bc7242e0dcc64488df06860cfc64f8c810cca107c45e89f686e70e2c2b392d50026360a1a9cbc7094602ec1f993f70f9e1f443da87f70f32211465983530d6e0dcc644856712c11ade35c8caa86a712f425d836d06a632241c593f9194519ae9ac85fb15e1190e2fd9264894f447405d44a38176447463743a9897a12ec08d869d094d04862ee8093024105761a18517062d02ee65d815d017631bc1fe840906f902ee05d8bc71ba60ea20aec3a901762f1c0ae8dd318dd05761d48cbb02ba32cc28d80bb178e12f460380290c86326425183190f261e7c1b38c89071a1d6a251c6431932128c1b88c89245214141b6923a8c8700a425e92c328024abc1b688cb1912434c5f344a3821604e409e8be718c61a643818c370be2029474c944f170a0dc464443a9997605746598ca30752128c637837b280612ae3fc87990c85128e65183a902ba32cc65d80bb178e0c6c1b683890fea32221d4ccbb07f2101c1becc9f01ca2f9a1b4c1370d8102ee0ae8cbb196612ac6518c0707020da45f38407022e20cc11f80ba86d30da464f869706fa31bc2518c99075205cc6404369894632641fc83690ffa1fe43fd873f104a2104858880b24fa07fc10b8c631846231c61b43a981ca327c1fc83a9195512ae65d815d1966128c64c86b7193e301c3358c6f06fe12ac5f3809b0e123224a278dd9186e107c1148c810f624432384c51b09821a1c309466b894632640b3866b191112ae2518c990d6e327c02684bd097e12ec1858409095611ac5cf8b988d6f1c24637837f07fa1adc6554709894632640b38c89180e19ae2608bd70f761cfc38783790946326401088332162488c3848be6894719ac63787a51912128c3d48ca289470e0425147a9870a0c6a3d2c4c117ae1edc3e892c30d0e301a335c0230cd51d6e2358b7e8e13085c0858fbe8d0f2f5c3dd873f0a365032335c37f2801100e32887a8875312fc25d83410c9e1e9491543698702500a1acc35906d105769dd8c6f075232ec290815d0c26100c651866b17ce0ea40ae8cbb0a42184c1f888df0d0e32643ad87091422478a3d8c33f19551d6e2e785cd09921c26655833f190105760ae8bc68d0f0ea49dd815d0d0e32ea35bc4bf0976193c1a1844d0fca3532343cbc718de327c29083fd0c25)) (q (ReplayFast.packedGroup 6 0x123c11041f783ee342a375c6eb1a4120561a18ec283272b3427681928fdb194470943ed8a1239ca08dc21f0235084e1bc821284cb0fb413246338a3e4022313c6bb0c4d17a6319866e813f027c40a401f8fda007a022c16b008910b62f4842c844b085c11241c9855e072243fc37911d921b63368b18908f0db461843af82ca23420b0c171075d01160b08044908b07f4134442185ae211416943df8b9e17343ae83df08422872422c29504a11eee82b931c8b4b151c3dd415782ae169241cca11142a190a412cf231c1a3e147a68029067e381a236cf231c1a3dd405e8da2884311b421082ea902f022c2fd8d72902b10ac5ce90828f431b54a0d41b9837214243d08cf09027014c4d447fd80a6264a139c9a904e626523fdc3f512ad125624a937c8ff317f414947f7a5fe24523facaed12b90e7e0a3839e8fcf004c01e88ac8fcb46e43eacec307fe35da34fc233045a35fa11bc237046a355228bc05f12a61a7c0f04095a3be02520aec51702b91f4e71b8c731e250df633d862906f91c2e38589b7136a2962385cae715c609cc575449d893a289438547a1843e33923c8c84f1d811b8e2848b4e8ce719cc01480211a1d1a4e3198b168ce734446f940978cb22de404b80c68cc30ecc06e83388c3724bc63f46018dda1b8a2b0ca6f05ae03aa00fcdb119d2007c6a344ab8a6a05b224dccb50116254c03044878cc6199450d445383020a4a1cfc48700b90d7622e922485ef1b943708a8885271b7ca1b94aa82b73b84973412f8a3e198204ac61b1fca00f4092812f082e007430081dd0129041629a8e0682070d7459d40eba7763bec081911d06363bf408283851bce447433680eb125a374c18d864501d635fc1b6831d09ee14449dd813509563bcc22990c6820b03ac6bf911d125a095477e815b1e1a3a7c0828dea82b71a5c2038b22820b03ac6bf8025223a0c7428881030c8a3bf412a892d034e07d409a87351e0238cc318811b1cf5040e075911d04aa24b44f58a5881d70c6c18e8511277644740ad82f701ca25c43368293018e093c0f780e501ea036c07080a90c3631fc497839f08fe2c0402e89a91516126c0758103020a047453c8ad123061c9224dc88d06da438c55a88e31a123be46f386611df50a4e060809905250bde0ad81a581c2036c2c9415ba23a039406289710cda126a09ac1a51065046e3aa8fc304b247ac00581b281eb04d40c6861b01ea036c1ca859281eb03d49f8818d20ba20dc3398667120503d630d818d026a046c483839501ea20dc33340f582363ae40c682f70d7a186c09a90f70d7e0e5407489531eaa4ff42ca833501ea3e04513815b110622747e38254872b21bc02f88f8826b1a4c82e93f1026a0e543db81e70f42046c7058ef50e9e08b422741358d26063482e93f1106e19cc07481350cce4d1408d4395a23a41749f88c471632031408dc2e920ba063417b86bf0d263b0c9f8839503ce186c02e8dad1dea34a47bf8e0b023614641168021029a3df42278fa9142e128488e8bfd176e22721cacfe500c225b40348039007e4ff4333865906da0cd407a8da11efe382c7308f5d11ae009428c814d0ac20e542a38790889f113c52c47c78932098a3d0d05d27e2311a349c1e71d7241749f8899b15322a6c5188c470f61153612392968a631cec39b882b0dfe1e842a7854d0d261a34298453388ba0d5a1acc5350a66492c3e383588fa308d432893088a6314c4299803a82bb0d0c93c916702b91f3e06892e28f9b063430988371bdd1eee3dd87cd1d4208cc6f647cd845e08e46f047bb9aee35fc1168d5282df21e4855888d1866077c0b7817880a7014c02e47b7a7963b0a3d8d05726c9057e5ec825114b1044e089886d0aae057a3d2c2af014203fc1268a448f47006c02e404f803e02b40274797a48e20ca1fdc40107f61a6c7d540a381464d023c0c13112b51de601282392471196e12292ea8a1308d432d41c5925a09540e28a58841b08342848abc8a37148c28d8e2084433e7c7d0851b04411d6e1f18f7507ce3e223abc51b0c1a183c34b85d71ee91c3e9728fe511590a363868721022e0e044dc415f81de057c3bc828c8e1301bc04290bf226d1c0e22b8fda8e03337c6c3837f1b4d084e28f834e83b7085c2f041898b9a173c52841278312049a0e5c291248600f428281cb03b6084a37ec78105ad11d623a805c8d833e1c34c8f888d6f3dcc7c183f51b411ace29b87628d5b07bca1d467382c225d232fccb50f4e00e432c463187ba03640a4461f81462572309c18d22c117763278025047e20cc91f873b09d620ac643452d87da2502273c55905fe3ebc58f8ff70e690c0e861830289c724fc6a882371c45136656a939f151113567de931c8983147c4198697191912fe0708466897b0dec70644bb8e7613b438044ab9df6379c68488ed1ddd129e12882c910e112963e9858284cb009413244a3a1ee252a1e7d11308b50996419873d0e421cd43e5823f079e09942468fee85cb0b947f9447d84362ed429f444f9326295451481830896415498e444d915a07b2219c5e7048e187a0e5c1dd03950f966cb81f305610f867078f251d1e3e147bb88e91ec10f2e04588f48793075437788f6878f077c6f84129a11604a201dc03b22790f1601d8fdc875300ec423437d80764aca1b9c03b26ad0d9e01d881482bf) (ReplayFast.packedGroup 6 0x6a439a8fc305de3d3c71e8891035e095c12c8b37008a257215bc2b711ad0bbe63b8e4b067e38da15ec2531405066646b80e505624c946cb823304a607540278db512fa1cd439d8fd31f861dbc0cc82ef0c8a21d415e88d701ca0ac4992823318b631dc59b8f1307ba02f47a442ef810610dc177894b05f643543e0880126ca2d7422a80710b421f0c3a2818115090bee5318a5f15690bbe87b80d90d9a2394455844c809f4c94174825311ae013c32280e50562365c17886730466053215ece4b1c6e495471e404f91ae039415881e703d64c9417882e904a619cc1778d97029a013c6b78bdb0812194415e404fa64a0bc417482530ce60bbc6cb814d11ae039c06f916b0e7a1c3439a8195246e2bc40e7897d0106151c7928f4f1a5a0af4725945705f6319c017804f23f50bbe99282331b2d0af6792875106da1654a2b42b784660a4e07282b084a74c9446b80e504320184085808b003a0224129427791221d8a133d0d1177a470c6c742539b2e0bc4158823307c9090e6cb82f112fa319c50142018ae224a20e9c8f31dd9056633d90f7212e18940f7877306c505567658fa90d4e393a0a3c6fb168e29ba099c14708e903f68eb8b7481f314648f640ab8132012c063408395ba04cc02e801b15aa02ac5638abf0872020c54484d9030e012c4d382bd056a295c53b804123422b6c02684d4810702ac5638abf0266017400d8ad50872020c16582c714ae29dc6a08adc810702ac5638abf0266017400d8ad50872269c9f88adb0c524c7440288010fbe1fac0418aab01f212b45678add078610e424881d281f34fc456d801b15aa012c55f80ab158e049c1778a7701fa402c5674083934e006c56a804b157e0db404182ef028e03e40324133953604cc4d38aab021601a455f831b161d04ce56e89a702f604cc56a8863100a201c3ef8fbb04022b6c0aa815901090806431880d0f1e245454488071f76200c81e80ab158e2afc21c849f134e05ec9f882af07c22024830415581562b1c55f8ad522a62b3c36e8439134e18a42fe841b11120f0453b910306b61b245594133957e02ac563813302aa2a2448a87890f1a1f7c3d790c9159e12a488b84dd15662b6c9ea8a9a82ab2a6c6478adb0d562afc0558ac7087604cc4d386291a8a2b3c88b8ab325da01c419187dd0fc220fc3e288bf0d620ec2099cabf134e02ac5638159019a29a49d08adb02662a2437b905d055e35141008ace826705ec94f891481572afc0558ad528d604cc6478ada82672a244d3801b00ba05ec56e8fc1093e24542fe87890f1a1e143c382930ec21cac3b8883f159e094c0998a5705ae02c413b86ad048504ce544801b00ba2b7448a878d0e561e143b88787107e094c0998275056d04ce54482f70036017456e89150f0e20fc4d3817b093e3f042fe86a30d5e4a3c2248a9a81572b740558491157d02ae55f8add082a017436e89a70306034c207808b11ba236454d844509a6201c4068fbb0f1e2454544818d015616a40998a7681571b740c184d3100620fc81e88050fb20b041e681550162181c44580ab04ce1ecc33a8677081a0f4428e84a4882b061c02589a70306034c0748abf086e4c544038fbb010a01ac5b142b79ffa29a2129c05d15ba127c54486df1f8205f453b82d30cf6429415b88550d4602a41298a5687c3237446c8a570b520b1453b413391de0214035817881072b7426584b917da060c23f86dd09a2200c41f808315b64fc49e88041055e295c53b867b11d5020e025818308fe1b7426888071f7604cc52b82cb130a0134041806f03ce28f2099c44700962c946a08a6914ee04cc4424155858205521dbc7fd14950e865a786e320390e561b6806919ed0cbe50c849d09bd0cae6248aac86532a7c54a8a9d1526351454b42ef809645720aac6dd02aa463a0c5c4ad137a09320c2c04b065504de02584c2824b1d6c6ff40c59bae180205fc5e7027d012e0c281e7026e06140f581870116039405f81250a2e0ebc032803d007e1b2c19486671a92012a05fc0e5030a03d405f813b03c203144978dc10635031605f81e10276061406281370c3a07ac085892f1b8233dc2ca8b8302d33e3c7b28e13042634c209bc0e5008203140c293a1230a4fc409b813b0de219140f580bf003619b483d8f410cde078473c86d5223a18d4a31892f1fb605a41d0886516a2105455183e1144620920c2c18b2742010406282cf230a3eb40c2422192b239e20c2c185018a296a0c2c0e50442062c02080c50cda41ec2f993b5065e29140c2867b15f6435c4d741859e821b7404586a3030a2c144d8917f16162564a08418590be1e3c0c282ee865f02fc062801b08fe1ccc247916d03c1088600d80c514a9062e085801b018a1874072808b072a23e45bc80bf167a036c0c582211d564604481815b1f050886035804301b618740548221076e0f041978b1115fe341c76c8e311d7e3b0c6f282130a32169c8d6834f2776211a197c32f1d86110424286810dd6112c86d89d28d032e8c4e88b5721b512162248445176224ec4ed4441967e355a197c9ad15ee254438584450dd602448d888050fb22bcc99384910815088630e8903066a3b0c57f89ad15ee254438580910dd6060c3af88cd0c0e12447ab8fa3067e1032025c0c50c3a006c0c3808b009604e409b8f550b2a1a0419784850882))) (q (q (ReplayFast.packedGroup 6 0x47ec1b6846104090d7608e8f29009a0a0476f82831cfe4adc20a41ad9be600840268f2310d23fe208ec11d1cfe06b46c38df300420134140855b0a3e15d46358ea9046a06a482587350e761ce43cf882b0ede208c93e8f2308363b7c1428699109a168c21893ab06ba3c7a218c6490c9a19441e2441b848a461412b8df31d5208d42f982dd97b609f208ecdf30042147c11481a90e6a1d54754811d1e3e1ddc71b411d9be608a48fc8edf035a361c010851f03521ce4411927d1e4604ec02e873d0e1a0a1c02685751d520b7408e817b086227a216ec0210a3e08a40d48739104649f439e870d0e6a412c2ec91f9009a156c2ba87250e521cac820883110ba0b7420d858308630db490390388837168c9968fc9249e046c42b42dd8a3e06a439d882b06de182c32882dc835b37cc28f855b004200cc20d88330e72208c93e8f230e6a1e7c0268575035a39fc1aed44f137a3c5481c835c835b37cc4198735047e02a42f981ef035a094445741ad835a38da20dcdf3109e3c7a076c03301da4b5a20acd8704ee1eaa209c25704f1103695b8e7e881709146c341059e263c9408a810487eb086403043e99106151c19543e59aca0c721f0ccad1d6d0f5650a85270cd50f4e3368ade86a311741a843d19f1a3ddc1fa8da4879f0c1c6d243cd846a49621e4c25504a20b1490842a5811601ec2338ea6844319b47d483a114b107de063861c81af15a44ac92be818f323c02593f10ac2031c04d80e501ae038406d8593011629bc9958339044226040fb4221a76a08820fbc5b503ed074e336808b018203d406d80e1049e074c5af914d054a23bc25989d7055605e43628b3d188e10c47618f051f4224847ac85fd1979074e37d80eb112a25c40e98ac0878745041ee824e856351b41588f290802361a10ec1df04390f0632d883711a90ec672382591d150eb669b803f27910dde75d8d011d9221fc6ee436f8a3e31c21b1cea91d6a37742b78e2e85bb168c37085ca82ef323c04193f1055e022c1b1804100962e944d08ac314e62af433d8183092a2a8c0f38a370b4601bc16e90071eaa247423f817685bb4e8453282dd086e115c71f8ab9100218bc1a9436380ba2b0c6478abd0106079c51b849904c62682194c06b15c10c3697a83c8860f383c7c68f7704ca3e1217cc04b1fd10aee0258fbe856f06540cd8dd485630fa4a36429391de0aaa0b6c53702d909de025836e814f033c05342758caa120a121c7b527dd07f6073888d003907c600d806883c733e4a258e90833301ac1de418181b243dc35e8637079d051e7c78d311c2624dc7b2411f9eb22a0c0a389c113a6047c75589c7033219744e6411f8036263c0be9117139e275478b811f21b9051e7ac8a83003603440c08147010a3eec3c590dd075a2114502419988aa46020a3cf5900de01c451b8aaf01a251d48cc40f1991e051c9b780f0828f2a7c0f18c8f0912051c5a48f35057e06644e18b6f0bfa114a0ccc7f72191051e33c8147140e283c505862905f2326c2634147828e43240cc87f3168627143c786df057e36020f1c45525ee1af47ec4199a1921fbc3ef83070fd6214c3ec83c30bfa35143a9840b055e0aec9d38b29015207f4126414796822dbc0be82bf0ff103c6822946b086e2a7c33c814713862ce45b78a0b02f622dc36c80f11abe2c4a0a3c679033203c4507862905f2051a0ccc3c30cf242dc3f58853028f117482e82af098e0ca4507414389ea14142b38b3a822b235c02a919905de16c41de80e502ca05aca4181e3009e022c7cb8199022a4fcc00d856714a625841058ccd12fe45340a38142822b07c402a919905de235c2d8808b1f2e04540cc93251b2e0adc04480e50562013c1298ce308b6090c6fe841312962c3c0f9424380aa16c40458f9707aa18f446b8199264a365c15b83bd01ca094c00f808905620594a4185752836294c6b78a0908ba0f4c3fd8409080e07cc9318f9883e301548cc82ef11ae16c40458f97022a06649928d97056e022407282b12906013c12986ed08b21a4ca0887a11ade282420481f3021612e41058cdd12fd06669928d97056e01542d89483011607c40cc86ed0d2603143d0941083e34fcc1c5932e833301546cb808911ae0394158825308b618f41ea82611bfa41fc08581f2822b235c9928d97056e01548cc82ef0b62022c7cb80e505620bc4a0f4055833207a446b80550116037c073887311de261c4ae405580aa235c0278437057a01740f8824315f20454149424383e201540278b0100ba094c46b8437048635d47dd88070f1609d48d98e3f151909d6543891515b107c60cc8055009e2c04129867305e225f446b93251b2e0adc2e0808b0de609d41218a6d1aea2fec38885cd0f820c342c5858d03e21154101863b1eb2294452682771b5d07c637986010d261b540f88620861b2a84519910708aa2a9213acd9711ae4c9415b82f103461cd47e182bd009e09d422c881284eb3c441b682750fa60c3413840558036015213bc2771add015608588d7264a365c15b804f04a610dc15e897d05e200cc02a893d06ee0d8c072836e86ef11fc8178377008e0cfa1b1c2af06c62a1c52a8ab114760604164870914ea2b64819876c86c70abc8478a811cba2a3219fc36d16e506660cc82ef809e07b20cccd970332075412988d703ba4c9415b82f10ce6) (ReplayFast.packedGroup 6 0x13b478f8b1f137a40e4235886880073aa46f98f25005a19140018f29046a003c6c388b10e761dbc031805b1d523c946f9800f1b0e22c439a802d0c8a0bc40018f29046a04d478f81491cfe01ce08d8e3680c7095c13e405b8006003c1288ea91be600b432282f11e5208d46c381351e3e029433685f10e05003e01694870007000c793800f1dbe016c12585e080b7000c793800f1dbe149c02d854d1cfd016e7548f251be6361c458873b0ede08cc016864504fa106c754402d80063c9c7548df3001e3b7c0168527086639fc10d8f25242e3c7c7698d8711621cd43aa841b234900b67548df31e4a0bc40078edf1e522f6c11a8a591c6e00b440c881d02361cfc73f916b081500b67928e371e52000c7938ea9113204545ed82f11be614dc2a485c100b63c7c11a800f1dbe06d49e68339066e0364753802d048a0f240f6405b9e4a3aa46f9823505e2003c76f81351b0e0914016ce7f0023046c12c876a801f000c793802d1a1e003c7948ea91be608b41578bdb00220db42ca80bb15be296434d8255052e3c8a008cdf300063c9c754822d1e4a434439d882b0e6a1e7c7e9800f17b600b46878f2900b60e3c1cb8f151e464ae491294231cfe1174008405b8b2a02ec556402d9be6003c794852300063aa41168c6b004200cc40587350e7a1cec39b8fd30e1a20ac3b786ff005a345c83881bb09d213b42ae855f1e4a2f6c30585490db61a6c01d85c9106a20b43df90410706016c92782bf10ae097413d402d850200b46f9800f1e52202c39e870d0e6a1e7c0198021055e000c793859501060db402d8c25249e042c3528f2320ba0e2c71a8f1529361684920402d9be6003c794880b0e6e1bfc39d882b0e6a3f4c010852300063c9c754822d0b82173c7928bdb020a1524274852f09d6345c19c860b27d20ad40f58a8a801f000c7938ea91be608b479282f121a21cd439b8fd30dfe003c687802d1a2e13a403185c10b9a173c2a486d50c8a4992031c0031e4e37cc0078d0f005a3aa41168f2521a21cd47e98d170aa6465478a86730e7a1c34293858f241e0db46128f22805b003c6878df30066000c7938ea9045a3c94868873d0e1a0a041418e7f256e361c3ba836d055e24cc02e88e1130500464de8f1e801f000c7938df31d5208b479290d10e6a3f4ca058f15257239fc8388281256e361c007810b05e20abc0da810d112a3c7a007c05d1daa046479140039be6156c0078011005a3b7c0398ea9045a3c9486881a10e6a3f4c0e09071000600c478a8d691e461a7458f82c306da042c0314073801e37cc28f8072805b003c6f9851f005a01ce6878673179d00b632f80119be6361c012800f0ab6147c754823303521cd47e991f70382343c00680310ef5003e1408073001e00440168f1f2422095c6f98f291b0e20cc39d876f1d5208d416e402d9be63ca44278d868023003c7948df31d5208d403982810ab6147c0ca8c6b013200448c29211042a09145c785d31dbe0a1434c853f1de21cd439c8823005a2132008c0730022343c0078f291be63aa411a82810ab615d406a833b04123f1401f813900be0b9452540d59e5237cc75482350a7e1ce4411873b0ede20ac12b819f0aea091476f904d06da035409c8f2305ca508c01f8f1f0c820f0a06acea91e5203540718f2081ab37cc11a865304f9003e7548df300e60a0495b8d871e4a179c0088d0f0a3e08cc458873b0e721dbc41180d5001e042c15c82b30b0e0db413c82572501003e0398281256e37cc28f810d1e4a37cc0398281256e361c119855b004a043c1b785c30b8a147c0088d0f01aa0a14458873b0ede1cd42f981ef18d63c7c908825703e609f4007864b0a8a0d9c2ef8c7a821f37cc28f80111a1e01cc06a8281256e361c79288b10e761dbc11982b5021a3c7c2099210821b361c6f9823324a1035614092b71b0e3c946f988b10e761dbc11985e71dbe23ec123809d014a296c167820f05aa1e0478f867b05d2095c0858993126a4c8c13d891f14a901ce0088d0f1be6147c73f80731b0e009411381a90e7a1c8406a85f31e4a3aa460e8b2d0216043428f81a90e72208c39d876f050e0a0c2ad8f070b0e1b6c2e1849f17e6096c1b940d59be639fc0398d87004a147c11381a90e7620ac0088d0f05063b7c1408f290bb23cf4791813d01a904361b6806881ab094416a40738022343c141865f1dbd00b6510843080230a046f9811d1e523aa45ba873d0e761c343b7835d0022092c95b8e7f043600b4174925b082900b695b824b006600840268575036a4754125836d10d23b4c09d8c8f096900461ae8df30ab600cc08e8f291d522dd439a8fd3037e075439e870d0e42008402682810aea361c11981ad040a00448fd836d207200b473f88fb048e47f480f801301aa0b4478f846f025a32548b28f210c3a0ed42fd402d9be608cc60e4011840a0d7408e8f291be600cc7548b751b0e08cc157855b0e6a3f4c0df873910461cec3b7875500420a04085810d021e0b441238e7f011a0a2420d8e7f1be607e427785db002201cc73f8ea91be611f478f855b0a3e31ac71b81d7005a0ea4134842d04d5105620d827a840b37cc1408021023a3ca47548b750e7a1c341ae8d8704660814174873b0ede0b541238e7f082a106e12c8e36882b361c7548df3046609e212dc64b04b609ea102c10b0596)) (q (ReplayFast.packedGroup 6 0x13c44788e0500923722004c0070066193c9dd911d086e0aec336822114b2024c11a81250cbe3b047628d011d92175c0044033a23a10dc7d482210066024c7c44033a23a0aec1f184370cda2b02003d11d086e383c7c68523008a3f3c7638fa900663e1411a824507f23a3c8e982591076210c3aa873f000e48f2022d11d1f1a383c21b80451d1e09140194093848a0c9a022cf8b1c1e148c11481a30e7620ac0ff8f85008a23f469640459f16383c291822903461cec41581ff1f0a329c0108e7d01763d8404980448177059c1c28f7707ce2a8a049c5230452068c39a85d9032e0bfc2ac8c4314422c7c29d86910d160f12019cf8d1d8e19b47d48c5e8057144c708400180060004015911d1f1a0da488e831d0a22384c18d836d27763e3c27a82af015234c40198e6921562f7c4bb403396ea1ce4411873d0e1a1cd47e980210ab6319c01991f7037e47ec2c386330cf607540bd80ef0b8217140f690fb02ee1b4a015d11d1f05002607e860880030be432f85f30006000415d83a100120adc7478e2d1ce2375467c8e890a2a194429b80210602175c1a4876303521cd49dd880f0aee3a42004c5f307420aec157819b0bb202ec6268e2f1bba34047638ec10a6e148c0108301012606a45dc87350e720c7418d93bb04be1d54407882309ea0db476481fb0ab615641408e571d7614341c2800900563b14089893c81770aec05d8e0f1c9634b47bb82591a2902ee2f9821f0ca2521c52c40018006085c0008ddd1c1e370c6ea86510021000610b80bb000200846808cf319f234b412c80070e8606ca05dc523056e085c05d8e8f1c5a39c467c85370ca20c7418d93bb09ee0db474884030d2e3a341c28e8710fe139c254908900c502ee10b852303521cd405d85d9042e0c6c9dd836d019638bc7638ec90a6e310c75d83851d8a161434b8ef10a8e2a7a065d3bb0636148c0d487350eaa3f0c02b8e4b04b21ddc6398f7702e63d3a02bc36d0bb2148c0d4873b10561cf438687350ca2046c66b8349182633cc72686970d221a2c0978e490b860e147218c430d0e0d6402b40bb9efe391c08d8ec280c7148c7a181a880b7009490a80f90e3e3e2c39d93a8808b383c5868f8a801f1bd461d85d0800700b47938df300b6343c5ba87350f3e032c00780031cb641f41488e7f01763aa2007c02d1e4e37cc02d8d0f16ea1cf438687351f86011404182f11e4a000c72d8edf001e361c49982131e2a15cc83e81d51c6e0a040d882e7001215f43ba400f805a3c9c6f9805b1a1e2dd439a879f1d52003c0318e7f0176032e78a839d2072156435a803504260d5c3388f22817700b47938df300b6343c5ba87351f863c940018e5b0ae6075471b80738a6e31e2031c063005a016c0018e5b256e0a74124890b0ae6077432c400f9dbe018c0168f271be6016c6878b750e7620ac33982f11e522f6c34c800f020a4eac2dc866d1e3e1b4473f40639be6018c6c382331d51018e6f98ea9046a086c065840d1e51016e0018e5b1be6016c10b80631dbe072c73f821b1d51018e6f9822d1d51016e0018e5b007a3c940ce8df31fca02540858d87003a022430240458b82000c72d805b20fa118c022405b805a30242e080031cb607a402d8ea90ae62f6ca4f80cb008a296404a812280b700b42e080031cb607a42b980451b2a30bca089236808b00b47938f150ab237cc68790390ed100b67928ea9005a19547908bdb00c6000c72d856923de17342e786d50c8500b602d8ea90176032c03987370dfe00b452c8f250006396c2db82f11c6e1f5c29b8a6b0a9209642e08e7f008a3f5c06a81ed12ba03d206ac19d03be070c00e40739be63aa40018e5b05e245ac0d48d87012a19ca02dcea90176032c6f980031cb60bc402d916b0352361c8ef867280b7000c72d80bb052239fc79282f10e6a1cdc37f80730b82016c297854880e73aa40018e5b1e4a46a40398f288197000c72d8df3045a086c76f82911cfd02ee7928df31d52000c72d85b727be447c83e83c70ce607a47ef8e37017608d48d48f2881774e7408a93cd066d018e0168ea90006396c6f980631e522f6c11a8a5901964f7c0168f251be63aa40318bdb0006396c794823514b2032c88f81e705e202ec27b84f30ad219cc0d387370dfe016c2ca8689099e12b471d82d31dbd032e14f8299049d016e2e081e90a9e41bc02d40bb817619cc3b2819d0b8207a43b1911f0a5e189a05dc2010ad200f49ef88a728fe2d52031c6c70d762944016cf251be6000c72d82f10c8a018c0169429142a178c29385c102421a14339852f0a92207439f81db0351018e2e68dd70a4e4d62016cf251be63aa40018e5b0b6e15a40ce802d0196464c2b985f90ce63f7c48283330a4e3c4c08a87d11e5100b60018e5b033a00b479485270bf6035a016c0031cb616dc2b485f30cda00b45d7895c805b17cc3368ea91be608d47928e370a6e191417881c3005a3c8c0318673119e4e743b1873b022a170441593cd0a5a489c78f40639d5237cc11a80031cb638dc3228f250b6e04849e68595071e1044031805b2739018e71b81d505e23c943a0805b866e0452016cdf3005a009433982971b0d00b67548df3046a3c940018e5b1c6e14dc2db82f1273a1d8c08a85c1279a16541c58411066d003e7948f271dbe1a646f9823b0a46296473b93ab049e) (ReplayFast.packedGroup 6 0x3fe10891650541032608085b10116173c09d85650192049419c8ad30cc2165c27f80471f662f8400e80ff12b90326064808b025a2cf4a12412d82020324045804700390326080863d01b2107c2d885cf02761b140f580e501161704044801308aa115c52893bb141204cc4df83b31ece17ac1308151097212c44b3801f02160324112812d1eb22d646c48d5903e614dc3b18da8825b04340964133820216c42e793bb08ae294431e80d9083e07ac072808b111e3d64099895d0f4a2ffc74d4133820216c409d856501ca022c0b583b31ece11dc2f5898b04c20a540a88132827717e421289f6825b3a04551411da7fa0192080c101011617342e7811d024a04b42c58959066a2b4c1af89f9095e21b2096c11d24de0ce2092c4f3067104760f485cf02022d1408e84f30b1a149c19b8fd9026a41bc0f58277038a074c436411d820203645a285cf0b9a022c08e80db01c2012c2c981250b1613e418e812c824b07ac18f81251d361edc13b8dc4826b022c03483af16b504964a78cd912961d9c3a78053000634b41a18d28823b17342e78101168a27e45fc886c82034eec092808b026a2e840808b6d16b504062e78135024a047406c8b451b2207ac03482d7042e2944a1684b9054e09c40804135824a0474045858d0b1613e2092c5cf03d627dc19a833920f62b4c33084f309fe49bca05838b06b6419414d81850cb21864210411d823a13cc18e842905d6173c08e85af03d649bc7e6808b024a2444417812d96a613241cd4125811620dc5ad8a5108410476214842b0116364419b85cf03d60bac3ae887904c2143c4b08c39086a2d8c32c842082033d643db8ce68143370c7258891247d015e3988ed7262100d602b803506161914050831d2776447427985110cda115c19c82b71f0a3b147c48e0d1e9a024c7468da31f0e20cc17e85350bb2009439a8763101e15dc1a440cf81260472050c057006a137418e831b223a13cc27b8dd70cda50a422b80a1024a033c5d4835b07b211944eb40cf819e004c18e84f7223a0c6c02b803509ba0c2c04983a10e6621dc988810100fa0e240f381410ac104960508437063a13dc88e803509ba0c2c381809307423bac3998177157a2c140e4939e81434474185809304a1015e088911d00ae115c1ee803509ba191418d9429024a028423c89d70245028601a84dd01161914050812313ae0d8400e412580ae0c7427b911d08ae0f74020812502d64e8409f4125a85200d4965843709ba19144ae814100d60134775812301062af42348ba511cd048e699811d9b463e247068f750233148c09a4035806a015e88e866c806b447422b8dd7006a0c6c18e8385219900d67e784571ba60c2c3228335012634cc6c6831b063a0e14288803519be34b46978ced1a3634c468e8833029e14d40ca82fd0ab21cd4693880f07ba176467c4035863a13dc288831b070a0db46e9830b1f9e024c6c68d3308ae0cd432280571c1e352c7088e011c26381429a814f05fa00d42ac8e0907ba0f6415b8bef08ba090c4084057863a13dc288831b070a374c1858fcf01263634699942908ae191402b8da71d923e3c0a7814d1ef20ba41ee83d904a24c7c2b040578616024c6998dd31b1a3f3c18e851106360e1422c84570c8a21fc1bb8d9d1ec23d940a78f5b07ba015c74341138ae63992088c30b0125043e481845b1d8504364a18d78820b362449f8d7881fb03641ee91891fb503e668c8e0a81c70c2c08a8dd10e0a383c6ee8e010ca212aa06bcb6b15d1035653780fb1489032e6508ad88147108c0bc80a30a0a0a2a061c67d282a090205dc6e905ee2a2a04fcef90d323e32049c00300020394031ce7d0176024c031911d013e3bdc34b93bb1df502ee0498063223a3bf404fd3bb0065024e031911d1f9e0c6c1c98385063a3ea4118851101d6024c34c86951f06393c6988f65028e3e3470981690b4e00d40108559104e0444334835500e2450c823409384623b246978f631c220d3c01082bf0299018e88e8fa907a5011611d93bc806724e436040118132030c110400985f20882003c51523b24342000c003000244740038e4b1826393c6e185150c9e00247178235002239347e78e4907f214c40d48021241233ca008d11d000e393c21b866d1c96193c6e18e2f046a29641228e2d0bb200242ba801107f2392409d831b11fa283c4e2805700a233ca008c91b1c9500260038e4b068238f488e8e4f0c9e370c21b8e2f0cda08d452c82450012026c18e83e5013e13cc27d890901c2290a004c2350c9e39141f380630042197c6794007a23a10dc00393bb1c36002410b82450cda3ea40088f8f1c263b2c7498259008a05541a08f530e2600cc23e8f7a8067026c01983e4808b3b2c74982590ba6140404d8fdb211203645988033966610dc222831b166a12a49f54011886e3ea412282171c3600cc00885d30bae1764744809b211201141a0831d1d0613cc27d833712122cf432c4045842e14dc4ec4011886e3ea429b8ed113b20d0430783e707f20c7418d84f309ee01140088e911d123a0c7468bbf066e0e4c74383a50d0e33e2022c31d09ee13cc18d8ec11d923ad47628bbf066e0e4c75d83a50d0e3402019cddd00223752004c0330576002470483e727763844003864f223a14dc0cb8437057638242eb865f19da088404984171c1a)))) (q (q (q (ReplayFast.packedGroup 6 0x17cc080405b9a0204b4676805b1a6208d46968c8b1a5204066808ced1a5a25cc08d40c98cc20cd202dc14b0192020c02d812d06160db467685250ce607b469682e91a021c142a383431a520534072814280b7040406481ed05d234046798d2d025a33b4292830b0ce63ebc39b86ff192634a439d876f011640dc69780e5008e337c00e82330112016c13c85ef04b2029467c4101810634bc69685c5019204b46768a33133a01bc382810115c2151c5548c8f0655052e6808d2d025a0c2c33991ef0ac616541b6883919e62c9c69440c99a0203246948d2d19e604b4676877d19be19541a1830b0ce64e74116821b1a120be467c41438466337a064c0c90c8a075409681431a3634b48f488191f8631dc67940c98192050e0ea812d19da14940728d011a5a33cc66f823322d614dc05e87351a4e3f0c20f81af04b2052a064c12d0616079c08a80c91a01046e0968d310a4200a411a88cf24aa1cd439d8d1b1056050c20f8cf30236052e1ee8cf8828734c4096830b1a4e524c4a0412d828234a40968d310286193c6964143828634bc0498cdf025a34c467688330e7a1c8466081411a52100490a808d19f202dc085800d0e7620ac3f487350f3e230c6938d0f0c1a1a5c69581671a3a0f744de840f08ba11449f784cb1b7d050e0498cdf028234a40968d3119da20cc39e87211982100490a800d016e1cec41587350f3e148c6878fa50aea00446808653029a1834307817d0dbe0afc276814b171a34741ab836d0b290506687911d19da34b40aa8141042e02ac66041419a5a34c40a1814082ab34c40a181b9028305040498cde8287024c66f88331a1e3e9439e8721047e0a3c693815502ca107c0a193bb1a5d05961ee8ccb19f1050e0aa809319be20cc39a8d0f1f4a1cf4390823f0e7620ac1478d271a360bf429a831b06da1c5c68481431a3a0e1469586970f2e183427685470981050e18d836d0f3e148c0ca8559101e176467c89bd08ba48940a18cf482ab024c66f88330e6a343c7d2873d0e4208fc291828f1a4e06542038d2b02ce3f3c68e8d2f05fe15640b28e7d02a9059620f8cf307ba14dc8988cf882ab024c66f8d0f080e34ac7e78d2f10663e9439e8721047e148c1478d2702ce34740ca8d1b0a6a139a0a1c2911d3905067d2819f1a6217746948d0f1f4a069c39e8721051e24c4693412da23a343a090c0110b290406185892b0e0a10141fb83eb022a337c69489ef1a4d03260648ce081ff19ec45f40f1819203140f640c983aa1bbc0648cd90dde338445580d121ee063c36680f1111a22b2078c8ab0039032666c80d1108a22ac07893a7153a43dc3669097003a228c456870f038e2ebc0fe8fa90cb203241238dad141903c65b180770039032666c80d9120503160788a7d1336032406287f11f76201c54c8903118903264cd80c901e307a451840c999b200449f98eab0036031453e8a9500ba2a4454e85ab0dca2a4c0648203152e122c07840c994fa006c79d8dc521fd031606c8cd8814300449f9934a8023032409085b1077a05c4045814329060e942e0801106da16341c3838f04de0454001867306c604040f58217131217840624011824204b406485b1077a01e404581432906170407f80a10b2e218429380030ce6067c00e8417074204040728011263504b62d8811c81ff032487981148143363409080c9290616c444383bd0b8204b40508645028214a42938fa9033e34cc0f585cf1e760ee4491846b16fa03fc6718f5882830324090808b0286165a096c1210192520c2d8808b0b8243cc2e780030202085c69987a10d2627ca050cd8d02420324a4185b1110e022c0a185c1025a11ac050886112c234cc5be8b688143048406485b1077a01e4a41846f110e11ac0458143074a256440b85fb21e614446998003040e0c5c8a480a10f260cb4700412d9b1a048406494830b62221c1de816502d6022c0a1932f028204b4239815512b217ec79d819e82ab125c4098d2a825b0484064932f290616c444383bd02d6022c23c86c50cfe2c5ca0d86a1092e048a090c189024204b404581690a4e03240aa8645168a25642c58567063e19cc0018a91151e2a546e78dbb18160c947034189831205a20cdcfa9153905a6096866d1f52055454e412d81ca4eec0cd867302d2000c0aa80c90b82173c2e681eb033a34cc080836d025a067c1db827104aa2df410583de833f340468d8d2d19da1f44698412d82d2173c2e6819d1a6607ac0f4819b08fe10dc0aa80df04ee006c6718b63055e04b458a419d8192238436a92650cc62e220cdc169072e05420b4c169033605440c28168833707a40c2808b00be01f406f841882d30fd49dd86730006055406485c103d605a4293817302020cfc023839482e7085c16b823082d305a49dd8155184e33dc5474101a21a04047074169a77619cc00180c901160db42c6858b0736011c2e785cd1b72150c4828a5101c505560648133a7760452092c233022e101c3478832820344344af8e0081ff000c5848f1c8193032419b81010a8213fc74280e51d5603fc2e781eb03d20bac0928255010e10844ae812da2ca129a092c0c9066e0404742815717f903fe9dd85e10192040407285cd0b9e07ac0f48337066a3aac09d86cf09fe49bc2078427083e0db422a843701ce03fc5ec8a59035626b438587bb12a1) (ReplayFast.packedGroup 6 0x306c39c882301aa04b4319810f1ac104b6008836d28120b9206ac01d00061704048800f18361ce4411889300a602cc1b68edd28123672059c003001e306c39c88230122004401585c101660e34a0440bd811611ea059d00f0c66397a00ed11d003902867be8ec51c9219546db401d80a6003c04885c1003a0b8c050855b016608c432f8d32816739f491a40a1801e0244008802b0b8239a472f8559014203ac426823b24650286185800f0122170400088fd0165007600e8003001e0244008870506da0dc4a04806905ca04e405040b39ac239a47318e5f0ab20dd426040a180064ddc4408f64803b014c00e830b01260b8c00780110056170469981eb014223f40598da91ab635dc29b83cc8167003c04880110056170401280bd016639a47b28f8906ea29b205ec0111dce02f2059c02503ea1d8c29b8e4881430044492825501d6291406a82aa803b0284001834304a6003c00180290122022c2e08d91177a1cf4390810f025a042c483812f00ca00741b6808914da02cc6b0412f830e00e49fe8667066904b6034806106da0864692410f80960692050c1eb1a66012c0b940538042004401e91f1185e3654a088553001e02442e0809500a601941b6923480a7085c8af93331259003e0108091002200ac2e0810f001e352c04a8dc9012602840aa9008801f003c0298dd30005014e08785c1004e04b41b68052825b0c2c087809100221704a048f711d9a371c18a400f821e38340078003080a009c008802b062e1e5437f8011005617040a5400f9c1a04b4008852b001e17941e59440801f383404882e31c0a0dd42ac812d021e004401585c11c120fbc097857f124e003c40c814a801f117c008879f0f9648941ab8c851b9200c46ea800f048e4a72097c81f10421f2c37f8965197d04b60878091002200ac2e08e13025e000c171812d1c0904be70980a9004e34cc0c9412d8d2e15641ba81550afd043e0878011181236440f590f70ba250446ee86f3025a000c07c80e5025e352a096c10f1b8614dc0cb80111b22174437994111ba604b20a1c25510d904b61718e051bba024400889250116383423d831b025a382c28b8274825b44744988e1309e23822087c04d0122004460482bd1b36380417180930682520c6a58e0b063644746e983f51bba24647098e0d22a21a5c3288ceb172e277c5d894bb0dd61b22050c30b012200447668d69097902460088e1100223b2404880030a3217040498da7004a44747c786b31c99024600885c10122043c7c083430caa02842a7410f8122008404580110432007407280610112369c08582330c09028640e873f183502460088ec880a7514c6e1402b8a3200aa010c021021e024c6c6800303d200442e0805b025a014c7638ddd1d9235dc75a8891032a146461a82fd223a1cd439d87371d9634cc41586ff01224b842214091a23a3b2c27685591e7a3aec3d48ec480a7004460490f700223024010810f000624640f4809300b63634096809103d61bcc9f984a30ba2166c58b85c1129e0bec0509113003601c4489911d06360e140298f590f8609440a383dd0ca20f42048c0111812050c0f5801118120244251816521ee2d720b2c183263a201c7dd8d75010a16c40cc4091951626a456b8091147d050e21b8fcd128d04b60018093002230242e083211b2207ac87b85d128221b5c379812d12962d740a18a8b147e311c04841438306112c9798655068a1eb498e412d9d8e37747648d771c5e146461a85370e7a1cdc37f8549025a0a34435412d8892447463a830e821f0084008830b022a36442e894110de604b49e487b709c20394796841f021d04be0a18f58825b004401081e90b82016c096812f1c1e3e2c3b481138ab2156c0898f60825f00840968011061604546c885d10de6504402d80230b820d0c0978e111c1603946a581431e5e37240b290931c0905962e08a010aa6011ca3f414387e6116c20f8e08825f306c39c8823004204b468f834300220c2c08a8d910ba21bd437986d728224ecc60481e90b82016c44d83a3073a11fc2b98143025e1da4804864b0aae155460f8353100243dc2668b5c828700447c080e508b6369c20f83f31ef104b6008830b022a016c1b68c7d06fe40dc7b6886906863e0407289630e021ef47bc40218022170402d8021025a0c2c9d98c7d1eda306c39b86ff18960d92096c02106da0c6c001402183d2016c09680110b8200847078f8b0ed215642b98f608043050c28c8021186a1ce439b88230dfe312c2a584e90b0639320a1ce110a26050c0aac8210dfe052e6258dc28287384480785731c0904b600885c100b6050c0108e0f025a37220a1c1431b92399c7328519186a49343b44143825a383c7578f8a825b04b470886570a6e370a096c51925761ce439b88230dfe40246258e4c8203085c0ad40bd802217047648ddd14da395a02dcd2d00b6004408d8ced025a306c39b86ff1a12040469885c110f6249468d8d01045a050c1a18d911a5217ec2e880e50de6337c05e81cd1a4d050e02d85c119da04b460d87370dfe14940a1411b9a5a33b40968c1b0e6e1bfc02d85c10a4a046c0a1cc4b19e5046e02d85c119da04b460d87370dfe21ec68d8011124a040469883431b2234a42fd8ed319be340411980bd1a4e2ff491341019a0204046948ced025a08d46458d2c8203)) (q (ReplayFast.packedGroup 6 0x34cc9db910d037e0312027c0e5002207b405c825504a20b1403c8e9d009d01e600881ed0172039412a82c504a228440738ce3027d013e00884370aea028423f804f010628c42d192bd1531013e050847f002207b49e693bb086e013c6718339066e01e40678a370106168c07940cf81ca4eec00881ed0172095416583f5003e0b1410b82e91412033c0868d89029a151c04140f3802215d404192bd157902860b5801103da02e4072825505960bd41628a11277604844478ce31d2a459405090f515264eec5f0813b022902e600881ed142203949dd812106da02e44968bd925f618c40828ce3041e334416380f3033e275c2718dde81e704841c58e02817302e452440cf96b2107c02740b980224f34099833908ae113a05bc813155902a600883d481430ed403c8061073501568cc8054811f1bc433740279ba617cc0548d330616482404780271f0e0284067851b1f0a0654419831b12621cd41c48f4d1ebe0bf429a8559101e030c2ec8e8c8143028420084071ef902860478027004a02a46999209163a1cec415853d0c1e13ac306866d14b2095439b86ff0e7a1c8439a879f09360b8c01e93eb016e02e4085806906da04247248f85014203cc08bcad704c626a2084c697091a3d8c9128e66804f02a4699808f1bba383470984071c1e00740138dc30aa23754061c31b1d3a26f41c490de804f383c00180270ad6366c07c841f04320cd4330861f03c1023e06180a9011e0072061cfa901ca0712047c1bf015234cc322808f1f1a148c419873b1056030c9048fa91d8e3e14583831b063a101c34b81811eb20e2427b941f0e5e3a541f283d71d1d030e29180a91a66000c204941f1f5208640f0408f804a02a469981a71f521cd410c80c31f863b2c7c48e4f011e0b840c0800327760c6c4988b0707123d4c7b2802f0ef23a4c77e8149242201848009174811f02a46998fa90432146404740c38a3208643288ec5080e023ea0f81e0803b00141e781bf038206da002ceeb1a6600140848e0d1c26382470785150cfa0c042eb808f1076210441e80c30e421e6c37f845d08be227c702805b24fe38446e181970a6e152440785790aa61ae400e9030821300141838519000a00947758d330246069c39e872102123dec08b8c951f05042601281a70e7620ac39e879b02321d5c7608f790212049402d4109a412502c00181091eb500167758d331b52368c6d28d9f1a961454296883b10861f2c39f81a7177600146c6800304820b8c22f8d9c838b06dc6d241bf837e383a0e0cfa91a660f3c28c81170ca23b041328ec4822f3dec7c48b4b0216045c1fa805a836f06dc6bb41bf8fda37720a3c1471d89022e04587f480af022c02b41bd811612fa015c08b00550436045810c8377022c28b41b58116186a081c08b020506ce0458b5a835b022c47741ab811612ba0d2c08b18fd06860458e52833f022c4a4419d81162cf20ccc08b1ea9064e0458bfe8313022c4fa417d811623220b9c08b12a5005e045801682e3022c4874169811624220b2c08b28350576045859882ab08fc08c414b99862b5a0a3ce0d0466368a09ccd8b16f60cf41a18d98826b0dc41a18704825f003c041402f84b200bc0d9412783da049c8f8412d9db608a473a412980e22d8208ec5fd0c5210f44ff4113a12a4492059c0b316e22d9c2448b76820f1bc413640d5a23a000a065c70108123e4a062cdc302da383a059c4810bd9027e025812881230034018900d00c102060458fe5052501d604580db097d014e1ff815c8057063c4fa4021a8ce0fc42048d9e801f07a4007401d8712000a007c011001e3e2c763801d0042044c0078e0f00223e2c2e092350ed208b4119805b1df2197c6d240218022003c7c585890022003c7c5838106f634b41718002803b003c7638f851c1e07ac00e8217045a08cc77c92b11b4900760f5800f1c1e00447c5851f124a170429f87350e723f4c411802b1ec215cc732855b0b02008477c801d13320afc15a805d2336265a00ec00f03d600447c58e0f0a7e1cd47e9851f0e72208c0158f610ae639942e0855b0b02008477c801d0dba060c26888071f76014c15a91f721e206f2029c01d03d600440078f8b1c1e14fc39a8fd30a3e1ce4411802b1ec215cc73285c10c66156c2c080210dba28bc037918f15c2017402682768043003c7c280111f1600741578107222a016c4cc8a4723ee16b433d8a8b123e2a0a00ec1eb001e07a47c28ec70022007437993f30ba2323ca168455018a4de402a8dd3004100ae008800f1f1617041a5812b201d007651d8ad9134a2a1c00780111f16249401086df009a43fc1578ca50196027c0e8919a801f07a401080d5003a000c029800f0122170460d87391046020435f802b023a0db468f863301661014731402b81021bcc36b804d003a000c2e0800f18361cdc37f80910e72208c449812d005628ec520899105522432015c00f0122004401585c103b201d43198c4b06da094c09a8334825b28d44cf8ab1156e01bc1548ae08103007400185c1001e306c39b86ff03d6004401585d120a2166c0408a351502267c16c8c4b1b22094a040c0110ba216bc2cd9051003a000c2e0800f18361cdc37f887b01221ce44118893009a00ac1d587c90e3602044c881d900ea18cc625836d02a2227206ac01d0006014c00780910b82) (ReplayFast.packedGroup 6 0x37746f3822f1ca238242f280a501fa3754126825915e9009606a8004800f043c9db4005805e000c9048e11000a00947098d4b004e1a5c54f4005804a383c709802f0006001c705864f1a960d040138e0108fe4fac336809902be03ac00294771bce33ac05285f1042a05c4164807c805f384c0128e0f0a2a04bc6a5830b276e00bc989854701f208640f080e71a66053c7048031a44e25ec30b83b301b900be0128d4b1c26102470781bf276e34cc2b54025805e38240728e0b004a024c18580e101b621bc3ff836d01f2384c6ee86530bae148418987991056183c20b83a0805f026c07080db0ffe0782012c0931c260ff40728e0a803b35dc00780031e5a10144dd8ec5027a4b92007d11d000f0394003831b07123d946d483931f1248247c78e130ef23bf40128d3327521cd439e8fc30f3e1c8400e8031006e02440308e691dd604c46ca800f03ba229c30b80a3017a0f6a00ec0071d96393c9048f8f06360e247b2855907263e241b6835706aa117c1d28f7b12f6030c7a98e93005e3e32003c0e506360e4c0038fd51a96383434b84071585001e18d838906da0e4c904853d003a001c01980271b4500ce34b80331b3a3f84414873f1a6614fa019c697004a02742768b1e800f14f40268da7195e3d8c7c38f8b080e009411f8833025e1cd439e873b0f3e1c84415816700661b6c346809102d613b42ce80070c8e00ea0b5c9a1025e0d5c1aa845d239608340c88a8282cf04bc657860d0c221cbc370864709da1754748803b137a16841a8401d86360e4c00e41658c26034460140138026040c972416383aa0432074c187009603a2093c1151e76016a007c00f024d00d6007803482c3003c1f4415b801e0bba0aac00f0da5053600785be8283003c5d5413f801e15b209dc00f1e35049649f82371c5102163ea80ea80db01b404240f38d920bea03ed0df0905010e021807c81d7000c006c00d027d011617c80ea801b03cc0228093001a44747d4400d9d8e37746bb80251d7630d439b86ff0e6a1e7c2ac85131d86049488e866d1d9634cc0af91ed109e0504003800d1d8217d44de857d0a6504962008124808b03cc0928ec70a263774761864f02763b1434b83f9028200040228e9a828317cc6ee8d771a663ab209dc1671d8205540498d7681e703cc0928ddd0f52024c6bb8ec50d2e027418d84ed06da0e247c8814081071a5c11f8082824b447476540f3a23a3b2c0728d77223a03cc0a6893106363b1c6ee8ebb1d6a065441982ff0ab214d439a880f0f3e176473889bd08ba3a7409d812521bd05360728d770f2237720a4c23f1aed04fe9dd8ec882770de479b4083880e020a00ac18f00360394437813b0cb2005425081b5033a136c6478fd9096e1af435d81a1027e45045fe934a827f016c7d480b6802b063c07280db002a04fa0a1c17b0e8904fe647861d044104ee072818f0036136c0b484b682671afc7ec41298672150433741258726016a091d3271f19046e035830482330abc509410d801e07b2084c1eb02ed04160788ce081ff0ae407f40bb8b8202ea081c04b02e503ce2ba8e2481af058c0b040cfa08a002200cc01906210316004907e8173278c5ec40b380122aea054c1a50455028610b842e813b08fc3cb4099847a0fea041c51f216212ec87340798b7a16ec44e4063833225a202bcc8f001101261dd8049031101560bf817b1349013e16282f502e9004600c8011009e006402a84590011015600c805501ca34ca02ac05500222964041854702b63e3202aca491a6602ac1d0404f8a4e121c30e402d87ba362200cc5e10442004400c802d14220842016c099013a4e440044023928a24fc6a740198032048200ac01b0029006600493d91fb24fac26b80d1002b3f14074400980460044508804f0012012c0c380e90f9e17841104009804600449e68a11002a013c16b82d505e60064885802d002a008c008804f279a284416b82d50032442c02a80150046004402793cd14220b5c16a801922160022016c3c10441006617980110cda41ec9608527235231a41e0801903c1008e008804f004619145788fa88047004450880150242008c29391a923de00b4753810303da0bd44fd946315e100b6011804f277600449e685f30aea0cdc44e8083153a00b454c899b0306247406b8128805b00449e68a1102ca2854293804f08fe015c0594023842e00449e68015009e04841b6866d005a036c1228093061622d4134802303ce018c44e8cd91e1d018e06d804f00f606f475340238cbe046c04980230616085c00881ed05d22a7407c814d0f6d00b6008804f0cda0054090802d00aa018c002847f07220e2c15883bb01062e8c4e98263146d018e00883c90d863a9c0f6402d80224f34027801502420cdc0318055009e20dc01640638cda00141c8811513b9015641b861301a22d8c67f402d80220f2436181ed00aa1644294802c80ab1c740f64015802a013c41b801100aa149c9ac92bf009e079403c4055802a013c0a1401580224f3400a8055009e043c0908063073624bc0d5886c80ab013c0908011071601541dd807981ea07b202ac04f02420e44336889d033500560088a11279a013c2938591276a030407a81ed002a0782027c0a901ce037c07293bb00224f3402781e7005a0ce419b842508ae3a9c37c816e805b04841b68055005a))) (q (q (ReplayFast.packedGroup 6 0x17f408f8a9e8063001c88e8007015e0c2c0068255055e0c7462384f7003a002402d8fa91f0236847c180831b2500760978ce312962d74043807d12b9001e018801d00c2063402680091bfa0db410b812f04ce1cec3b780430be6017c62381e701d203d404e83f519c6179c05f8215021601ac0448007010207cc795405f85d2085c32293d104fe0fd404281088087018412a809b05ea0b2c3d383f51fca4b940b2866d10e20f2462383310b36141c06e401d80620db410b810d00064a6c886802900420454a3b8043188e007404e805f037601e4387405f81be039c1fa845b12aa2d8c02f80f7031610945fe813b11a500762f98115055e02f400e87b6808703540e887e70e1e3a9c06681028043000c04d80e300421b441584031842e00c4059818d03ce010c06540e980a204bc2d182e9042e0b2c162805d0662025408f80e91b7a045a074c12f0db6015413f8279274618ac1b98a7480870db4004839d0006443408a8bfd00860cdc19c80c506be057206ec12f02aa0c0c55e40b38062085c08680b3019502f6097894b16ba4e7c5d98a8a81670db4004839d0006443408a8bfd066e0ce4a07817d018900c60048dfd042e007c0d4873b0ede0db4322803105d24f4413f80eb253600241d180b31e5900c608680d5019600246fe8217003e06a439d876f06da0e8c1ce80032536443408a8031013a09dca2780c5017a03360ab83368063191410b824703260324018808506860ec413e40c988ae03244ae40cb8012026c1b6800307460e7468f944f004102f60188343294d02be1a380e7006902b606e812e809301ec0248ea680c7079c028c0ad00c6043402888b7191e04bc5188a410a8e03ec51b40ad80c6323c51f4063821a28ec0318a31020e28e421f93a1145604bc06580cd0c5e1074190818d006a0452031c063147501b602580bc80a328b40368c8f020e4e8451c8a2b147604bc0658a4111522644028805d27a2005c518843f1a8228da028c67b0dba18bc06682db0b661c9c24c88630af60144400843901d20d4c29c841c80db28b40318a3b025e032c52088a9114a264451f86ab00361b6c33d805d01de28dc51885fd089203fc24f90fb10ba044c31187b9015e02b438c806d01d9044e518885b1062216442485470b8d018e0318a4081a30b2c00b4063932228fc031810c813303445b14063813204bc08981830dba018c9b290cb1006201c358883f1f7627b413b8185055e5262089c43701222bba03ec06b106e10dc18240638226012c05e86dd0afa28cc5168a2b25f2005c16588ff04ee11fc03e80628227012c068861316c610dc08d409980ba04340898017147e12640c1812f115242cc04c880110061dc441f812d145a0e9c515862b146e04bc2fe8ffb0a8e28c2096c4990dba19ec15c89f1205616cc42a86a31a8634d2089c12f147e060c24c82c102261ac49d18a30824b4f4400b40cb9322060c0bd87a31475008e0118ec28003000411840ab8156032a091cf5909c1047e0978adf15b226ac1a68a4081fb22dc53c8adf159229ac56086a90e5a2b4207dc5fd0c3a3e3206ec11f1545024e06e80928003000469940e9a05622244f885f70e9903769e9809c81af0cd408a40d5a6920c32041c3810105034e12c827d0eb206ba065c24f1bb6005a061c95d01ca05a49e2809c817b018444240b5837604da052c8b7002d028e284812c814304946f181491db5027e22c861c813b0934111801680bf017c0f0409b84a22f6400b4095953229c44448a9e81032b5c4d4813f11cd019e0408067021e018430e81090c3a005c04a901f01ae29840504095827a005c0078df90466086c0a3800f000618741f58d6d274247f2040c10f1a66005a021c3b30085019e08792d30135018604086f100ce0b1416393a107ea4b9483d896d1fca01841568c6926f618e2040c067058a020416392e5203502060c6808100ce0b1400b82c725ca06b4030817107ea2f6401c861303ce0bd43338fa70299020603382c50c39019e04080fb00ce1aec15580950102079c07d80670d760aac61792d3246e024a040c0810d7650e204dc61d012724b4046c255002d01f60268328802f29240978a4f002e323c30e8a590a8e048c52d4051a166200c41f903d10021dc40c186e7288e4724852902b10aa014404692d723ba1d2a00bca4f013a28a44c9809f14aa005c15790d700f9005e04e8a2900fa295404f812f132642cc406878f013a28a404d805d05d21f8c00b809314b1005e322894f01a2036422d8016813f027c52a409d94aa027404fc49114b502764c9812f04c6295204dc09b14aa124c09782631325026e51481e7148e29540bf812f0926413c406878f0216026c53790d68137291c48a89b2813315142cf92948127010452282a3013d024606980e880fb079c523403b87ba447412840378196000a019cd5b28aa391a018cda507fe3dfa017c0eb06163a6c1d68cef10364f22013c1ad055900960758ea31aee021485740078e0a000a002c0251bba383c6e18537000a21bc1b680e51c16001c59040059b86383c6ee80251a964edc0298e0b000a00949db8d4b06160bc410c80e703c20224013802f06321e743918715016900be1b68064804f00c473640058432009418581151a960094185800505e20784044802710360184706810b080a142a013cd4b1b86) (ReplayFast.packedGroup 6 0x4e9d080d9001b240c00a40038032000c0068455223a039401d8026801b115400d800d02c600fc01e400d9602041453e8a9d153e2a4c54a8dc50239000e0728003223a0234185800d0032058c0c9895d00b2017c00b40038032002401f8002801310dc0828cd280070024002801301ca00640b18071007a03640018123022a25ec045403f81be058c023895d16c6064c061403d8106045200cc09f0031007e22c8457086e316459580411e65006602b80050026028c332866301ca115c0b193a10c8a007c00c803f008a000c29b80d302da00f408a80510105028e072845708b210dc046802102310136026881501d5009e185800d06360db403e80ac803b009c336400b83aa002a008c2170021005e00e8016813f02bc00b4007842e027a002c007000900ee01d80168137085c37e4051843a014204bc00701f1022e0038e6c8113085c0fb408783aa056a042c1d5039d020e1b580508103085c3ed407f8386014203ec0071f3901ee250801680f3085c6f74077842e0b32039c0511ac6005a038cea700a101ae5a6801680d30efc0284067800e0512032c251002d017e054801680b70794028405980ee0142029c247002d013e30a8016809b001c6f04049842e0b52023c1dd00a101160038e0e8087001c70e403f800e370a01ec0071ba900e60038d3e8063001c678402f800e372a016c07b00a1009e12580168047001c7134021800e00b404d4019800e377200ac0071c15004e0038b02801f001c6f3400b81ea0432003c007002e002c08780210016043c0038017002a001c008800b021e006424d803f0046005c00787cd10f9003e0058019093600f408788370026043400789e101d63b0c6e687e48047001c00b893f0142008c6bb80eb047e3b6409a8ebe8033004c00580070432206c30e815106da043c0038017127e18fc68f80ea8027002c0878007002e0054005810f000e005c9d08019002619b49bd887c8033002c3d3810f000e08640a883f50192206c1b686fd00ce04246bb80eb080a0f84382400b800e005c00580190616003488e802e8033002c003801903ee02aa00cc0270062001c005802701ca00e400c892f082e088201cc0070016039400882f9000e005c28481b9014639541f684c51a3e0d0c76740278016036c072907b00fe19b475e80070096031c16a86fd03ce025c01393b52661002e00380170042002a007c007002e08cc4a7810528ee04e2005c00f001600c6003861c801f001c0088dfd002e24fc6bb823f1a0e4aec007873c8017001c00b800b002b1a7c6bb82391d35002e0038011003e37f47d7873d0f3600c400a800b03ce0424647812f00a200e44cd8a9f153201bc3014039820e001c995833902b500c600386fc801f1e6c007402f845a011428440218616003488e893e802b001c00880170e0208cc11c802e801f007c0038011002e24fc9e4800b800e005c04d893f014218c40758d791095001e0038111000e036c070804b0b26039400580cf01ea092c336800f002a285c7d488691559003e00380e50016033c06d80e10096164c0da839c8017038407280c101b6012c08681a50d060a9444688ad13c21b3406a90f722fa1aa40078ec2800f002c003831a801f041417d812f12962c042d08071272a1d141918ac8800f001c005830b001a00c445d80af063a13dc295808704aa003c45b904503ce064421b805108fe12a43bf80fd004204ba007c8bb01360f7400d836d021a003c10586a91146257435b40318036085c12b831d223a144448082e9061209e2010c5a30a8e1e0c460400b800e008445d800b0062411201bc06f028500c600d81f1032211c4093400b800e008408681d5003601740978121191e22ec0c78dfd042e07c400f81a90e6a3f0c018803706ca4f24a2b81b101e2252c0b0800b161e25346d3403782822a3c01980488063063c00d803122c100ce08a80d70cc20ce47d384fd011500c687b88ab0302225c36281e1096e011c0d040298dc2168c1764021800e22ec014802120ba22dc00d9045032210dc23f84a9009e04540978a9f0a06079c02882df0b4601743bf815914e10086003821711760db40109117031e043409d85bd23320eec03d81ad06d6219c4f280a70c5900a66478006804b04bc54989a10e8a2b02010c33500060454886400f9a3e02b40754007800e0c6c10b800700062ef439e879b00520024007815128120194034803903663e9c06b910d004a00cc9c1937700a604aa007c00f04ee042c003805b042e000c5de87351f8600246fe82af05960b24086812f03aa04ec01082470062016453f88e3154100c6a2b93c906ca01cc0f14021800600a40108003005237f4a2b870106ca00dc5c884e4801f001c021800700b63cec08a821700062ef439d876f001200c4123800f016e12e4434929b08920cbc5fe8f7d244e11b2007c64509720cc40074031800e085c018404389720e7a018c0030052002425c88690043008494d400f9c923a3462d8ec4800f001c185800d00620e4c0078347008601840dd8009025e311c02e8f811b423dfc7be814b03ea151c04a4043801e0e24185800d021a04bc1dd80bb106e06ec7f2870f13c21b3487b8947094603cc5ae4031800e44740188007015e079c02882e90616003400482170a7a0954165812f188e068c2d1873b06621dbc06e80e904fe)) (q (ReplayFast.packedGroup 5 0x36001800b0de217a4004899b031a041c01a833911ad002e00489ab00060014004800b135217fc21b8063025e266c6de8a7b04e603644d1400b801226ac001800501ca10dc09780630b4600244d2899b031a041c01a8109004212446a0839913ce4af44cb83390afa018403680df1b1a280c02e80850e0e02c401c40098012311c00580028013000c9f88003001a1bc400482f3001e18d4094803511ae2a7a007c08f0005003600184370017018c004812f0f622b62004c0030012018c0058003000a039421b8063001a002409787b115ae169454c400d80064fc4004c009188e000c0318009025e00143d88ad7153217fc53d8029158a18ac06c8a668013000c00482f5020e0bcc0948035025e018c2d188d71532060c13189170f8e11fc54780b500b9002600182f3006a041c0848003000a03940108399086e04bc031833900de0c1408a8a98800b000c0029045000604bc002806320ba034402e800d0db611542d1843705be029464780090be6003c4d4899b132e268c2a3837c801f000c002905d00c6034402e800d0012014c2f9812f0db611542d180a5191e01bc0bd8025093e425c007874514e24dac54a400f825e1b6c53c8ac914d619ec3a4400d825e168c64789ab15be00dc54f4009800a04bc64780091352266c4d085fd0a8e008a004c0e50006001482e80d100ba018c09785a302f6323c037802508aa01941ee807c800b000c00280630012002c62380d1001a0172004c003000a19b483d8f410de2042402785f90c6a063401a93f11fd600740334005800600240318003086e003402e80d1000a09da006c12f00aa003454c899b0f8e2a7a006c12f0b4600344d293a31351003609785a300de0c143a28ad68013000c031812500ba04240358457031a00d421b80e507ea00842f98095010e00cc06283348007000c004801b001d0026001800900963acc0448230801300240068003106e003c048809912062974761400f9d66320c007400d800619b49d0809b0112003c04e88371906061c03c400982c6000c07380df001a00240098071005a05e45b180770185004e0728d33223a020408a400d81ce00d422b8163007e00f400f40038006003400d816300e600ac0098659032606b437d800e8027063c03d807322c2004c046809d0126179c03486c700fd004e00d82d3026601fa006c0150006004c00b805d0122003200bc12f003201345ae80170a8e112c02140179516441456f40158006058c039866d1e82027c027805b00ea074400b8091030e04dc42889fd08fe0abc0338014802f017400b801994fa2a648828a9e802f000c04f8096802b054c55e90d71505) (q (ReplayFast.packedGroup 1 0x2e402480a1020200bc14080611b5200c405887470001002600489ab00060014004800d135217fc0058063134a04bc4cd94bf14f601544d1809100b9) (ReplayFast.packedGroup 0 0x6002482280050012000c00880e520ba323c00d800700ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29871 : (runProg 6 (evenMask 217) (s29871,get4 s29871 0) p29871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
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
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6321 := (m.poolC false [20, 39] [30] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h68 h76 h82 h84 h86 h88 h92 h104 h106 h116 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u76 (R u68 Z175 68) 76) 84)
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29871 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1267,(R Z5105 u100 100),Z1267,Z1267⟩,⟨Z2152,(R Z6194 u82 82),Z2152,Z2152⟩,⟨Z2979,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R Z4034 u72 72),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1447,(R (R Z5365 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2349,(R (R Z6575 u40 40) u104 104),Z2349,Z2349⟩,⟨(R u127 Z3163 127),Z7596,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4426,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5533,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2532 113),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z7719,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z766 15),Z4712,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1944,(R Z5798 u106 106),Z1944,Z1944⟩,⟨(R Z2775 u22 22),Z7122,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3602,(R (R Z7825 u40 40) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1293,Z5185,Z1293,Z1293⟩,⟨Z2218,(R (R Z6322 u40 40) u104 104),Z2218,Z2218⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z7288 u82 82),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4186 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1492,(R (R Z5382 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2368,(R (R Z6636 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3199,(R (R Z7640 u92 92) u116 116),Z3199,Z3199⟩⟩,⟨⟨Z696,Z4500,Z696,Z696⟩,⟨Z1765,(R Z5568 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z7012,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R (R Z7749 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R (R (R Z4792 u22 22) u72 72) u86 86) u106 106),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1975,(R Z5845 u106 106),Z1975,Z1975⟩,⟨(R u63 Z2814 63),(R (R Z7153 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,Z7845,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3848,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,(R (R (R Z5326 u22 22) u86 86) u126 126),Z1310,Z1310⟩,⟨Z2248,Z6448,Z2248,Z2248⟩,⟨(R u127 Z3063 127),(R Z7369 u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4276 u22 22) u86 86) u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1519,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6656,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3251 127),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z719,(R Z4593 u106 106),Z719,Z719⟩,⟨Z1826,(R Z5711 u100 100),Z1826,Z1826⟩,⟨(R u113 Z2634 113),(R Z7040 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R Z7766 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z4861 u72 72) u100 100) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2083,Z6066,Z2083,Z2083⟩,⟨Z2859,(R Z7171 u116 116),Z2859,Z2859⟩,Z3680⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u86 86),Z3880,(R (R (R Z294 u66 66) u72 72) u86 86),(R (R (R Z294 u66 66) u72 72) u86 86)⟩,⟨Z1357,(R (R Z5343 u22 22) u86 86),Z1357,Z1357⟩,⟨Z2303,(R (R Z6506 u40 40) u104 104),Z2303,Z2303⟩,⟨Z3097,(R (R Z7469 u40 40) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R Z4306 u22 22) u86 86),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5418,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2505 u104 104),Z6895,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3269 63),Z7691,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4654 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1906,(R (R Z5767 u100 100) u126 126),Z1906,Z1906⟩,⟨(R u49 Z2719 49),(R (R Z7075 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3566,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u88 Z1165 88),(R (R Z5073 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2135,Z6132,Z2135,Z2135⟩,⟨(R u113 Z2940 113),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1277,(R Z5141 u106 106),Z1277,Z1277⟩,⟨Z2156,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2156,Z2156⟩,⟨Z2986,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z406,(R (R Z4128 u22 22) u86 86),Z406,Z406⟩,⟨Z1465,(R (R Z5370 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2354,(R (R Z6603 u40 40) u104 104),Z2354,Z2354⟩,⟨(R Z3175 u126 126),(R (R Z7612 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z669,(R Z4444 u106 106),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5538,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z6985 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,Z7725,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z787 79),(R Z4728 u126 126),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1957,Z5807,Z1957,Z1957⟩,⟨(R Z2779 u22 22),Z7131,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3616,(R (R Z7829 u40 40) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3817,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1297,(R (R Z5313 u22 22) u86 86),Z1297,Z1297⟩,⟨Z2229,(R Z6338 u116 116),Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R Z7292 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R (R Z4255 u22 22) u86 86),Z459,Z459⟩,⟨Z1496,(R (R Z5386 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2376,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2376,Z2376⟩,⟨(R u63 Z3233 63),(R (R (R Z7645 u40 40) u92 92) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z705,(R Z4526 u106 106),Z705,Z705⟩,⟨Z1786,(R Z5598 u100 100),Z1786,Z1786⟩,⟨(R u113 Z2573 113),(R (R Z7017 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,(R (R Z7753 u40 40) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z4797 u22 22) u72 72) u86 86),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1993,Z5860,Z1993,Z1993⟩,⟨(R u63 Z2824 63),(R (R Z7157 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1324,(R (R (R Z5330 u22 22) u86 86) u100 100),Z1324,Z1324⟩,⟨Z2256,(R Z6462 u92 92),Z2256,Z2256⟩,⟨Z3075,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3075,Z3075⟩⟩,⟨⟨Z512,(R (R Z4284 u22 22) u86 86),Z512,Z512⟩,⟨Z1532,(R (R Z5406 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6672,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z723,Z4608,Z723,Z723⟩,⟨(R (R Z1844 u4 4) u40 40),(R Z5732 u106 106),(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R Z2669 u20 20),(R Z7044 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3521,(R (R Z7776 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z1069,(R Z4878 u72 72),Z1069,Z1069⟩,⟨Z2104,Z6078,Z2104,Z2104⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7195 u40 40) u82 82) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3688⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u86 86),Z3884,(R (R (R Z299 u66 66) u72 72) u86 86),(R (R (R Z299 u66 66) u72 72) u86 86)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5349 u22 22) u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2319,Z6540,Z2319,Z2319⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7473 u40 40) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4336,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨(R u49 Z2514 49),(R Z6907 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R (R Z7698 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4664 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1922,(R (R Z5772 u100 100) u106 106),Z1922,Z1922⟩,⟨(R u113 Z2733 113),Z7098,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3579,Z7810,Z3579,Z3579⟩⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5077 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2140,(R (R Z6144 u40 40) u104 104),Z2140,Z2140⟩,⟨(R u113 Z2952 113),(R Z7243 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3769,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1285,(R (R Z5156 u100 100) u126 126),Z1285,Z1285⟩,⟨Z2191,(R Z6232 u82 82),Z2191,Z2191⟩,⟨Z2990,(R (R (R Z7276 u40 40) u82 82) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z424 1),Z4146,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1478,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1478,Z1478⟩,⟨Z2360,Z6616,Z2360,Z2360⟩,⟨Z3188,(R (R Z7616 u40 40) u104 104),Z3188,Z3188⟩⟩,⟨⟨Z685,Z4456,Z685,Z685⟩,⟨Z1730,(R (R Z5544 u100 100) u106 106),Z1730,Z1730⟩,⟨Z2541,Z6995,Z2541,Z2541⟩,⟨Z3392,(R Z7731 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z4784 u22 22) u72 72) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1967,(R Z5816 u126 126),Z1967,Z1967⟩,⟨(R (R Z2801 u86 86) u126 126),Z7135,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3620,Z7833,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z1301,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1301,Z1301⟩,⟨Z2238,Z6410,Z2238,Z2238⟩,⟨(R u127 Z3045 127),(R (R Z7342 u83 83) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z478,(R (R Z4260 u22 22) u86 86),Z478,Z478⟩,⟨Z1501,(R (R Z5393 u22 22) u86 86),Z1501,Z1501⟩,⟨(R (R Z2395 u106 106) u126 126),(R (R Z6646 u40 40) u104 104),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u63 Z3238 63),(R Z7650 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z711,(R Z4550 u126 126),Z711,Z711⟩,⟨Z1808,(R Z5615 u100 100),Z1808,Z1808⟩,⟨(R u49 Z2595 49),(R (R Z7021 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3464,Z7757,Z3464,Z3464⟩⟩,⟨⟨(R Z940 u20 20),(R Z4815 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2002 u40 40),(R Z5871 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),Z7161,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3661⟩⟩,⟨⟨⟨Z258,Z3868,Z258,Z258⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5334 u22 22) u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2265 u12 12),(R (R (R Z6467 u40 40) u92 92) u104 104),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3086,(R Z7387 u83 83),Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4294 u22 22) u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1549 u126 126),(R (R Z5410 u22 22) u86 86),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R Z2478 u40 40),(R Z6690 u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),(R Z7681 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4628,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1892,Z5741,Z1892,Z1892⟩,⟨(R Z2673 u20 20),(R Z7049 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3542,(R (R Z7780 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R Z1074 u86 86),(R (R Z4885 u72 72) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2109,Z6100,Z2109,Z2109⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7217 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3703⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z3946 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1395,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1395,Z1395⟩,⟨Z2330,(R (R Z6544 u40 40) u104 104),Z2330,Z2330⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R (R Z7571 u40 40) u92 92) u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),Z4356,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),Z5509,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2524 49),(R Z6916 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),Z7707,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4676,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1930,(R Z5779 u100 100),Z1930,Z1930⟩,⟨(R u113 Z2744 113),Z7106,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3589,Z7817,Z3589,Z3589⟩⟩,⟨⟨Z1236,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1236,Z1236⟩,⟨Z2144,(R Z6158 u116 116),Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R Z7249 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1289,(R Z5164 u126 126),Z1289,Z1289⟩,⟨Z2211,Z6298,Z2211,Z2211⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z7282 u82 82),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4170,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1482,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1482,Z1482⟩,⟨Z2364,(R (R Z6631 u40 40) u104 104),Z2364,Z2364⟩,⟨Z3195,(R Z7631 u116 116),Z3195,Z3195⟩⟩,⟨⟨Z690,Z4480,Z690,Z690⟩,⟨Z1737,(R Z5552 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2545 49),Z7000,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,Z7744,Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4788 u22 22) u72 72) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1971 u104 104),(R Z5838 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z7142 u116 116),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3637,Z7838,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3837,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1305,(R (R Z5321 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2243,(R (R Z6424 u40 40) u104 104),Z2243,Z2243⟩,⟨(R u127 Z3056 127),(R Z7356 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4268 u22 22) u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1510,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1510,Z1510⟩,⟨(R (R Z2400 u106 106) u126 126),(R (R Z6650 u40 40) u104 104),(R (R Z2400 u106 106) u126 126),(R (R Z2400 u106 106) u126 126)⟩,⟨(R u63 Z3247 63),(R (R Z7657 u92 92) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z715,(R Z4576 u100 100),Z715,Z715⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5666 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u49 Z2606 49),Z7030,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3491,Z7762,Z3491,Z3491⟩⟩,⟨⟨Z1038,(R (R Z4852 u72 72) u106 106),Z1038,Z1038⟩,⟨(R Z2025 u104 104),Z6042,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),Z7165,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3668⟩⟩,⟨⟨⟨(R Z271 u22 22),Z3876,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1343,(R (R Z5338 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u76 Z2287 76),(R (R Z6482 u92 92) u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3093,(R Z7433 u92 92),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4301 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5414 u22 22) u86 86) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2501 u104 104),(R Z6884 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3265 63),(R (R Z7686 u92 92) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4640,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,(R Z5752 u126 126),Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R Z7058 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3557,Z7793,Z3557,Z3557⟩⟩,⟨⟨(R Z1153 u24 24),(R (R Z4897 u72 72) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2130 u106 106),(R Z6122 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),(R Z7226 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z4006 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5361 u22 22) u86 86),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2344,Z6552,Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R (R Z7581 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4388,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,Z5517,Z1659,Z1659⟩,⟨(R u113 Z2528 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3316 u126 126),(R (R (R Z7715 u40 40) u104 104) u116 116),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u79 Z757 79),Z4694,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1934,(R (R Z5788 u100 100) u126 126),Z1934,Z1934⟩,⟨Z2756,(R Z7112 u92 92),Z2756,Z2756⟩,⟨Z3595,(R (R Z7821 u40 40) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z1259,(R (R Z5085 u22 22) u86 86),Z1259,Z1259⟩,⟨Z2148,(R Z6176 u82 82),Z2148,Z2148⟩,⟨Z2972,(R Z7253 u82 82),Z2972,Z2972⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1268,(R Z5108 u106 106),Z1268,Z1268⟩,⟨Z2153,(R Z6196 u82 82),Z2153,Z2153⟩,⟨Z2981,(R Z7264 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4046 u72 72) u126 126),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1452,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1452,Z1452⟩,⟨Z2351,(R (R Z6576 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R (R Z7598 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4430 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5534,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2533 113),(R Z6978 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,Z7722,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z767 15),Z4716,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1945 u40 40),(R Z5800 u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2776 u22 22),Z7127,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3613,(R (R Z7826 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1294,Z5188,Z1294,Z1294⟩,⟨Z2219,(R (R Z6323 u40 40) u104 104),Z2219,Z2219⟩,⟨(R (R Z3017 u106 106) u126 126),(R Z7289 u82 82),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4188 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1493,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1493,Z1493⟩,⟨Z2369,(R (R Z6639 u40 40) u104 104),Z2369,Z2369⟩,⟨Z3200,(R Z7642 u92 92),Z3200,Z3200⟩⟩,⟨⟨Z697,(R Z4510 u126 126),Z697,Z697⟩,⟨Z1770,(R (R Z5571 u106 106) u126 126),Z1770,Z1770⟩,⟨(R u49 Z2550 49),Z7014,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,(R (R Z7750 u40 40) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R (R (R Z4793 u22 22) u72 72) u86 86),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1976 u104 104),(R Z5848 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z7154 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3645,(R Z7847 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3849,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1311,(R (R Z5327 u22 22) u86 86),Z1311,Z1311⟩,⟨Z2250,(R Z6452 u92 92),Z2250,Z2250⟩,⟨Z3068,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z491,(R (R Z4278 u22 22) u86 86),Z491,Z491⟩,⟨(R Z1525 u22 22),(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6660,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3252 127),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z720,(R Z4596 u106 106),Z720,Z720⟩,⟨Z1832,(R Z5715 u100 100),Z1832,Z1832⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z7041 u82 82) u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3500,(R Z7767 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z1063,(R (R Z4862 u72 72) u100 100),Z1063,Z1063⟩,⟨Z2084,Z6070,Z2084,Z2084⟩,⟨Z2860,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z2860,Z2860⟩,Z3683⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z3881,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1361,(R (R Z5344 u22 22) u86 86),Z1361,Z1361⟩,⟨Z2304,(R (R Z6507 u40 40) u104 104),Z2304,Z2304⟩,⟨Z3100,(R (R Z7470 u40 40) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4308 u22 22) u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5420,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),Z6900,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z7692,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4656 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1911,(R (R Z5768 u100 100) u106 106),Z1911,Z1911⟩,⟨(R u113 Z2727 113),(R Z7095 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3572,(R (R Z7801 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z1171,(R (R Z5074 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2137,Z6134,Z2137,Z2137⟩,⟨(R u113 Z2943 113),(R (R Z7236 u82 82) u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1280,(R Z5151 u100 100),Z1280,Z1280⟩,⟨Z2159,(R Z6212 u82 82),Z2159,Z2159⟩,⟨Z2987,(R (R (R Z7273 u40 40) u82 82) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1470,(R (R Z5371 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2355,(R (R Z6604 u40 40) u104 104),Z2355,Z2355⟩,⟨Z3182,(R (R Z7613 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨Z671,Z4446,Z671,Z671⟩,⟨Z1712,Z5539,Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6987,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,Z7726,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z788 79),(R Z4730 u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1958,(R Z5810 u126 126),Z1958,Z1958⟩,⟨Z2782,Z7132,Z2782,Z2782⟩,⟨Z3617,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1298,(R (R Z5314 u22 22) u86 86),Z1298,Z1298⟩,⟨Z2230,Z6346,Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R (R Z7320 u83 83) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z465,(R (R Z4256 u22 22) u86 86),Z465,Z465⟩,⟨Z1497,(R (R Z5387 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2378,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2378,Z2378⟩,⟨(R u63 Z3234 63),(R Z7646 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z706,Z4534,Z706,Z706⟩,⟨Z1787,(R Z5601 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2575 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,Z7754,Z3456,Z3456⟩⟩,⟨⟨Z935,(R (R (R (R Z4798 u22 22) u72 72) u86 86) u126 126),Z935,Z935⟩,⟨(R Z1998 u40 40),Z5864,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2826 63),Z7158,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3654⟩⟩,⟨⟨⟨Z244,Z3861,Z244,Z244⟩,⟨Z1333,(R (R Z5331 u22 22) u86 86),Z1333,Z1333⟩,⟨Z2259,(R Z6464 u92 92),Z2259,Z2259⟩,⟨Z3080,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1538,(R (R (R Z5407 u22 22) u86 86) u126 126),Z1538,Z1538⟩,⟨Z2454,(R Z6678 u116 116),Z2454,Z2454⟩,⟨(R u127 Z3256 127),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4612,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,(R Z5734 u106 106),Z1871,Z1871⟩,⟨(R Z2670 u20 20),(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3524,(R (R Z7777 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R Z1070 u86 86),(R Z4879 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2105,Z6082,Z2105,Z2105⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7201 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3697⟩⟩,⟨⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5350 u22 22) u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2326,(R (R Z6541 u40 40) u104 104),Z2326,Z2326⟩,⟨(R Z3120 u92 92),Z7479,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z618,Z4340,Z618,Z618⟩,⟨(R Z1627 u24 24),Z5462,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2515 49),(R Z6909 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),Z7700,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4668 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1923,(R (R (R Z5773 u100 100) u106 106) u126 126),Z1923,Z1923⟩,⟨(R u113 Z2738 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3581,Z7811,Z3581,Z3581⟩⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5078 u22 22) u86 86) u100 100),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2141,Z6146,Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R Z7244 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1286,(R Z5158 u106 106),Z1286,Z1286⟩,⟨Z2197,(R (R (R Z6265 u40 40) u83 83) u104 104),Z2197,Z2197⟩,⟨Z2991,(R (R (R Z7277 u40 40) u82 82) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z426 1),Z4160,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1479,(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),Z1479,Z1479⟩,⟨Z2361,Z6626,Z2361,Z2361⟩,⟨Z3189,(R (R Z7617 u40 40) u104 104),Z3189,Z3189⟩⟩,⟨⟨Z686,Z4462,Z686,Z686⟩,⟨Z1733,(R Z5545 u100 100),Z1733,Z1733⟩,⟨(R u49 Z2542 49),Z6996,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,(R (R Z7734 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z811,(R (R (R Z4785 u22 22) u72 72) u86 86),Z811,Z811⟩,⟨Z1968,Z5829,Z1968,Z1968⟩,⟨(R Z2802 u86 86),Z7136,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3632,Z7835,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1302,(R (R Z5318 u22 22) u86 86),Z1302,Z1302⟩,⟨Z2240,Z6412,Z2240,Z2240⟩,⟨(R u127 Z3049 127),(R Z7349 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4262 u22 22) u86 86),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1503,(R (R Z5394 u22 22) u86 86),Z1503,Z1503⟩,⟨(R (R Z2397 u106 106) u126 126),(R (R Z6647 u40 40) u104 104),(R (R Z2397 u106 106) u126 126),(R (R Z2397 u106 106) u126 126)⟩,⟨(R u63 Z3239 63),(R Z7651 u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z712,(R (R Z4564 u100 100) u106 106),Z712,Z712⟩,⟨(R Z1812 u100 100),(R Z5636 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2596 49),Z7022,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3465,Z7758,Z3465,Z3465⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4825 u72 72) u126 126),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2016,(R Z5872 u126 126),Z2016,Z2016⟩,⟨(R u127 Z2841 127),Z7162,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3663⟩⟩,⟨⟨⟨Z262,Z3873,Z262,Z262⟩,⟨(R Z1339 u82 82),(R (R Z5335 u22 22) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2274,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2274,Z2274⟩,⟨Z3087,(R Z7394 u83 83),Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4296 u22 22) u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1550 u86 86) u126 126),(R (R (R Z5411 u22 22) u86 86) u126 126),(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R Z2479 u40 40),(R Z6702 u116 116),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3261 127),(R (R Z7682 u92 92) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4630,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1893,(R Z5742 u126 126),Z1893,Z1893⟩,⟨Z2700,(R (R Z7050 u82 82) u116 116),Z2700,Z2700⟩,⟨Z3543,(R (R Z7781 u40 40) u104 104),Z3543,Z3543⟩⟩,⟨⟨Z1075,(R (R Z4887 u72 72) u106 106),Z1075,Z1075⟩,⟨Z2122,(R Z6104 u82 82),Z2122,Z2122⟩,⟨Z2912,(R Z7218 u82 82),Z2912,Z2912⟩,Z3704⟩⟩,⟨⟨⟨(R u15 Z317 15),(R (R (R Z3986 u22 22) u72 72) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1398,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1398,Z1398⟩,⟨Z2338,Z6546,Z2338,Z2338⟩,⟨Z3124,(R Z7573 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z630 15),Z4360,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u88 Z1646 88),Z5510,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2525 113),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),(R (R Z7712 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4680,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1931,(R (R Z5782 u100 100) u126 126),Z1931,Z1931⟩,⟨(R u113 Z2745 113),(R Z7107 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3591,(R (R Z7818 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z1248,(R (R Z5082 u22 22) u86 86),Z1248,Z1248⟩,⟨Z2145,Z6162,Z2145,Z2145⟩,⟨Z2965,(R (R (R Z7250 u40 40) u82 82) u104 104),Z2965,Z2965⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1290,(R Z5174 u106 106),Z1290,Z1290⟩,⟨Z2212,(R Z6302 u92 92),Z2212,Z2212⟩,⟨(R Z3013 u126 126),(R Z7283 u82 82),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4174,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1483,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1483,Z1483⟩,⟨Z2365,(R (R Z6632 u40 40) u104 104),Z2365,Z2365⟩,⟨Z3196,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3196,Z3196⟩⟩,⟨⟨Z691,Z4482,Z691,Z691⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),Z5555,(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩,⟨(R u49 Z2546 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,Z7746,Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z4789 u22 22) u72 72) u86 86) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1972 u104 104),(R Z5839 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2806,Z7144,Z2806,Z2806⟩,⟨Z3639,Z7839,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3842,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1306,(R (R Z5323 u22 22) u86 86),Z1306,Z1306⟩,⟨Z2244,Z6434,Z2244,Z2244⟩,⟨(R u127 Z3057 127),(R Z7361 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z484,(R (R Z4270 u22 22) u86 86),Z484,Z484⟩,⟨Z1512,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6651 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3248 127),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z716,(R Z4584 u100 100),Z716,Z716⟩,⟨(R Z1817 u67 67),(R (R Z5692 u106 106) u126 126),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u49 Z2609 49),Z7032,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3493,(R Z7763 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R Z1044 u22 22),(R Z4855 u72 72),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2027 u104 104),Z6050,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2850 127),Z7166,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3670⟩⟩,⟨⟨⟨(R Z272 u22 22),Z3877,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1345,(R (R (R Z5339 u22 22) u86 86) u126 126),Z1345,Z1345⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6486 u92 92),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3094,(R (R Z7446 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z4302 u22 22) u86 86),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5415 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2502 u104 104),(R Z6889 u92 92),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3266 63),(R Z7687 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4646 u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1899,(R (R Z5754 u100 100) u106 106),Z1899,Z1899⟩,⟨(R u49 Z2707 49),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3559,(R (R Z7797 u40 40) u104 104),Z3559,Z3559⟩⟩,⟨⟨(R Z1154 u24 24),(R Z4899 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2131 u106 106),(R Z6124 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),(R (R Z7227 u82 82) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z4022 u72 72) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1416 u20 20),(R (R (R Z5362 u22 22) u86 86) u126 126),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2345,Z6556,Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z7584,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4396 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5521,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6971 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R (R Z7716 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z760 15),Z4696,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1941,(R Z5789 u106 106),Z1941,Z1941⟩,⟨Z2764,(R Z7114 u92 92),Z2764,Z2764⟩,⟨Z3596,(R (R Z7822 u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z1260,(R (R Z5086 u22 22) u86 86),Z1260,Z1260⟩,⟨Z2149,(R Z6184 u82 82),Z2149,Z2149⟩,⟨Z2976,(R (R Z7254 u82 82) u116 116),Z2976,Z2976⟩,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1271,(R Z5131 u106 106),Z1271,Z1271⟩,⟨Z2154,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2154,Z2154⟩,⟨Z2983,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R (R Z4048 u72 72) u126 126),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1456,(R (R Z5367 u22 22) u86 86),Z1456,Z1456⟩,⟨Z2352,Z6588,Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z7604,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4436,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6980 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z7723,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z768 15),(R Z4718 u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1955,(R (R Z5801 u106 106) u126 126),Z1955,Z1955⟩,⟨(R Z2777 u22 22),Z7128,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3614,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1295,(R Z5189 u126 126),Z1295,Z1295⟩,⟨Z2223,(R (R Z6324 u40 40) u104 104),Z2223,Z2223⟩,⟨Z3018,(R (R Z7290 u82 82) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4253 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1494,(R (R Z5384 u22 22) u86 86),Z1494,Z1494⟩,⟨Z2370,(R (R Z6640 u40 40) u104 104),Z2370,Z2370⟩,⟨Z3201,(R Z7643 u92 92),Z3201,Z3201⟩⟩,⟨⟨Z702,(R Z4512 u126 126),Z702,Z702⟩,⟨Z1782,Z5573,Z1782,Z1782⟩,⟨(R u49 Z2551 49),Z7015,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R (R Z4795 u22 22) u72 72) u86 86),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1977,(R (R Z5849 u106 106) u126 126),Z1977,Z1977⟩,⟨(R u63 Z2820 63),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3647,Z7851,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3854,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1320,(R (R Z5328 u22 22) u86 86),Z1320,Z1320⟩,⟨Z2253,(R Z6454 u92 92),Z2253,Z2253⟩,⟨Z3071,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4280 u22 22) u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1527,(R (R Z5404 u22 22) u86 86),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6662 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z721,Z4600,Z721,Z721⟩,⟨(R (R Z1840 u4 4) u40 40),(R (R Z5716 u100 100) u126 126),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨Z2652,(R Z7042 u82 82),Z2652,Z2652⟩,⟨Z3505,Z7768,Z3505,Z3505⟩⟩,⟨⟨Z1064,(R (R Z4866 u72 72) u100 100),Z1064,Z1064⟩,⟨Z2095,(R (R Z6074 u40 40) u104 104),Z2095,Z2095⟩,⟨Z2870,(R (R Z7190 u82 82) u92 92),Z2870,Z2870⟩,Z3684⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z3882,(R (R (R Z296 u66 66) u72 72) u86 86),(R (R (R Z296 u66 66) u72 72) u86 86)⟩,⟨Z1363,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1363,Z1363⟩,⟨Z2316,(R Z6522 u116 116),Z2316,Z2316⟩,⟨Z3109,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),(R (R (R Z4310 u22 22) u86 86) u126 126),(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5424 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6904 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),(R Z7694 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4658 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1918,(R (R Z5769 u100 100) u106 106),Z1918,Z1918⟩,⟨(R u113 Z2731 113),Z7096,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3574,(R (R Z7802 u40 40) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R Z1181 u83 83),(R (R Z5075 u22 22) u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2138,(R (R Z6142 u40 40) u104 104),Z2138,Z2138⟩,⟨(R u113 Z2946 113),(R (R Z7237 u82 82) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1282,(R Z5153 u100 100),Z1282,Z1282⟩,⟨Z2162,(R (R Z6222 u82 82) u116 116),Z2162,Z2162⟩,⟨Z2988,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z414 1),Z4140,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,(R (R (R Z5372 u22 22) u86 86) u126 126),Z1471,Z1471⟩,⟨Z2358,Z6608,Z2358,Z2358⟩,⟨Z3183,(R (R Z7614 u40 40) u104 104),Z3183,Z3183⟩⟩,⟨⟨Z676,Z4448,Z676,Z676⟩,⟨Z1723,(R Z5541 u126 126),Z1723,Z1723⟩,⟨(R u113 Z2538 113),Z6993,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z7727 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1959,Z5812,Z1959,Z1959⟩,⟨Z2791,Z7133,Z2791,Z2791⟩,⟨Z3618,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1299,(R (R Z5315 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2231,(R Z6404 u92 92),Z2231,Z2231⟩,⟨(R u63 Z3036 63),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z466,(R (R Z4258 u22 22) u86 86),Z466,Z466⟩,⟨Z1499,(R (R Z5388 u22 22) u86 86),Z1499,Z1499⟩,⟨Z2383,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2383,Z2383⟩,⟨(R u63 Z3235 63),(R Z7648 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z707,Z4538,Z707,Z707⟩,⟨Z1788,Z5604,Z1788,Z1788⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z7019 u40 40) u104 104) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3458,Z7755,Z3458,Z3458⟩⟩,⟨⟨Z937,(R Z4813 u72 72),Z937,Z937⟩,⟨(R Z1999 u40 40),(R Z5868 u126 126),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2834 127),Z7159,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3656⟩⟩,⟨⟨⟨Z247,Z3864,Z247,Z247⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5332 u22 22) u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2263,(R (R (R Z6465 u40 40) u92 92) u104 104),Z2263,Z2263⟩,⟨Z3084,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1547 u86 86),(R (R Z5408 u22 22) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2475 u40 40),Z6686,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3257 127),(R Z7677 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4620 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1873,(R Z5736 u106 106),Z1873,Z1873⟩,⟨(R Z2671 u20 20),(R Z7047 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3525,(R (R Z7778 u40 40) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R Z1071 u86 86),(R (R Z4883 u72 72) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2107,Z6086,Z2107,Z2107⟩,⟨(R u88 Z2889 88),(R (R Z7215 u82 82) u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3699⟩⟩,⟨⟨⟨(R u15 Z305 15),Z3886,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1390 u92 92),(R (R (R Z5351 u22 22) u86 86) u126 126),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2327,(R (R Z6542 u40 40) u104 104),Z2327,Z2327⟩,⟨(R (R Z3121 u92 92) u116 116),Z7485,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4344 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1629,(R Z5463 u126 126),Z1629,Z1629⟩,⟨(R u49 Z2518 49),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z7702 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4670 u106 106) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1924,(R Z5775 u100 100),Z1924,Z1924⟩,⟨(R u113 Z2739 113),Z7101,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3582,Z7813,Z3582,Z3582⟩⟩,⟨⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R (R Z5079 u22 22) u86 86),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨Z2142,Z6150,Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R (R Z7245 u82 82) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3773,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1287,Z5161,Z1287,Z1287⟩,⟨Z2198,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2198,Z2198⟩,⟨Z2995,(R Z7278 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z434 65),(R Z4164 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1480,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1480,Z1480⟩,⟨Z2362,Z6628,Z2362,Z2362⟩,⟨Z3192,Z7623,Z3192,Z3192⟩⟩,⟨⟨Z688,Z4470,Z688,Z688⟩,⟨Z1735,(R Z5547 u100 100),Z1735,Z1735⟩,⟨(R u49 Z2543 49),Z6997,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3394,(R (R Z7741 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4786 u22 22) u72 72) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1969,Z5832,Z1969,Z1969⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z7138 u40 40) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3633,Z7836,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3831,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1303,(R (R Z5319 u22 22) u86 86),Z1303,Z1303⟩,⟨Z2241,(R (R Z6422 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u127 Z3050 127),(R Z7353 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4264 u22 22) u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1504,(R (R Z5395 u22 22) u86 86),Z1504,Z1504⟩,⟨(R Z2398 u126 126),(R (R Z6648 u40 40) u104 104),(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨(R u63 Z3241 63),(R (R (R Z7653 u40 40) u92 92) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z713,(R Z4568 u100 100),Z713,Z713⟩,⟨(R (R Z1813 u67 67) u100 100),Z5648,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u49 Z2597 49),Z7026,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z7759,Z3488,Z3488⟩⟩,⟨⟨Z1023,(R Z4827 u72 72),Z1023,Z1023⟩,⟨Z2019,Z6030,Z2019,Z2019⟩,⟨(R u127 Z2846 127),Z7163,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3665⟩⟩,⟨⟨⟨(R Z268 u22 22),Z3874,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5336 u22 22) u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u76 Z2275 76),(R Z6474 u92 92),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3091,(R Z7411 u92 92),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4298 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5412 u22 22) u86 86),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨Z2492,(R Z6706 u116 116),Z2492,Z2492⟩,⟨(R u127 Z3263 127),(R Z7684 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4632,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1894,Z5748,Z1894,Z1894⟩,⟨(R u49 Z2701 49),(R Z7051 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3553,Z7786,Z3553,Z3553⟩⟩,⟨⟨Z1129,(R (R (R Z4888 u72 72) u106 106) u126 126),Z1129,Z1129⟩,⟨Z2125,Z6110,Z2125,Z2125⟩,⟨(R u49 Z2917 49),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3706⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R (R Z3988 u22 22) u72 72) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,(R (R Z5359 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2342,Z6548,Z2342,Z2342⟩,⟨(R u63 Z3125 63),(R Z7576 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4368 u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1647 88),(R Z5511 u100 100),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2526 113),(R (R Z6939 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R (R Z7713 u40 40) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4688,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1932,(R Z5784 u100 100),Z1932,Z1932⟩,⟨Z2753,(R Z7108 u92 92),Z2753,Z2753⟩,⟨Z3593,(R (R Z7819 u40 40) u104 104),Z3593,Z3593⟩⟩,⟨⟨Z1256,(R (R Z5083 u22 22) u86 86),Z1256,Z1256⟩,⟨Z2146,Z6166,Z2146,Z2146⟩,⟨Z2966,(R Z7251 u82 82),Z2966,Z2966⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3800,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1291,(R (R Z5177 u106 106) u126 126),Z1291,Z1291⟩,⟨Z2214,Z6310,Z2214,Z2214⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R Z7284 u82 82) u116 116),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1490,Z1490⟩,⟨Z2366,(R (R Z6634 u40 40) u104 104),Z2366,Z2366⟩,⟨Z3197,(R Z7638 u92 92),Z3197,Z3197⟩⟩,⟨⟨Z694,(R Z4488 u106 106),Z694,Z694⟩,⟨(R (R (R Z1762 u66 66) u100 100) u106 106),(R Z5558 u126 126),(R (R (R Z1762 u66 66) u100 100) u106 106),(R (R (R Z1762 u66 66) u100 100) u106 106)⟩,⟨(R u49 Z2547 49),(R (R Z7009 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,Z7747,Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4790 u22 22) u72 72) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1973 u104 104),(R Z5841 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2808 63),(R (R Z7145 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3641,(R Z7841 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3843,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R (R Z5324 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2245,(R Z6438 u116 116),Z2245,Z2245⟩,⟨(R u127 Z3061 127),(R (R (R Z7363 u40 40) u83 83) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4272 u22 22) u86 86),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1513,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6652 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7665 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z717,(R (R Z4588 u100 100) u126 126),Z717,Z717⟩,⟨Z1820,(R Z5708 u100 100),Z1820,Z1820⟩,⟨(R u49 Z2610 49),Z7036,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z7764,Z3495,Z3495⟩⟩,⟨⟨(R Z1045 u22 22),(R Z4857 u72 72),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2028 u104 104),(R Z6054 u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2852 127),(R Z7167 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3672⟩⟩,⟨⟨⟨(R Z273 u22 22),Z3878,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1350,(R (R Z5341 u22 22) u86 86),Z1350,Z1350⟩,⟨Z2295,(R Z6490 u92 92),Z2295,Z2295⟩,⟨Z3095,(R (R Z7454 u40 40) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4303 u22 22) u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5416 u22 22) u86 86) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2503,Z6891,Z2503,Z2503⟩,⟨(R u63 Z3267 63),Z7688,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4648 u126 126),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1900,(R Z5755 u100 100),Z1900,Z1900⟩,⟨(R u49 Z2713 49),(R Z7062 u83 83),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3560,(R (R Z7798 u40 40) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u88 Z1158 88),(R (R Z4900 u72 72) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2133 u106 106),Z6128,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),(R (R Z4024 u72 72) u106 106),(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨(R (R Z1418 u12 12) u20 20),(R (R (R Z5363 u22 22) u86 86) u100 100),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2347,(R Z6558 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z7587,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4400,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5525 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6972 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R (R Z7717 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z761 15),(R Z4706 u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1942,(R Z5796 u106 106),Z1942,Z1942⟩,⟨Z2767,(R Z7117 u92 92),Z2767,Z2767⟩,⟨Z3598,(R (R Z7823 u40 40) u104 104),Z3598,Z3598⟩⟩,⟨⟨Z1262,(R (R (R Z5087 u22 22) u86 86) u126 126),Z1262,Z1262⟩,⟨Z2150,(R (R Z6188 u82 82) u92 92),Z2150,Z2150⟩,⟨Z2977,(R Z7255 u82 82),Z2977,Z2977⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3761,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1273,(R Z5138 u100 100),Z1273,Z1273⟩,⟨Z2155,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2155,Z2155⟩,⟨Z2984,(R Z7270 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R (R Z4126 u22 22) u86 86),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1464,(R (R Z5369 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2353,(R (R Z6602 u40 40) u104 104),Z2353,Z2353⟩,⟨(R u127 Z3166 127),(R (R Z7605 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4440,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5536,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6981 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R Z7724 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4720 u126 126),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1956,Z5803,Z1956,Z1956⟩,⟨(R Z2778 u22 22),(R (R Z7130 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3615,(R (R Z7828 u40 40) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1296,(R Z5192 u126 126),Z1296,Z1296⟩,⟨Z2224,Z6326,Z2224,Z2224⟩,⟨(R u63 Z3019 63),(R (R Z7291 u82 82) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z455,(R (R Z4254 u22 22) u86 86),Z455,Z455⟩,⟨Z1495,(R (R Z5385 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2372,(R (R (R Z6641 u40 40) u104 104) u116 116),Z2372,Z2372⟩,⟨Z3203,(R Z7644 u92 92),Z3203,Z3203⟩⟩,⟨⟨Z704,(R Z4514 u100 100),Z704,Z704⟩,⟨Z1783,(R Z5583 u126 126),Z1783,Z1783⟩,⟨(R u113 Z2572 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R (R Z7752 u40 40) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z888 u20 20),(R (R (R Z4796 u22 22) u72 72) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1989,(R Z5859 u126 126),Z1989,Z1989⟩,⟨(R u63 Z2823 63),(R (R Z7156 u40 40) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3649,(R Z7852 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3858,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1321,(R (R Z5329 u22 22) u86 86),Z1321,Z1321⟩,⟨Z2254,(R Z6456 u92 92),Z2254,Z2254⟩,⟨Z3073,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R (R Z510 u66 66) u106 106),(R (R Z4282 u22 22) u86 86),(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,⟨Z1529,(R (R Z5405 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6670,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z722,Z4604,Z722,Z722⟩,⟨(R (R Z1843 u4 4) u40 40),(R Z5731 u126 126),(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨Z2664,(R Z7043 u82 82),Z2664,Z2664⟩,⟨Z3517,(R (R Z7769 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z1065,(R (R Z4876 u72 72) u106 106),Z1065,Z1065⟩,⟨Z2096,(R (R Z6075 u40 40) u104 104),Z2096,Z2096⟩,⟨(R Z2880 u40 40),(R Z7194 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3686⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z3883,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨Z1364,(R (R Z5348 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2318,Z6534,Z2318,Z2318⟩,⟨(R Z3118 u116 116),(R (R Z7472 u40 40) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R (R (R Z4312 u22 22) u86 86) u126 126),(R u76 (R u68 Z609 68) 76),(R u76 (R u68 Z609 68) 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5432,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),(R (R Z6905 u82 82) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),Z7696,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4660 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1920,(R (R Z5770 u100 100) u106 106),Z1920,Z1920⟩,⟨(R u113 Z2732 113),Z7097,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3575,Z7807,Z3575,Z3575⟩⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5076 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2139,(R (R Z6143 u40 40) u104 104),Z2139,Z2139⟩,⟨(R u113 Z2947 113),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3765,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1283,(R Z5155 u100 100),Z1283,Z1283⟩,⟨Z2189,(R Z6228 u82 82),Z2189,Z2189⟩,⟨Z2989,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z415 1),Z4142,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1473,(R (R (R Z5373 u22 22) u86 86) u100 100),Z1473,Z1473⟩,⟨Z2359,Z6612,Z2359,Z2359⟩,⟨Z3185,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3185,Z3185⟩⟩,⟨⟨Z682,Z4452,Z682,Z682⟩,⟨Z1729,(R Z5542 u100 100),Z1729,Z1729⟩,⟨(R u113 Z2540 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,Z7729,Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4761 u72 72) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1960,(R Z5813 u126 126),Z1960,Z1960⟩,⟨(R Z2800 u126 126),(R Z7134 u116 116),(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3619,(R (R Z7832 u40 40) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1300,(R (R Z5316 u22 22) u86 86),Z1300,Z1300⟩,⟨Z2237,Z6408,Z2237,Z2237⟩,⟨(R u63 Z3037 63),(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z477,(R (R Z4259 u22 22) u86 86),Z477,Z477⟩,⟨Z1500,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1500,Z1500⟩,⟨Z2389,(R (R Z6645 u40 40) u104 104),Z2389,Z2389⟩,⟨(R u63 Z3237 63),(R (R Z7649 u92 92) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z708,Z4546,Z708,Z708⟩,⟨Z1789,(R Z5607 u126 126),Z1789,Z1789⟩,⟨Z2594,(R (R Z7020 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3460,(R Z7756 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R Z939 u20 20),(R Z4814 u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2001 u40 40),(R Z5870 u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),(R Z7160 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3658⟩⟩,⟨⟨⟨Z249,Z3866,Z249,Z249⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R (R Z5333 u22 22) u86 86) u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2264 u12 12),(R (R (R Z6466 u40 40) u92 92) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3085,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4292 u22 22) u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5409 u22 22) u86 86),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2477,Z6688,Z2477,Z2477⟩,⟨(R u127 Z3258 127),(R (R Z7679 u92 92) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4624 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1885,(R (R Z5737 u106 106) u126 126),Z1885,Z1885⟩,⟨(R Z2672 u20 20),(R Z7048 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3536,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R Z1072 u86 86),(R (R Z4884 u72 72) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2108,Z6098,Z2108,Z2108⟩,⟨(R u88 Z2900 88),(R Z7216 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3701⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z3911 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5352 u22 22) u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2329,(R (R Z6543 u40 40) u104 104),Z2329,Z2329⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7567 u92 92),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4348,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R Z5467 u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2521 49),(R Z6915 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3296 127),(R (R Z7705 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4672 u106 106) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1929,(R Z5777 u100 100),Z1929,Z1929⟩,⟨(R u113 Z2743 113),(R Z7104 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3585,Z7814,Z3585,Z3585⟩⟩,⟨⟨Z1235,(R (R Z5080 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2143,Z6154,Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R Z7247 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1288,Z5163,Z1288,Z1288⟩,⟨Z2210,(R (R (R Z6267 u40 40) u83 83) u104 104),Z2210,Z2210⟩,⟨Z3006,(R Z7279 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z437 65),Z4168,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1481,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1481,Z1481⟩,⟨Z2363,(R (R Z6630 u40 40) u104 104),Z2363,Z2363⟩,⟨Z3194,Z7629,Z3194,Z3194⟩⟩,⟨⟨Z689,(R Z4476 u100 100),Z689,Z689⟩,⟨Z1736,(R (R Z5550 u100 100) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2544 49),Z6999,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,Z7743,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4787 u22 22) u72 72) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1970,(R Z5837 u126 126),Z1970,Z1970⟩,⟨(R (R Z2804 u86 86) u126 126),Z7140,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3635,(R Z7837 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3832,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1304,Z1304⟩,⟨Z2242,(R (R Z6423 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u127 Z3051 127),(R (R (R Z7355 u40 40) u83 83) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4266 u22 22) u86 86),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1507,(R (R (R Z5396 u22 22) u86 86) u126 126),Z1507,Z1507⟩,⟨(R (R Z2399 u106 106) u126 126),(R (R Z6649 u40 40) u104 104),(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨(R u63 Z3244 63),(R Z7656 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z714,(R Z4572 u100 100),Z714,Z714⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5656 u106 106),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u49 Z2598 49),Z7029,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,Z7761,Z3489,Z3489⟩⟩,⟨⟨Z1037,(R Z4836 u72 72),Z1037,Z1037⟩,⟨(R Z2024 u104 104),(R Z6036 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2847 127),(R Z7164 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3666⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3875,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1341,(R (R Z5337 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u76 Z2278 76),(R Z6478 u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3092,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4300 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5413 u22 22) u86 86),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨Z2496,Z6710,Z2496,Z2496⟩,⟨Z3264,(R (R Z7685 u92 92) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z734 15),Z4636,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1896,(R Z5749 u126 126),Z1896,Z1896⟩,⟨(R u49 Z2705 49),(R Z7052 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3555,Z7790,Z3555,Z3555⟩⟩,⟨⟨Z1142,(R Z4894 u72 72),Z1142,Z1142⟩,⟨Z2128,Z6118,Z2128,Z2128⟩,⟨(R u49 Z2920 49),(R (R Z7224 u82 82) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4002 u72 72),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1407,(R (R Z5360 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2343,Z6550,Z2343,Z2343⟩,⟨(R u63 Z3126 63),(R Z7577 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4372,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1655 u92 92),(R Z5514 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2527 113),(R Z6959 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),(R (R Z7714 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4692 u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1933,(R (R Z5785 u100 100) u126 126),Z1933,Z1933⟩,⟨Z2755,(R (R (R Z7111 u40 40) u92 92) u104 104),Z2755,Z2755⟩,⟨Z3594,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3594,Z3594⟩⟩,⟨⟨Z1257,(R (R Z5084 u22 22) u86 86),Z1257,Z1257⟩,⟨Z2147,Z6168,Z2147,Z2147⟩,⟨Z2971,(R Z7252 u82 82),Z2971,Z2971⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1292,Z5179,Z1292,Z1292⟩,⟨Z2217,(R (R Z6321 u40 40) u104 104),Z2217,Z2217⟩,⟨(R Z3015 u106 106),(R Z7286 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4180,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1491,(R (R (R (R Z5381 u22 22) u86 86) u100 100) u126 126),Z1491,Z1491⟩,⟨Z2367,(R (R Z6635 u40 40) u104 104),Z2367,Z2367⟩,⟨Z3198,(R Z7639 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z695,Z4492,Z695,Z695⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z5566 u106 106),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u49 Z2548 49),Z7011,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,(R (R Z7748 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4791 u22 22) u72 72) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1974 u104 104),(R Z5843 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2811 63),(R (R Z7152 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3642,Z7844,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3847,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1308,(R (R Z5325 u22 22) u86 86),Z1308,Z1308⟩,⟨Z2247,Z6442,Z2247,Z2247⟩,⟨(R u127 Z3062 127),(R Z7364 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4274 u22 22) u86 86) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1516,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6654,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7666 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z718,Z4592,Z718,Z718⟩,⟨Z1821,(R (R Z5710 u100 100) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2632 113),(R Z7038 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,Z7765,Z3496,Z3496⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z4859 u72 72) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2029,Z6062,Z2029,Z2029⟩,⟨Z2855,Z7169,Z2855,Z2855⟩,Z3677⟩⟩,⟨⟨⟨Z282,Z3879,Z282,Z282⟩,⟨Z1355,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1355,Z1355⟩,⟨Z2300,Z6496,Z2300,Z2300⟩,⟨Z3096,(R (R Z7461 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),(R (R Z4304 u22 22) u86 86),(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5417 u22 22) u86 86) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2504 u104 104),(R (R Z6894 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3268 63),(R (R Z7690 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4652 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1901,(R Z5759 u100 100),Z1901,Z1901⟩,⟨(R u49 Z2718 49),(R Z7067 u83 83),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3563,(R (R Z7799 u40 40) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u88 Z1159 88),(R (R Z4903 u72 72) u126 126),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2134 u106 106),Z6130,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2935,(R (R Z7234 u82 82) u92 92),Z2935,Z2935⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u40 40),(R Z4030 u72 72),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R (R Z1420 u12 12) u20 20),(R (R Z5364 u22 22) u86 86),(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2348,Z6568,Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4408,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5532 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6974 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,Z7718,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),(R Z4708 u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1943,(R Z5797 u106 106),Z1943,Z1943⟩,⟨Z2774,(R (R Z7121 u40 40) u104 104),Z2774,Z2774⟩,⟨Z3601,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3601,Z3601⟩⟩,⟨⟨Z1264,Z5102,Z1264,Z1264⟩,⟨Z2151,(R Z6192 u82 82),Z2151,Z2151⟩,⟨Z2978,(R Z7256 u82 82),Z2978,Z2978⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29871 ok29871)
