import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s27573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 11409391658) (lf 90117)) (node (lf 1269903) (lf 109960827043856) (lf 1269903) (lf 1269903)) (node (lf 13490512009) (lf 9298167918430513791028) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 13556768842) (lf 15772246187) (lf 15772246187))) (node (node (lf 9739988966106397196292) (lf 3441009) (lf 972888583340376132) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 1080963973643681816) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033618231379) (lf 1135030259721961556) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147507) (lf 14496399455) (lf 8121147507) (lf 8121147507))) (node (node (lf 1187857) (lf 878304192388087836) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 8265105201110486532124) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029609626) (lf 1004411577950584844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599005) (lf 891787500258377736) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642887) (lf 927843788759089210) (lf 14429642887) (lf 14429642887)) (node (lf 1126004372998078618) (lf 136353267253326) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 14966636582) (lf 1990887) (lf 1990887)) (node (lf 3260685) (lf 8560181044298291658772) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3457359) (lf 107764488110136) (lf 1597575)) (node (lf 4362346513) (lf 8043708236831480463376) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 1008908577555513402) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 1564780) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403029131) (lf 3473789) (lf 1044953874362597450) (lf 10403029131)) (node (lf 1351139264859291684) (lf 963883575726948376) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 51132995625029) (lf 747672311309844488) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 630578721870413832) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 12215148598) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 138550008840236) (lf 1499191) (lf 1499191)) (node (lf 12839492372788973043740) (lf 12819005460) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105583) (lf 972858892767887372) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 109962102210632) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 6715425585324827770924) (lf 581699) (lf 581699)) (node (lf 1908965) (lf 14966669354) (lf 1908965) (lf 1908965)) (node (lf 3375389) (lf 7305739405685070168100) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 891813888537444408) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 12482723864) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613965) (lf 1117015860944044096) (lf 1613965) (lf 1613965)) (node (lf 1974511) (lf 107764958199876) (lf 1974511) (lf 1974511))) (node (node (lf 9887652997286160605188) (lf 837759150552727568) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040452239) (lf 10469507100) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415303) (lf 891787499385962504) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712016089) (lf 8560027915313891016712) (lf 16712016089) (lf 16712016089))) (node (node (lf 1220629) (lf 1597524) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 136351522422836) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 122605479493652) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 14496661516) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164982626875818004) (lf 123158389325908) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630279) (lf 8043708252224643252268) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 891817741525762098) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 972888581192892452) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 13154222148) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 1008900880973791256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101190345) (lf 9298167929425630068808) (lf 15101190345) (lf 15101190345)) (node (lf 16846315699) (lf 118760812568650) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973575) (lf 107214866432024) (lf 1140973575) (lf 1140973575)) (node (lf 63225878437907) (lf 7600878299267658596380) (lf 63225878437907) (lf 63225878437907)) (node (lf 136354476007624) (lf 122604674187272) (lf 136354476007624) (lf 136354476007624)) (node (lf 16980599019) (lf 108860778528776) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626131) (lf 107214061338670) (lf 99516339626131) (lf 99516339626131)) (node (lf 136351858475188) (lf 688192) (lf 136351858475188) (lf 136351858475188)) (node (lf 843877) (lf 909817291058266148) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 91269397528596) (lf 3195139) (lf 3195139))) (node (node (lf 270359) (lf 1117015865977405536) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 98961684168756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 945860937456959544) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473723) (lf 7453367402570055188518) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 8560181056392919564330) (lf 155655)) (node (lf 1826967) (lf 123154966773776) (lf 1826967) (lf 1826967)) (node (lf 14564270277) (lf 981884780365217846) (lf 14564270277) (lf 14564270277)) (node (lf 68727060930605) (lf 14966997074) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79174032212100) (lf 3539313) (lf 118760410021956) (lf 79174032212100)) (node (lf 129205167038635) (lf 113254932676632) (lf 129205167038635) (lf 129205167038635)) (node (lf 63227757748243) (lf 9298240000213807661152) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896951) (lf 120953527591004) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224988445433233416) (lf 89620667334684) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1387139475112869908) (lf 9298167905236374257692) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 68725987057755) (lf 122610043158540) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 972892977360420872) (lf 1056887) (lf 1056887))) (node (node (lf 31338296188949) (lf 981886984287633466) (lf 31338296188949) (lf 31338296188949)) (node (lf 532543) (lf 16643981396) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1004413778718703654) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 1044953870738718740) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3195219) (lf 120958627840056) (lf 1335443)) (node (lf 15100813469) (lf 8265123208911926280208) (lf 15100813469) (lf 15100813469)) (node (lf 14698537163) (lf 1008916274136809536) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 891820484734795844) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3383707) (lf 8560280157574954451026) (lf 11476885643)) (node (lf 11611185293) (lf 1135020364117164056) (lf 11611185293) (lf 11611185293)) (node (lf 12544200348022960848916) (lf 801715506838388744) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1693419988264484920) (lf 7231790284410349322248) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 3422773267) (lf 524323) (lf 3422773267) (lf 3422773267)) (node (lf 65424633258023) (lf 123156980039726) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890977949) (lf 1004410478975811604) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 972867688861040652) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 1117002671837872200) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 8264952087519248678956) (lf 1630403) (lf 1630403)) (node (lf 1876133) (lf 909832139498405930) (lf 1876133) (lf 1876133)) (node (lf 3490077) (lf 107763145932836) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3178845) (lf 972892980581646392) (lf 13221568645)) (node (lf 99517413499013) (lf 688152) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695823) (lf 927851480038883400) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 909835982755938374) (lf 1990771) (lf 1990771))) (node (node (lf 11610988683) (lf 900827137522073616) (lf 11610988683) (lf 11610988683)) (node (lf 16174669997) (lf 117658213859356) (lf 16174669997) (lf 16174669997)) (node (lf 9076798002144061571222) (lf 1004413776705437704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956185273) (lf 7231889363602151653384) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46731190509587) (lf 15033172003) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558553) (lf 113261912113206) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 860285396368900132) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 7305793435686459179020) (lf 8657969249) (lf 8657969249))) (node (node (lf 86322065875085) (lf 981902379597906006) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 1135001672419541036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 118759201955890) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 118758262538276) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 127556905664586) (lf 13355786375)) (node (lf 819750800901554310) (lf 98960341893144) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16174932113) (lf 8043744299713359953998) (lf 16174932113) (lf 16174932113)) (node (lf 16980533429) (lf 1044946171204460618) (lf 16980533429) (lf 16980533429))) (node (node (lf 5301723147) (lf 117658683621400) (lf 5301723147) (lf 5301723147)) (node (lf 133602945179827) (lf 1080949679992602652) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398212635) (lf 1004392886252634124) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 120955406614536) (lf 16846315707) (lf 16846315707))) (node (node (lf 98966516703378) (lf 981883680853491747) (lf 98966516703378) (lf 98966516703378)) (node (lf 1531963) (lf 16107044928) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 118758262431780) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 107762072190996) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 702640708586242064) (lf 221199) (lf 221199)) (node (lf 57729259987013) (lf 1116991671687970868) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020816129425608) (lf 122610043519032) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408193) (lf 97867943788586) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1044928579286925354) (lf 1106053)) (node (lf 1318945) (lf 6641602564839673528336) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 927841584434233398) (lf 15638143177) (lf 15638143177)) (node (lf 13429788193594314407980) (lf 14764703807) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 109960827576454) (lf 3449251) (lf 8560199086184591867974) (lf 109960827576454)) (node (lf 8633859947400709554314) (lf 123151745286168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020455122562727954) (lf 122608834625599) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 6272523563778688778248) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 1008913529384468508) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 109962706092076) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725718605853) (lf 738671709124853780) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 1044953869933412360) (lf 1007711) (lf 1007711))) (node (node (lf 10330428896601853558792) (lf 1080966176089964602) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564859) (lf 123159932829786) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 990883183862710310) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 972868789983297572) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 7453367412465659838520) (lf 1409359877)) (node (lf 319523) (lf 85766202163224) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 1008919572671742016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 1004413780731969604) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 89620667195420) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 1008926169741606936) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003847) (lf 9127321608) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130777) (lf 8117233999950018412552) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013707411) (lf 13422362659) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 12080119860) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980386013) (lf 909832138022010900) (lf 16980386013) (lf 16980386013)) (node (lf 2023647) (lf 972870987395973132) (lf 2023647) (lf 2023647))) (node (node (lf 14698111115) (lf 1008919579315667022) (lf 14698111115) (lf 14698111115)) (node (lf 55531042054213) (lf 94563637657644) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274567) (lf 1004423674591936554) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 11006738468) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3342685) (lf 1044953873154637880) (lf 11074183301)) (node (lf 1026915284114751620) (lf 16107044888) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 9150512912042392404040) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 990900782491205702) (lf 7718199347) (lf 7718199347))) (node (node (lf 11611021453) (lf 981891930814890000) (lf 11611021453) (lf 11611021453)) (node (lf 16107552940) (lf 136349911810076) (lf 16107552940) (lf 16107552940)) (node (lf 136904298930391) (lf 118756383383560) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056315) (lf 97865662087176) (lf 2056315) (lf 2056315))) (node (node (lf 46732801155093) (lf 16107462768) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524816023605) (lf 136351656640566) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401457348640) (lf 12819136548) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050865) (lf 8560181039900245147660) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572181645) (lf 1117010368419266646) (lf 121506572181645) (lf 121506572181645)) (node (lf 118210990497927) (lf 9150593962542034059310) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605860044900) (lf 105015306715186) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 101166210285606) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 1769580) (lf 13355901063)) (node (lf 8486322024707295297670) (lf 981883680853491736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1974497) (lf 9298167932724164952142) (lf 1974497) (lf 1974497)) (node (lf 16980418741) (lf 122610043732050) (lf 16980418741) (lf 16980418741))) (node (node (lf 9731956875) (lf 123158389325848) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 8265042150715703230492) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139091) (lf 860288693293219852) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 972885280778911752) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 927848737836482614) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 13422461000) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 942115) (lf 1044940127917113380) (lf 942115) (lf 942115)) (node (lf 3350935) (lf 120956211920916) (lf 3350935) (lf 3350935))) (node (node (lf 778255) (lf 85771570872336) (lf 778255) (lf 778255)) (node (lf 1477220814650114056) (lf 8265042163909842763828) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7449976939) (lf 13153894463) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 972878685990748202) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 120958225186866) (lf 1597573)) (node (lf 6509830173) (lf 981863889644290064) (lf 6509830173) (lf 6509830173)) (node (lf 8560262138234951729288) (lf 1008906378532257846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584211023) (lf 15570108479) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3219847) (lf 1044953874094161990) (lf 5033271307)) (node (lf 24741897609229) (lf 927851479636181016) (lf 24741897609229) (lf 24741897609229)) (node (lf 981902380672499858) (lf 666607518017028104) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 7305541231908302716936) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 13087637548) (lf 10805715085) (lf 10805715085)) (node (lf 12416622757) (lf 119858310889516) (lf 12416622757) (lf 12416622757)) (node (lf 68725718556701) (lf 1004396185324437524) (lf 68725718556701) (lf 68725718556701)) (node (lf 909407) (lf 1044909887589253128) (lf 909407) (lf 909407))) (node (node (lf 1946378251) (lf 113260637044800) (lf 1946378251) (lf 1946378251)) (node (lf 1441222253865320504) (lf 138553498501216) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047258149) (lf 860285396771553322) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 972870989006585892) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 8560172056890246201400) (lf 2483134469)) (node (lf 1368227) (lf 11543085080) (lf 1368227) (lf 1368227)) (node (lf 14832722117) (lf 117653516222528) (lf 14832722117) (lf 14832722117)) (node (lf 13577380161132323242088) (lf 122610043617348) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887580933094851559428) (lf 10939924496) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 94568469331996) (lf 11745452175) (lf 11745452175)) (node (lf 12618104422856248573974) (lf 882810539452432392) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775325369) (lf 7231862342004387381256) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12013756563) (lf 13825064995) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 117659824472116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232520860) (lf 990873288258060308) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 972878683977482252) (lf 2105473) (lf 2105473))) (node (node (lf 15944730714125) (lf 119852807913507) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681115941660810297348) (lf 8043681230626878980140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 12819251250) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 882795694166409252) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3440993) (lf 108864805060676) (lf 1105927)) (node (lf 56628540203047) (lf 94562295316504) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695945) (lf 1008916274136907848) (lf 1695945) (lf 1695945)) (node (lf 1990835) (lf 108858899685446) (lf 1990835) (lf 1990835))) (node (node (lf 11611119757) (lf 1116999919636250640) (lf 11611119757) (lf 11611119757)) (node (lf 16107536528) (lf 7379508363183486566428) (lf 16107536528) (lf 16107536528)) (node (lf 123159866687688) (lf 1044940126038065160) (lf 123159866687688) (lf 123159866687688)) (node (lf 8389615675) (lf 972878683709046792) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371656237074) (lf 16913031292) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11511308765289750364184) (lf 123157785346106) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101305049) (lf 1004410480049553444) (lf 15101305049) (lf 15101305049)) (node (lf 17248952545) (lf 118756651925516) (lf 17248952545) (lf 17248952545))) (node (node (lf 990879889489084556) (lf 1117012567442522202) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007486173319) (lf 9150404814656219037748) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196226605860028488) (lf 14966784056) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3359031) (lf 111061815083046) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271623) (lf 3342701) (lf 7453376426261984362564) (lf 13745036271623)) (node (lf 58827831894059) (lf 100059853537304) (lf 58827831894059) (lf 58827831894059)) (node (lf 16174882961) (lf 1008926169741606996) (lf 16174882961) (lf 16174882961)) (node (lf 136355684057268) (lf 115455969452114) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 13892706443) (lf 10940022812) (lf 13892706443) (lf 13892706443)) (node (lf 8929043885775664726162) (lf 981870486714220572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407790235) (lf 14966423564) (lf 138003407790235) (lf 138003407790235)) (node (lf 1711438235534573660) (lf 7453376393276635529224) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 5838921751) (lf 1080971125167358006) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 136352864600136) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 122606553235492) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 972885281584218132) (lf 3293449) (lf 3293449))) (node (node (lf 1319055) (lf 98965710602256) (lf 1319055) (lf 1319055)) (node (lf 119310502125765) (lf 1008905279020630068) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 13289119814) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 108863060230186) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 7305793452179133595690) (lf 155653)) (node (lf 1564827) (lf 9664364560) (lf 1564827) (lf 1564827)) (node (lf 128107668906183) (lf 837769590544482358) (lf 128107668906183) (lf 128107668906183)) (node (lf 1126030764498567338) (lf 14966931530) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9740205138888510980100) (lf 3457393) (lf 972892981386952772) (lf 9740205138888510980100)) (node (lf 96218878664843) (lf 1116992771199516696) (lf 96218878664843) (lf 96218878664843)) (node (lf 63227757764691) (lf 8265123247394833252438) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147479) (lf 14967046252) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 89620667170844) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 8265123215508996046876) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 909832137485139980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050845) (lf 972888579313844232) (lf 17249050845) (lf 17249050845))) (node (node (lf 14429905047) (lf 102265520816186) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998013082) (lf 138552290541646) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 882796792805621798) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 972888580119150612) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3490127) (lf 108863999754296) (lf 1204363)) (node (lf 6509830161) (lf 8265069165716397735952) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 8265123232001670463546) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 884831) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 3506557) (lf 990910679370924114) (lf 11476770955)) (node (lf 11611234469) (lf 981897974504865816) (lf 11611234469) (lf 11611234469)) (node (lf 51132995624981) (lf 1004393985495842824) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440295481) (lf 6051198663690790535176) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 100067235512366) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839492374438441811996) (lf 9932890132) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105567) (lf 90169349013516) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 981894683016511560) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 810742495222071340) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 882810541734133802) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 972878685588095012) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 7748542339243313807416) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 524312) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1810573) (lf 1135030259721961536) (lf 1810573) (lf 1810573)) (node (lf 17248952553) (lf 107759388057668) (lf 17248952553) (lf 17248952553))) (node (node (lf 95117487743115) (lf 878304191582781456) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971431) (lf 109961632350236) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 1004411577682149384) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712016057) (lf 738665112927502344) (lf 16712016057) (lf 16712016057))) (node (node (lf 15944596496403) (lf 14362894422) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558581) (lf 138550545711156) (lf 35737953558581) (lf 35737953558581)) (node (lf 778319) (lf 1004393987374891044) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 120955675049996) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875817996) (lf 131954482479188) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834058006599) (lf 8265069181109560524844) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 891810589130145842) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 972892979239469092) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 14497136710) (lf 9597689991)) (node (lf 100617059360903) (lf 1080958476085461016) (lf 100617059360903) (lf 100617059360903)) (node (lf 16174932169) (lf 963883575726997582) (lf 16174932169) (lf 16174932169)) (node (lf 16309182643) (lf 122610043666506) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 10939269144) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319406406334308386) (lf 927827290380304412) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1794139) (lf 860268902083624972) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 111059801817096) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626117) (lf 963877534318641198) (lf 99516339626117) (lf 99516339626117)) (node (lf 136351858475188) (lf 14362001472) (lf 136351858475188) (lf 136351858475188)) (node (lf 876645) (lf 1004413778584485924) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 93468420816916) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 1117024662070427760) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 981883680853590068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 1004418177973239864) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506491) (lf 972885282792177702) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286727) (lf 3342663) (lf 891806191956049962) (lf 286727)) (node (lf 1564815) (lf 131951059927056) (lf 1564815) (lf 1564815)) (node (lf 15638012101) (lf 1008906378532094006) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314408036) (lf 1769663) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 900799099506311300) (lf 3252619) (lf 8560280149878373056580) (lf 900799099506311300)) (node (lf 129205167055019) (lf 5637668888) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222141603906) (lf 122606687084582) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986798647) (lf 127550597431391) (lf 7986798647) (lf 7986798647))) (node (node (lf 1224996691971784716) (lf 107212853379100) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1387139475112755220) (lf 98967589650476) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 53332555816989) (lf 990896930777956364) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 8117513223126915891208) (lf 1056879) (lf 1056879))) (node (node (lf 31337759285257) (lf 981891933633462330) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 16912449620) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 1004418176765280294) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 118757188796436) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7158066364012550996100) (lf 3227987) (lf 127555697705016) (lf 7158066364012550996100)) (node (lf 123156108116112) (lf 8855446040869469945872) (lf 123156108116112) (lf 123156108116112)) (node (lf 15772278987) (lf 1117002666804314176) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 1004411581708681284) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3506559) (lf 1044956074325377116) (lf 13624369291)) (node (lf 95119165653132) (lf 119852807913496) (lf 95119165653132) (lf 95119165653132)) (node (lf 1531274456545771540) (lf 860288693024784392) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 13872528070710259417144) (lf 7305577260705321746440) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5570453523) (lf 1335360) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 136351119769646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 891817739512496148) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 93467883945996) (lf 2056415) (lf 2056415))) (node (node (lf 12550627475) (lf 113262784577614) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 1004418177033715754) (lf 15369543845) (lf 15369543845)) (node (lf 3522845) (lf 14496858148) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3244381) (lf 8117513249515194957880) (lf 10000375941)) (node (lf 125906229502117) (lf 14362001432) (lf 125906229502117) (lf 125906229502117)) (node (lf 12322920488879339945998) (lf 7896134315027861192776) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896979) (lf 1004418178912763974) (lf 7986896979) (lf 7986896979))) (node (node (lf 95117487743109) (lf 927848735286345744) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174669969) (lf 119857237147676) (lf 16174669969) (lf 16174669969)) (node (lf 9076798002144061472918) (lf 945860934235734024) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 7305676339897124077576) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 29139004497941) (lf 15033720928) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023607) (lf 12214501430) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 1004400584444756004) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 8560172032700990390284) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572230805) (lf 1008923975214694486) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821732469624815622) (lf 8265123224305089069100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 990896933328093234) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 1044925280752042020) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 127557442535506) (lf 11208351879)) (node (lf 1035927981531652258) (lf 927840484519739416) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1843401) (lf 8265105228598277226574) (lf 1843401) (lf 1843401)) (node (lf 16980582629) (lf 111063493083210) (lf 16980582629) (lf 16980582629))) (node (node (lf 3154239495) (lf 117660831105048) (lf 3154239495) (lf 3154239495)) (node (lf 102816485367955) (lf 1134992876326354972) (lf 102816485367955) (lf 102816485367955)) (node (lf 104576584825608357357961242) (lf 1004393985764278284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 127552476479496) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966046916740) (lf 1008913530995081268) (lf 98966046916740) (lf 98966046916740)) (node (lf 32439015923739) (lf 16643981376) (lf 32439015923739) (lf 32439015923739)) (node (lf 843843) (lf 122610043355172) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 108861583835156) (lf 3293443) (lf 3293443))) (node (node (lf 778267) (lf 9663873040) (lf 778267) (lf 778267)) (node (lf 40136939708425) (lf 1135006070465888308) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465800) (lf 1044940129259290680) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440961) (lf 101166478721066) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 101167015591986) (lf 1138821)) (node (lf 2214830105) (lf 774698305040252944) (lf 2214830105) (lf 2214830105)) (node (lf 14564270217) (lf 8265069186607118663734) (lf 14564270217) (lf 14564270217)) (node (lf 13429788191944845590572) (lf 14765514844) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 109960827576452) (lf 3506553) (lf 8117513257211776352326) (lf 109960827576452)) (node (lf 8633913990596238000266) (lf 131948912050200) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020456222074355730) (lf 14967046207) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 6789032397843495747592) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187983) (lf 1080953531236483100) (lf 1187983) (lf 1187983)) (node (lf 12148170917) (lf 113261241024556) (lf 12148170917) (lf 12148170917)) (node (lf 68725987057749) (lf 1004392886789505044) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007679) (lf 118756383490056) (lf 1007679) (lf 1007679))) (node (node (lf 10330428900450345598984) (lf 1080971125435793466) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564855) (lf 131956025983066) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 1044926379995160614) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 93469494558756) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 7748515317645549535288) (lf 2483101701)) (node (lf 352291) (lf 927827290380009496) (lf 352291) (lf 352291)) (node (lf 1663173) (lf 1080977167783411776) (lf 1663173) (lf 1663173)) (node (lf 8855513644349823500462) (lf 945863680263340100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559947) (lf 1335363) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 1080987063388209176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426781003799) (lf 12818907144) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130745) (lf 8559955857719852957704) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161191059) (lf 13423108168) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 109963242962996) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 909808494965243924) (lf 15101304989) (lf 15101304989)) (node (lf 2023615) (lf 101164465455116) (lf 2023615) (lf 2023615))) (node (node (lf 14698373275) (lf 1080977173353726030) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910847266882) (lf 1008900880973955116) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047274535) (lf 105014769844266) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 7305793448880598712356) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 118759604715576) (lf 13221666949)) (node (lf 1026919682161262724) (lf 16643981336) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040714439) (lf 9298086864632337252424) (lf 16040714439) (lf 16040714439)) (node (lf 2023667) (lf 1044943978019749958) (lf 2023667) (lf 2023667))) (node (node (lf 95118293049477) (lf 1008895936393117712) (lf 95118293049477) (lf 95118293049477)) (node (lf 131953073684624) (lf 138548935098396) (lf 131953073684624) (lf 131953073684624)) (node (lf 136903762043081) (lf 122610043125768) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389615731) (lf 101164197019656) (lf 8389615731) (lf 8389615731))) (node (node (lf 46732801187861) (lf 16107724912) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119897) (lf 138550679928886) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 14966620196) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 891789699281633292) (lf 17249050849) (lf 17249050849))) (node (node (lf 720662262378037388) (lf 1008926174237950042) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007083520135) (lf 819754092523339828) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282160193960349040712) (lf 122607492759602) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506479) (lf 972878685722312742) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 127558113624156) (lf 13356032135)) (node (lf 1400875) (lf 1008905279020367896) (lf 1400875) (lf 1400875)) (node (lf 1843345) (lf 981902372551442516) (lf 1843345) (lf 1843345)) (node (lf 138555110080740) (lf 1044950575089516626) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 9731956871) (lf 131954482479128) (lf 9731956871) (lf 9731956871)) (node (lf 133603213598867) (lf 927827290783072284) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855819) (lf 1004403881369075724) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 8117450172732132589576) (lf 2072701) (lf 2072701))) (node (node (lf 1677910035) (lf 107214598209590) (lf 1677910035) (lf 1677910035)) (node (lf 11585104751532957843482) (lf 117661166649416) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106994141370981130044981282) (lf 1044925280483532836) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 127553281785876) (lf 3178761) (lf 3178761))) (node (node (lf 86441664369572614215221262) (lf 702640711002193936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857281687560) (lf 927840484922605620) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7315742795) (lf 13154902084) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 8560118005998136262698) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 127555295051826) (lf 1138823)) (node (lf 2214797329) (lf 1008885487811166224) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 102260219052090) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 15570821224) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033385995) (lf 3375485) (lf 8560280150977884684358) (lf 5033385995)) (node (lf 59926403964965) (lf 109956800512024) (lf 59926403964965) (lf 59926403964965)) (node (lf 1089988771729391762) (lf 860277697908342792) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 972854494452875272) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187981) (lf 11678277678) (lf 1187981) (lf 1187981)) (node (lf 12416622741) (lf 123156845821996) (lf 12416622741) (lf 12416622741)) (node (lf 12839492374438441861204) (lf 801722103908155412) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138689183988937637950) (lf 6051198665889813790732) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 123156241842240) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 136355548954736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 860288695306485802) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 97867541135396) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3473751) (lf 882806689282687032) (lf 4630618117)) (node (lf 1400995) (lf 11677319192) (lf 1400995) (lf 1400995)) (node (lf 13624713357) (lf 123151745450048) (lf 13624713357) (lf 13624713357)) (node (lf 1657395039200723052) (lf 990899682979577924) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887652990688889487364) (lf 13087408144) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040452267) (lf 95667980976156) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 882780300131205128) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018089) (lf 7305649318299359805448) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161240211) (lf 13825761358) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 119858847760436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1044940126843371540) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 8560117989505461846028) (lf 8658067577) (lf 8658067577))) (node (node (lf 18143888187405) (lf 119857706909780) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940565910645915652) (lf 8265042159511796252716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257863) (lf 14966734898) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 972886382169604132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3473761) (lf 115461874925636) (lf 1543577607)) (node (lf 10846928735012479320070) (lf 900814488306286616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1843407) (lf 8043744296414825070664) (lf 1843407) (lf 1843407)) (node (lf 16577880275) (lf 122608834936902) (lf 16577880275) (lf 16577880275))) (node (node (lf 6346382602072256233604) (lf 1335320) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 8264952078723155656732) (lf 1466419) (lf 1466419)) (node (lf 136354476007638) (lf 1044909887320743944) (lf 136354476007638) (lf 136354476007638)) (node (lf 8255332411) (lf 8560117987306438590472) (lf 8255332411) (lf 8255332411))) (node (node (lf 83418980840614172431630340) (lf 94563637493795) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136901614297269) (lf 131953878499386) (lf 136901614297269) (lf 136901614297269)) (node (lf 17248821465) (lf 891817740586237988) (lf 17248821465) (lf 17248821465)) (node (lf 1157563659344281824) (lf 1044912086612508684) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 990878240020267148) (lf 1080987066810892384) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044231) (lf 837768491032854580) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803303) (lf 1004410481391730744) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277113) (lf 14496874534) (lf 3277113) (lf 3277113)))) (node (node (node (lf 40133315338247) (lf 3285391) (lf 972886384317087812) (lf 40133315338247)) (node (lf 90068884478223274941366282) (lf 927841584031383576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079569) (lf 1080983764853276756) (lf 16175079569) (lf 16175079569)) (node (lf 138554707312820) (lf 120960775348316) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 11745222791) (lf 10469531676) (lf 11745222791) (lf 11745222791)) (node (lf 8929061900174174208146) (lf 1008892084881096732) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675210) (lf 882810539720867852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227553884) (lf 7748524298456525225992) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159251) (lf 1116999922186387510) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 138551887888456) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 1004400584578973734) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 8117450179329202356244) (lf 3326217) (lf 3326217))) (node (node (lf 1564833) (lf 100065222246416) (lf 1564833) (lf 1564833)) (node (lf 128106595147973) (lf 1080962874132299828) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 13288333382) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 14496907306) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 8560172049193664806954) (lf 548869)) (node (lf 1826971) (lf 117657408552976) (lf 1826971) (lf 1826971)) (node (lf 119310502125705) (lf 927841584031465526) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930667) (lf 14094426194) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9740205143286557491204) (lf 3482023) (lf 990910678431400004) (lf 9740205143286557491204)) (node (lf 129204361732267) (lf 102258876825624) (lf 129204361732267) (lf 129204361732267)) (node (lf 47834460741651) (lf 8855446081551400173658) (lf 47834460741651) (lf 47834460741651)) (node (lf 8121147447) (lf 1044956066809110620) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143082815497) (lf 927831143905607708) (lf 18143082815497) (lf 18143082815497)) (node (lf 29140480991253) (lf 9298140883638609985564) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 945860934504169484) (lf 1810525) (lf 1810525)) (node (lf 140754468946140) (lf 8117477194329896861704) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 13745439023113) (lf 107214866645050) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 15033172052) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 1004410480183771174) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 972892978165727252) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3539279) (lf 111063023042616) (lf 1335435)) (node (lf 6510092321) (lf 981863889644453904) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 927851479636181056) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 1826924) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624254603) (lf 3539325) (lf 1044953874899468370) (lf 13624254603)) (node (lf 11611234445) (lf 1008919572671741976) (lf 11611234445) (lf 11611234445)) (node (lf 46734814781461) (lf 860280996443275272) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621024313) (lf 6789068426640514777096) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (node (lf 31339772698647) (lf 11677466670) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305051) (lf 14966489108) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 7231862344203410636812) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 1008916280780783688) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 7379508371979579588652) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1004410480452206634) (lf 15638241445) (lf 15638241445)) (node (lf 3440925) (lf 8117396144929766834212) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 8117477220718175928376) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 13422362648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14832672909) (lf 1117024657037197376) (lf 14832672909) (lf 14832672909)) (node (lf 1974505) (lf 122608700719172) (lf 1974505) (lf 1974505))) (node (node (lf 95118293049483) (lf 89619861864464) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 113260167282716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 909832137216704520) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16711884985) (lf 91268592222216) (lf 16711884985) (lf 16711884985))) (node (node (lf 46730922074131) (lf 14631067738) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772813337) (lf 12214337590) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843423) (lf 860280998322323492) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 127552744914956) (lf 8658034785) (lf 8658034785))) (node (node (lf 10478164980977407000588) (lf 136352529055828) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217821735768226848834) (lf 1008900880974118956) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 909832140035276850) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 990910676283916324) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 120959567364166) (lf 10134560903)) (node (lf 127005875364007) (lf 1008901980485435416) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893181585) (lf 981897974504915022) (lf 13893181585) (lf 13893181585)) (node (lf 16980582643) (lf 990902981514461258) (lf 16980582643) (lf 16980582643))) (node (node (lf 5301739535) (lf 109964249595928) (lf 5301739535) (lf 5301739535)) (node (lf 102816619602099) (lf 85767544635420) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 1004384090159480844) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 115457848393736) (lf 16980598971) (lf 16980598971))) (node (node (lf 810733704834072708) (lf 1008913530592428078) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16644513974) (lf 14630469696) (lf 16644513974) (lf 16644513974)) (node (lf 942181) (lf 945846088077295652) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 101165002326036) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 1135039058432458864) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 1008905279020466228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 118760075100216) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 972886382303821862) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3375433) (lf 972888581595545642) (lf 155659)) (node (lf 1826959) (lf 136349106503696) (lf 1826959) (lf 1826959)) (node (lf 13490495625) (lf 1080963973643763766) (lf 13490495625) (lf 13490495625)) (node (lf 110016824881924623630630956) (lf 1769567) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 900799099506311300) (lf 3375481) (lf 1044942872938086468) (lf 900799099506311300)) (node (lf 6862972516324592599178) (lf 117653516058648) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102157552558725185994768402) (lf 1564767) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 5460866824533992112136) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971784712) (lf 981874339434151964) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101716973740181) (lf 100067101294636) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718605909) (lf 1044940126306500620) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 8560235080896750436360) (lf 1056863) (lf 1056863))) (node (node (lf 10330320810210796666888) (lf 1008908582051905594) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516151) (lf 131955757547606) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 118758396649510) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 8560280123490093989908) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3277139) (lf 12348915768) (lf 1089541)) (node (lf 1335331) (lf 9298167898639304491024) (lf 1335331) (lf 1335331)) (node (lf 14698504331) (lf 113255335444544) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 909834889686761540) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3539327) (lf 127557845221480) (lf 13624500363)) (node (lf 1433647) (lf 123151745450008) (lf 1433647) (lf 1433647)) (node (lf 1531274456545656852) (lf 828737104602660872) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1693423836756508728) (lf 7748299118475156291592) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 10134659219) (lf 548928) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 100067638165556) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 891794096455729172) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 7231889365801174908940) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 963883583041880142) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 900814488306450476) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 122610043404330) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 120957285662756) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3277149) (lf 8560235107285029503032) (lf 11074117765)) (node (lf 810742502000967812) (lf 14630469656) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12322920488879339913230) (lf 8043708267617806041160) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896947) (lf 118760544133190) (lf 7986896947) (lf 7986896947))) (node (node (lf 95118293082253) (lf 107212048072720) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174653585) (lf 123155772080156) (lf 16174653585) (lf 16174653585)) (node (lf 9076798001593970114710) (lf 1004418174752014344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136904835801273) (lf 8560054936911655288840) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 46731190542357) (lf 15033172035) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 123157516910646) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 860288694903832612) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 882782500026875916) (lf 8657838145) (lf 8657838145))) (node (node (lf 88521223348365) (lf 1008923977362178134) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 9298140892434703007788) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 990889780932476978) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391789) (lf 7231889380094826070054) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 14765719644) (lf 13355835527)) (node (lf 1035923583015338118) (lf 98961684070424) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1974473) (lf 9298122896727891165262) (lf 1974473) (lf 1974473)) (node (lf 16980582581) (lf 111057922941002) (lf 16980582581) (lf 16980582581))) (node (node (lf 5301723143) (lf 119859854393368) (lf 5301723143) (lf 5301723143)) (node (lf 133603213615283) (lf 7600959364060951412764) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357895706) (lf 860280996711710732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 9127690248) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 878304194132918326) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 67623924949035) (lf 16912449600) (lf 67623924949035) (lf 67623924949035)) (node (lf 843811) (lf 990882084351082532) (lf 843811) (lf 843811)) (node (lf 3318163) (lf 111060607123476) (lf 3318163) (lf 3318163))) (node (node (lf 188431) (lf 79169132363792) (lf 188431) (lf 188431)) (node (lf 57729259986953) (lf 7600959377255090946100) (lf 57729259986953) (lf 57729259986953)) (node (lf 1117024664621449416) (lf 1044936275599810616) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3473729) (lf 7231952432688632627242) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 972878686527619122) (lf 1204357)) (node (lf 2214830097) (lf 774698306382430224) (lf 2214830097) (lf 2214830097)) (node (lf 15638012041) (lf 9150512902146787754038) (lf 15638012041) (lf 15638012041)) (node (lf 13429788193594314358828) (lf 14764728412) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1138699) (lf 3539321) (lf 8560235114981610897478) (lf 1138699)) (node (lf 8633913991695749628042) (lf 136347495432216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 860264503768612872) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130743) (lf 76974940848136) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 1116999920441557020) (lf 9731940489) (lf 9731940489)) (node (lf 12148170901) (lf 11543412780) (lf 12148170901) (lf 12148170901)) (node (lf 53332555767837) (lf 747678908379611156) (lf 53332555767837) (lf 53332555767837)) (node (lf 974959) (lf 8560280116893024223240) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345582600) (lf 1116999922454822970) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564847) (lf 131956428636256) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 91266713640998) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 7231889378995314442276) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 972885284000137272) (lf 4630585349)) (node (lf 417827) (lf 85767544340504) (lf 417827) (lf 417827)) (node (lf 1810635) (lf 1117005965339246656) (lf 1810635) (lf 1810635)) (node (lf 1974385) (lf 1004418178778546244) (lf 1974385) (lf 1974385))) (node (node (lf 15944059559941) (lf 107212047581200) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328850567594819598) (lf 1117015860944044056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12617996332616565440534) (lf 9127583752) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 136905775456473) (lf 6272631650169745866760) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013723795) (lf 13422362691) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 113261777895476) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218653) (lf 118757188689940) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 7231952416195958210572) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 1117005970372755534) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953868501719538221060) (lf 1080958476085624876) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6912794663) (lf 122606955888682) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 972885282657959972) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 8560280143281303289912) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 16912449560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893165199) (lf 963880277192114248) (lf 13893165199) (lf 13893165199)) (node (lf 2056435) (lf 1044943972181205062) (lf 2056435) (lf 2056435))) (node (node (lf 10537246853) (lf 1008913528579162128) (lf 10537246853) (lf 10537246853)) (node (lf 131953073684624) (lf 8043555121041219354652) (lf 131953073684624) (lf 131953073684624)) (node (lf 136904298930377) (lf 990896930509520904) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389615723) (lf 7231952413996934955016) (lf 8389615723) (lf 8389615723))) (node (node (lf 83417800140907063963435012) (lf 16644595832) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 12482773050) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 882810541331480612) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018097) (lf 990910674673303564) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117288054694580748428) (lf 1008926176385433690) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023109831) (lf 8264961099116549947444) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004680) (lf 12819300408) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3162419) (lf 828753598149492774) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 14764834908) (lf 7305658333200028598407)) (node (lf 32438747504683) (lf 1080962874132037656) (lf 32438747504683) (lf 32438747504683)) (node (lf 1974417) (lf 1008923970718318676) (lf 1974417) (lf 1974417)) (node (lf 1135043461781422260) (lf 1044950569250971730) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 11745239183) (lf 136352529055768) (lf 11745239183) (lf 11745239183)) (node (lf 6863008549520194945170) (lf 7896134290838605381660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410684874907) (lf 12818939916) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889492573) (lf 8560172030501967134728) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3691192343) (lf 981891933365026870) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 123158724870216) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 105014367191076) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 9932996628) (lf 3211529) (lf 3211529))) (node (node (lf 1319067) (lf 702640712344371216) (lf 1319067) (lf 1319067)) (node (lf 1477237857281671176) (lf 7896134304032744914996) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7315742763) (lf 13154115652) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 828755797172748330) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 11946262578) (lf 1204359)) (node (lf 4362346521) (lf 1134986279256588304) (lf 4362346521) (lf 4362346521)) (node (lf 50033081278475) (lf 981886979388473402) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927727) (lf 15571083368) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033517067) (lf 3391869) (lf 1044943972449714246) (lf 5033517067)) (node (lf 59926403964941) (lf 1008916274136809496) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 738665112055087112) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 8117197971152999383048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187977) (lf 13087653934) (lf 1187977) (lf 1187977)) (node (lf 12148056213) (lf 131952938975276) (lf 12148056213) (lf 12148056213)) (node (lf 12839366271999406669852) (lf 860288693830090772) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105595) (lf 81373255860236) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 131952334995520) (lf 6107144219) (lf 6107144219)) (node (lf 1441222253865320480) (lf 138554572243056) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693605) (lf 11409023018) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 101166076067876) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 972886383511781432) (lf 2483200005)) (node (lf 1466531) (lf 12080021528) (lf 1466531) (lf 1466531)) (node (lf 14832722061) (lf 131948912214080) (lf 14832722061) (lf 14832722061)) (node (lf 1657395039200723048) (lf 990899676537126980) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887652997286160605194) (lf 878297594512916496) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11745419407) (lf 98966515908636) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415315) (lf 1004410478170505224) (lf 135804250415315) (lf 135804250415315)) (node (lf 17249018073) (lf 972867688592605192) (lf 17249018073) (lf 17249018073))) (node (node (lf 14161436819) (lf 13825065027) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 123157382692916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 1044916484390510612) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 828739304498331660) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 119859854393428) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369543813) (lf 9150485875051465343020) (lf 15369543813) (lf 15369543813)) (node (lf 15638257831) (lf 882810542271004722) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 8560181053094384680996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 14497120324) (lf 2617319431)) (node (lf 10847144912193109418018) (lf 927836086473162776) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1974479) (lf 8265123239698251857992) (lf 1974479) (lf 1974479)) (node (lf 16577880243) (lf 945866985240674378) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 1597464) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 8855247889082935050268) (lf 32439284441139) (lf 32439284441139)) (node (lf 136354006221000) (lf 105012488142856) (lf 136354006221000) (lf 136354006221000)) (node (lf 8255135803) (lf 828737105475076104) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371454885892) (lf 1080958479508570156) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416630964) (lf 13422362688) (lf 12416630964) (lf 12416630964)) (node (lf 15101272225) (lf 891802892548751396) (lf 15101272225) (lf 15101272225)) (node (lf 3162371) (lf 90169885884436) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489035404) (lf 1080987068958376032) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8486466157489772093634) (lf 900818886352961588) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 1004411580903374904) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 127554489745446) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3375473) (lf 8560181070686570725444) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 963870381587218456) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1080987069697294480) (lf 1135026961187029076) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 138555109966004) (lf 122610312216668) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 13892968591) (lf 13087506460) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 1080949679992766492) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 1004410478438940684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1711436586065690716) (lf 972886380290555912) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 14429642899) (lf 102265520652346) (lf 14429642899) (lf 14429642899)) (node (lf 855786745484361882) (lf 13825114190) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876131) (lf 1004403883113906214) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 8560172037099036901396) (lf 3178765) (lf 3178765))) (node (node (lf 1826977) (lf 102264245534736) (lf 1826977) (lf 1826977)) (node (lf 14564270279) (lf 8043744285419708792884) (lf 14564270279) (lf 14564270279)) (node (lf 16846250187) (lf 14966898758) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 120957688315946) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 882798992701292586) (lf 90119)) (node (lf 1237135) (lf 119856431841296) (lf 1237135) (lf 1237135)) (node (lf 128106595147913) (lf 100061195796534) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930661) (lf 14093639762) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 110510650499207) (lf 3506545) (lf 1044953873959944260) (lf 110510650499207)) (node (lf 102815948431499) (lf 109955995140120) (lf 102815948431499) (lf 102815948431499)) (node (lf 63228026200147) (lf 9298167939321234718810) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986896983) (lf 120959097733212) (lf 7986896983) (lf 7986896983))) (node (node (lf 10035172900632860393480) (lf 927848736091652124) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638464533) (lf 8855446047466539712540) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555817045) (lf 118760074739724) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 8560199052099731406856) (lf 1056891) (lf 1056891))) (node (node (lf 31337759301653) (lf 963877535123947578) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 16107044948) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1004411579695415334) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 990910675210174484) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3162451) (lf 14497022008) (lf 1597579)) (node (lf 10805813393) (lf 1008885487811330064) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 109956800512064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 891820491177246788) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 3359103) (lf 118761349546066) (lf 11476787339)) (node (lf 95119232770189) (lf 1117005965339246616) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132995510293) (lf 860285394489851912) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756623416) (lf 81372987424776) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 5570207763) (lf 13087752250) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 113261375242286) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218715) (lf 882786897200971796) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 7305649320498383061004) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 1080973874818842696) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 810742496564248620) (lf 1614019) (lf 1614019)) (node (lf 1876165) (lf 891817740988891178) (lf 1876165) (lf 1876165)) (node (lf 3473693) (lf 828752498637864996) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 8560199078488010473528) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 13825064984) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 120959836651660) (lf 1135039055815114816) (lf 120959836651660) (lf 120959836651660)) (node (lf 2105585) (lf 909835989198389318) (lf 2105585) (lf 2105585))) (node (node (lf 10537246859) (lf 900809545336029200) (lf 10537246859) (lf 10537246859)) (node (lf 11745468561) (lf 10469670940) (lf 11745468561) (lf 11745468561)) (node (lf 8191327264458147414166) (lf 909801897895477256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 93467615510536) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 29139004465171) (lf 14631329882) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136309) (lf 109963377180726) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827035) (lf 1004396186398179364) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 9396125708) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478164982626875768844) (lf 138551552344148) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 98530627489893313900199942) (lf 1080958476085788716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 1004418177570586674) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 1044953871812460580) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 127556637229126) (lf 11208302727)) (node (lf 127005875298439) (lf 819754091852234776) (lf 127005875298439) (lf 127005875298439)) (node (lf 16175079631) (lf 1008919572671791182) (lf 16175079631) (lf 16175079631)) (node (lf 16712097973) (lf 990902975072010314) (lf 16712097973) (lf 16712097973))) (node (node (lf 3154239499) (lf 113262784528408) (lf 3154239499) (lf 3154239499)) (node (lf 100617462112403) (lf 1008892084880932892) (lf 100617462112403) (lf 100617462112403)) (node (lf 67626206978123) (lf 860277698176778252) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 14496628744) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 1116999921649516590) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644513972) (lf 15033172032) (lf 16644513972) (lf 16644513972)) (node (lf 876647) (lf 1004418176631062564) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 8117396136133673811988) (lf 3260675) (lf 3260675))) (node (node (lf 221207) (lf 1135043458626453624) (lf 221207) (lf 221207)) (node (lf 1646665) (lf 1080962874132135988) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 118759604609080) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375425) (lf 118758396756006) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 118758665191466) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 138548129792016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119310502109321) (lf 1116992771199598646) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429734148749317144620) (lf 1827032) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 109960357789828) (lf 3424633) (lf 972888583474593862) (lf 109960357789828)) (node (lf 8633913991695816810658) (lf 119852807749656) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438002440724053245970) (lf 107764958093380) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 6051162634893771505672) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224996691971768328) (lf 1008895937198424092) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12416622771) (lf 11543248940) (lf 12416622771) (lf 12416622771)) (node (lf 51133398294557) (lf 105012756578316) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 990910674404868104) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345598996) (lf 1008913531397734458) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516143) (lf 138552827412566) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 122610043371558) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 91270471270436) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3293523) (lf 7305793459875714990136) (lf 872488965)) (node (lf 303139) (lf 10469212184) (lf 303139) (lf 303139)) (node (lf 129207314800843) (lf 963883575726948416) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 909834883244310596) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 89619861889040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 138546787287064) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 1004403881100640264) (lf 1761367) (lf 1761367)) (node (lf 16712130793) (lf 972858892499451912) (lf 16712130793) (lf 16712130793))) (node (node (lf 10403094675) (lf 1597504) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 102266661453876) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 1004411578487455764) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 7305676342096147333132) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 981897981551394894) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 927836086473326636) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 990885382885965866) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 127554355527716) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3293533) (lf 990910677626093624) (lf 13221601413)) (node (lf 1026919682631049378) (lf 15033171992) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893198023) (lf 8265069196502723313736) (lf 13893198023) (lf 13893198023)) (node (lf 8255332435) (lf 122610043633734) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537279629) (lf 963877532305375248) (lf 10537279629) (lf 10537279629)) (node (lf 11678351504) (lf 131951865233436) (lf 11678351504) (lf 11678351504)) (node (lf 123709622509769) (lf 118760074706952) (lf 123709622509769) (lf 123709622509769)) (node (lf 9445854497302006923448) (lf 765686710691774472) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 46730922074117) (lf 15033983072) (lf 46730922074117) (lf 46730922074117)) (node (lf 35737953542169) (lf 131953610063926) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337444088922204) (lf 1004403882979688484) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17249050873) (lf 972886380558991372) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506840682645) (lf 1080981571400237142) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007486189767) (lf 9298167914032467279916) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807751488355205487820872) (lf 1044932977064927282) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3359023) (lf 97867675353126) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 15571026024) (lf 11208417415)) (node (lf 1035927981061849222) (lf 963869282075574296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646737) (lf 8265123242996786741326) (lf 1646737) (lf 1646737)) (node (lf 16711983285) (lf 118761349439570) (lf 16711983285) (lf 16711983285))) (node (node (lf 5301985295) (lf 123156241842200) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 900805693018800156) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 860285394758287372) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 7748515291257270468616) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966516703364) (lf 900827140072210486) (lf 98966516703364) (lf 98966516703364)) (node (lf 67623924883483) (lf 113263120072776) (lf 67623924883483) (lf 67623924883483)) (node (lf 942187) (lf 1004423674189283364) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 14496727060) (lf 3326211) (lf 3326211))) (node (node (lf 778263) (lf 1008885487810838544) (lf 778263) (lf 778263)) (node (lf 57729259970569) (lf 900818887158333492) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 105015709368376) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 7305739408983605051434) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 14496972850) (lf 1335429)) (node (lf 4362346525) (lf 8264961079325340647440) (lf 4362346525) (lf 4362346525)) (node (lf 128107668906121) (lf 9298086854736732602422) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 14967079004) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 3187075) (lf 990910678565617734) (lf 2885787659)) (node (lf 1417261) (lf 138546787123224) (lf 1417261) (lf 1417261)) (node (lf 1089990970954113218) (lf 860268901815189512) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 7231754255613330292744) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940489) (lf 11544059948) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 117659287601196) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725987057693) (lf 1004393986301149204) (lf 68725987057693) (lf 68725987057693)) (node (lf 974943) (lf 990866692060708872) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 109962102112320) (lf 1269787) (lf 1269787)) (node (lf 1441187619047669792) (lf 136354475212896) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047258181) (lf 122606687453222) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 7305676355290286866468) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 8117450199120411656248) (lf 1409392645)) (node (lf 1351843) (lf 1008892084880637976) (lf 1351843) (lf 1351843)) (node (lf 1663117) (lf 1135020364117164096) (lf 1663117) (lf 1663117)) (node (lf 70926084186217) (lf 118760409915460) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 24740957921293) (lf 734172510832263184) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745452199) (lf 1135030259721961496) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672278) (lf 14966390792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775456441) (lf 90169080578056) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161207443) (lf 13423370312) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 12080283700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353181) (lf 122610043224084) (lf 16980353181) (lf 16980353181)) (node (lf 9445859000902036996286) (lf 7305739392490930634764) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 117660831105108) (lf 1286173) (lf 1286173)) (node (lf 11953940559313576148996) (lf 1135001672419377196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 860288695843356722) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 8560172045895129923620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 1044936275868319800) (lf 7231862348606289805445)) (node (lf 1368103) (lf 810742494416699416) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 981894675970031688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990867) (lf 108864469827654) (lf 1990867) (lf 1990867))) (node (node (lf 11610988677) (lf 1080971122617221136) (lf 11610988677) (lf 11610988677)) (node (lf 16107552912) (lf 810733699129049116) (lf 16107552912) (lf 16107552912)) (node (lf 1117015867454570696) (lf 990866691188293640) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389615707) (lf 7305739390291907379208) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980732527781374738436) (lf 16912769148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11511056563710617616408) (lf 109963645616186) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1585337444088922144) (lf 882795693293994020) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018081) (lf 1044953870201847820) (lf 17249018081) (lf 17249018081))) (node (node (lf 990879889489084564) (lf 1080983770423492698) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118211393151111) (lf 8855256909476329340980) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044872) (lf 12348809272) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3424565) (lf 107763280150566) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3309933) (lf 15570141288) (lf 1122313)) (node (lf 32438747488267) (lf 1116991671687872536) (lf 32438747488267) (lf 32438747488267)) (node (lf 16175079625) (lf 1135024762163740756) (lf 16175079625) (lf 16175079625)) (node (lf 138555110080692) (lf 115461539594322) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 11745222795) (lf 10469269532) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273753084066) (lf 8265069172313467502620) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003407855771) (lf 9396019212) (lf 138003407855771) (lf 138003407855771)) (node (lf 1711438235534573676) (lf 882780301003620360) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 5838675991) (lf 1008913531129298998) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 131954818023496) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 90167202013220) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 7305793440084505690132) (lf 3260681) (lf 3260681))) (node (node (lf 1319063) (lf 94567664025616) (lf 1319063) (lf 1319063)) (node (lf 13490512069) (lf 8265069185507607035956) (lf 13490512069) (lf 13490512069)) (node (lf 7181262891) (lf 14966882372) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 107763548586026) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 972885283597484082) (lf 1335431)) (node (lf 6509830169) (lf 7896134284241535614992) (lf 6509830169) (lf 6509830169)) (node (lf 12175328519692063694914) (lf 8265069188806141919290) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 884799) (lf 7449731119) (lf 7449731119))) (node (node (lf 9597722763) (lf 3416479) (lf 990910678834053194) (lf 9597722763)) (node (lf 59926403915789) (lf 113255335444504) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056095482002) (lf 1004392885984198664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 8559919828922833928200) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319057) (lf 13087703092) (lf 1319057) (lf 1319057)) (node (lf 828761849185206420) (lf 136350985551916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 12839492374438441861148) (lf 9932627988) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105591) (lf 7231790286609372577804) (lf 2105591) (lf 2105591))) (node (node (lf 6107127827) (lf 927851487487967304) (lf 6107127827) (lf 6107127827)) (node (lf 565315) (lf 138555109113976) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 12819185706) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 7231952429390097743908) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 8560181064089500958776) (lf 4630683653)) (node (lf 1351717) (lf 12214255640) (lf 1351717) (lf 1351717)) (node (lf 1810629) (lf 138546787287104) (lf 1810629) (lf 1810629)) (node (lf 16175194345) (lf 1044942872669577284) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887652997285959254020) (lf 878301992559493136) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16040452263) (lf 100066027552796) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 891817738707189768) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018041) (lf 8117306057544056471560) (lf 17249018041) (lf 17249018041))) (node (node (lf 7748434236364146507923) (lf 13826023502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 131953475846196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 81371108990996) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 107761535320076) (lf 8658067553) (lf 8658067553))) (node (node (lf 10477894764999764770828) (lf 123156241842260) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026930679425286276) (lf 9298059827641410191404) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 882803389875388466) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 891802893421166628) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 127556503011396) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 94563637493784) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695889) (lf 8855446071655795523656) (lf 1695889) (lf 1695889)) (node (lf 16846315731) (lf 945866978798223434) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973579) (lf 107214597963800) (lf 1140973579) (lf 1140973579)) (node (lf 63225878470707) (lf 819740898383806492) (lf 63225878470707) (lf 63225878470707)) (node (lf 1117015867454570696) (lf 74774039224328) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16980599027) (lf 107761266884616) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980840616371656237060) (lf 878301994572759086) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 136351858475188) (lf 13825065024) (lf 136351858475188) (lf 136351858475188)) (node (lf 9445746397716005191840) (lf 1004411579561197604) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3187075) (lf 972867689397911572) (lf 3187075) (lf 3187075))) (node (node (lf 270363) (lf 1117015863829921888) (lf 270363) (lf 270363)) (node (lf 7896134315035445444742) (lf 927840484519837748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 909828286174543928) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391803) (lf 11140956198) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 891820485607211076) (lf 40133852274697)) (node (lf 90068884532267569981440010) (lf 1008906378532012056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 1080987063388209236) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 127557845188703) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 837759151358033948) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 1134992876326518812) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 891817738975625228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711438235534458972) (lf 8117459179931387346952) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 12282159239) (lf 900827140340645946) (lf 12282159239) (lf 12282159239)) (node (lf 1126004372998078634) (lf 123159127523406) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925351) (lf 12819152934) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 8117459186528457113620) (lf 3244301) (lf 3244301))) (node (node (lf 1269911) (lf 9664200720) (lf 1269911) (lf 1269911)) (node (lf 15638012103) (lf 8855446060660679245876) (lf 15638012103) (lf 15638012103)) (node (lf 16846250155) (lf 13557555274) (lf 16846250155) (lf 16846250155)) (node (lf 3342661) (lf 127554758180906) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p27573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13362a484cc8997152426544c98a92132219bc393066d0cee1c9833a85fb08f417e42f7847a0bda17dc23d05f50a5611d829487cb0ea41f243e187520f821eec3a907b90f7e1d483de893b0eb424e44c58a921312263c549098d157e2a2855e8a07151c28144ff8a8e13fa27ec54709f914062a38500a38b0ea48e25177875a45da8b1c23b22c544fe2d4913ea2a708dc8a950eb8a9243aa88ec23d223943e61c990f8a3ab063c8e9c8590f3322443cc51d1807e0ee28e7c15d229e0ee241ec85f10794736140837ca397069c0e951c984d209ac008857504a5471e15c80a70521471603985c707c9470e11e86e50dbe0bf207bc0fb01ee00aa1dcc39f0771470600c857b04a146fe2c1802104d946f629e874d0aa546de3a68515029a468c89991b6a3772d745228349168d126e1d6849aa37314548d751b7842e46d60cd81c0a3671d142a091ad0902210442188a9113e215441b855303c212da8d8c21910c207043d5c7f30f5546be112918ea35b068436e848109d5155e372837e877f14f42ab404980920efa8d5c5490a8a135a8d4c5bd0bd13e268438f89094e42aa8d3c6230c4216428d2c859111f224444751a38a7a086428a8552a3434684521834b147d46861aa834d1689467e46e919d86aa24ba8cdc0cd03b546662de85e4a32f3a9c74a81bd1dd146560338045011145362d5914ca3270e7c01f815b229e0ee224dc6630935461e8c38a52893704f424d51918832113c1f2518f8a7a1d342a9912b07394636025918b854a024a1c0c3910701462602380670111461e5b5834916a14616099849ca30700640108088a30301140b3917f803a02228bec5490a8a136a8bdc7210e0945e6033826ea2ef151c2a48496a2eb17142e08736a2e712947785171875a04cc24d516f8dca0e02890c751224145b61d6849a8ef3214c3bc516b847216f41355169844e14dc8b2438387220e0a8b3c3910dca0e0a8b2c1a703b1458e30080ad0525095611b85a9062609528b0c5970ba94556317862b0b210ed61cf83b4a13308cc04b827c9e43106422983e497b32f6484383ed20f52fa614e915497b30fbc1f5909894ef3ce40c58f2094cf0fbc2cb83b888a311442184347868e299c53b8bd306aa2f6253bc349069a2fa2533c34714ee299c1a58a68a2bf1c9c38e86cea2bb1cf437c515b8076455a8acc233013a09f28abc59b077545562cd85f5073e08cc04b803b04fa1f241dd47fd90a61ff28a9c5ab00aa094a3c9c8530f25190e321863f0e6d0936026824ca2a3013412a514f8ffe1e563f28794a29b0154128514b8afe16043784a838b8e2a0a8a4c72d0e521c9c132833f040e0b128a3c61b071e038c159487f913a227c43f51458e820e6a2aac53d0e92155289fc237063a44fa8a1d1310e9e1cda364c3a90a9615241f246b78d6e1b2439b5141813a09ea3eac8970fa90c5e11b8317227f0144129513d827a127a195c38d065544ee3ba87f6a15f0e248575139806a0eda89bc3a900da03f41f242f1805642d4178833aa26b1f9c3e7c8a90f9d44ce42b87a3913e1e8a86ac63d21aa2072898c6e10dbe1642136c23904d92a0e11c8a82a25f1b8c2978704a25b186c31e512b8fde217642f885ca2531694893c2a9224b013412851238dba06841b851218c421cda88fc54707221bbc39b511d8cc604f417c41dd8ca61644348867883b7076c0fa81dca21b15cc8868612a237166412251198486445e04188998f721dd644c8774a22b1b9439b511390ea1eea888c75f0fe9443e2bd857508020f82886c873112e218a885c22f00720a7c12351098be6183a883c5f5053a183a882c11d0111440e08b8088a203036c0e481cd041d43fe1db861321eb1fe443ac88b10e91f2687a87c8a1fb0a6c121476d8ffa1db43df8242a1f7010c87750f98d3e060c19d50f7823a0232408c81121eb225c3fa50f38036004c04650f19022225c3db50ef822e022a876c6610dde0bea875c69f03061322874c21903e6154c3d688a910a9439e086889d113e1e22872c7bd0f2321ec3c850e39022225c3be50e18d5e1aec39b50df8d56224e3ce885f1125437637184fe82df1694127416982de00540b440938146036a048c0930022024230ac6b50d8e1cda308c6150ac6184286dc5f30c25436605182b7052105960b2802310da046406d486d825e04b410747c38baa21b43e150b38a9618c422b47c7847a0c5485947718ee21f1a404c8531011435e38d863d114e4356454887c9003225c408475f8ebe2002869c13102d521b644b886a905b225c3e447698ed220b23b1c76310d94346011816690071d8c40150cf846e0c5c12650cd8b4a0942865c3a7077d1f2e40c87caa193184c863c811112e21ca862c73d0c79430e32285e6a18308dc12650bf826205b240cc76d1031094611b8250a17b225c3e150bb846e095285cc85b0f1b22143c650b782fa060401550b582fe05ec0154c0f8dc606a427f4a9581c60432541c07304dd0e761c4839c8cfb029c15c82948cef19f42bc8676868f2a0c54a8353068e29e254aca83181e0d1454a4a8386a20d0c1a78a82a09340d42509048a16704c432c82f8a16307dc0ff81d89e3707e410081d89dfb0fa41f78efc848708bc1214ea3809605b2746d0b11d1a00bc0198f1a9d1b42c475180391d1942c60188037007a3a3a857c2250735) (q (ReplayFast.packedGroup 6 0x1eb63cc87aca5531eac37c52a78096036a2b9c7630ae51ece226844b0b621ecc21252a581764a8e3c287fea543175494fc7630fed4a76376828907054a6e0229139a272022294cc7990fd60e6a902c6e3240949ce10c814d24e6468a94bc1a90a52076294ac5770b0e19e2949c5a9049d4a46860824f002615dc148527f850e49fa947c83910b14a362d08678a517210c42b5289873a070c943c7a90fdd4a16072810aa50718d416b5281a45e0ee293fc2ef005549f61409166a4f7068c0d2802aa4f305d40c952778cae45c23d8c78d0f6149d60d39166a4e7474c0ca52718e3e1c9c382526f8f0a21e2936c0d903b645940ec8705034a1b8489f926b852a0aaa934c75324cf1b9438252658e82485a931c13302d5498634b8736a4bf187c225465d8cba1cda159c61f056549762ea925b8ec61ee240cc7ef10ba0efa3d9c8190f65496601d80bea4af17fc14a52558dc6149c38252538eba1edc12343f390b2203c1f9525181c6042a927c72f0589493639f91d6a4971b943a992498a621c12923c19b0db20dca922c5a72195490e3a09241873a1bec91fc8690fd148f641c84b8a47701fc08652398dc606a49025237828206328f0d1e10c7548d6111807f24670efc8e98192a4631e643c5522f8f821ffa916c07f021e42e685c83bea4571f3c3c3522987361e740c95227a16a0cf2912c0ef0899488e10b8517231d488637785028187032c061802aa43f0f0c34681790971487642b88690df147be30c91eea437039422683ed0c7948660719217873a47dc08547ab8f562292798cf31053e403a90ac1a109d9484e2de826ca4231d041ce520f83521402906c6190895482e2e383e2a413067428892078dae13b2902c4290a01480e2ce829f221648068898612a267086489951f1a3e2112a8ffc1b30dde14028fec14d0381211e39784ca8f3f06343cf8846a3f7085c8fcc74b073947de3c787eea3eb1d341ce51f3808e094a8f8c41b088d44ce2aa9133038547be072844aa3db1e3408651eb8e9218648f0863ca3d316842f451e790f618f28f2c6e30a0122263f88888a3c71d743fa51e1a3ba0efa3cec79d0fdd477e1e183f289d7120427551dd90ba221a8e6c81d0f0d46ce08e8090a35b1da43fd519f8dae13aa8c8c87f0df5461e4348856a2af15548a2d0b9021945062d28252a273018c032820ea24307cc433511b8036022288cc0e50219440639f851723ad43fe09e866305f50ede2ca83b682cb012c0b250e98096440286cc3ab232111461d5845085e30e4c1784a958a7a43a2533c39f21fd255634191b2915b00cc88c45538e8a154a455c391239922a629f91ac914f00d4533489f8dc2448244ed19f12a9225e8d0918691230e248a2488b873e455a442c39f2271220e2fb914090bf08bc88d485384764362159c38f056509f6119827c84ff08cc13f427b846609ea213c3a3084d21161108a94878b0e841e243cb87420f2a130c23104c10976118825c84bf08c412f425b8462096a15ac38f0569108e1d18422848b08bc1224241845e0902123c22f048d0b8e11a82e287370e241cd439987120e621cbc389072d1fce1cf83b687670e7c1d943bb873e0eea247c3a5091d0f1e1d083c687930e841e443cd87420f32245c3a50915124e1d28492891b0e9424644ed8a7e13b2225c54308951ebe3f987ae8fe31fcc3f8479f8fe61e7a0f9c85f03e51ea642f87a89047217c41147e590be21123c7c85f0f1d1e7642f879c801f1f9400747c18fca1f023c2c7e50f091dee3f2877a8ed7214c3b5484f90a6213a3c1c8530f0520be429882e90f722144414821910a20823e8c8850fa120ce44888328faf22443eb4839912220e2407c891101d21a644f889c9087227c4214831913e20c23efc89f0fbd1f3644f87cc90cb22a4432476f91521dba420c8a9108120d64548834903b22a440e47dd91521f723ecc8a90fb1213643d884c8fb721ec3ed484b9116212a40ac88b10291dfe445877e90c7225c431475d912e1d72413c897104d1c6e456871a90cf22ac38d4865914e1c6a2b9c8650ae5218e43185728f6b21a42b947b390ce15ca0f9c7b303e51ec63d881f28f5f1ed40f947ad8f5e07ca3b7c7ad03e5003e3b7800e8ed71dac00747678ece003a3b2c765001d1d863b0800e8ebb1d7400751db8db21be28ecc44f08610dc61c5837086e70e2c1b944eb8a7e13aa25bc541096d12d62a084b48973150425c444d8a861132210c3a3084110961d18424883f0e8c20f4491874a12428ebc53d0aa5153e29e854e8aa314f42a851c78476471a8dec2252379155e1c8855680930e9c02450dd8a8e43728bdc72922f545e611c9178a2df0e448b75169819e45a28c2c3ad2309454611b9150849b08dc126455584461552857c74d215d45662fb9158a27b198c89e510b8b3a442a887c069221d43b611e90eca2470e2c891416f846e05ba607c52f181d433e02890ce858b0e541624253846e094a127c237049d115e2a58456851b08ec146429184760a42147c23b051d13ee2a384fa88630eac218433987260ce219ec39306790cfe1c9833e892f0eb424b438587220e121bfc39106fd0df61c8837c84df08e4137426b847209aa138c23904e10a4e11d82928cfb08ec33e42f5847a0bd217cc23d05f1127e1d6849e89330eb424c4269847209a21f1c3a907c5) (ReplayFast.packedGroup 6 0x4d5c6b893591ab6355495a8c9b07da110467380971b7a352411a83a10b5a35d42ca85f5053a0b8431a846d0c1e4e7c9c442e1846a0e5416b939b08de1df41709388a6ab4d541c883951afe0e4c135857f04d2006c14a8d9ea6ab35fc95a935926aa4c349d093a399720fb471353a19afe0f9c1ca839304d615d413493998022432a9aac2331afe4d5414b8395072609ac2d6826900b236f49ac930d26ca4e6431a846d1b724e247108df919ea16542fa83a1012e183c9cfc2e110e54e666bf8dbd072a0b5c080846f271236e411983951afe0e4c13585ad04d201649ac8e211bf233d42ca85f50742025c9ba877d05c31d741708862a7130e445ab53659afe0aa49aa530da6ae386a6cdd3571c3635fc95a935907220e4c1ca8597197e1fcc3ff878504d209ac02c801b0aea15fc2d68295261a4d5489382971b3618d416b81011b3e4dd464a93991afe4d541ca839304d615d489387f30ffe1e1414b863505ae04049ba8cf1271235fa6cdcd7f072a0e4c134839104d615fc00d82950b5a01642cb9359256a32fc3f99365194a4e649c48d9aa6cb0e546bf839304d616b49ac92b5197e165c3f987f70ec6173c35093651afe0e541c9826b0aea449c9cf8d21062e37529cfc2331afe0e541c9826900b236f43f987ff073e36e4092800f012e33c49cec39306c94c361c883951afe0e4c135857f04d2006c14a85ad0b2e4d6495a8cbf0fe61fdc3b187ff0f0a35149cd86350b9e1a84986539b872a0b4416b8297020203449ba8ce6a7331fdc3b187ff0ef60e4c9c5808522c20d545a24e53a6ae35fc9ac83ef07d6394a9cbc65722d94e56122922f0fe54e4e020803519354e4636085e2a71f0e441c9865905f94e3689d83b8a6d3025c04c8da326d238b28d0d1a122c14e2e01a87ff0fee1dec3b18085069a45823e4c7c90fe54d961c991a0a6ab0e4c1ca9354997f0fa41f78cbea17716a418e90baa6ab4d941c9839504d20044128428f87220e4c1ca828f26aa0a329c4c23907260e5418c91c8a70f4ad46bf538582561d729c1c391072604c417e5381808a4dfe209808aa6fb05dc96b88939126063a986c393112e0d946a64b2da61a2cb287ec04121fa09129bdc05f01094c0e01e818b260519d62c38674a6f3004400e816aa6274ad465952818f7e1ee43bc876301064c4c2e945d1a4b6174287ec7b90ec64c826e0d281048936f61c88393072a09a400e82fd0b0209aa6ccc05f03160212653d35907260e546de8dc11a92374413493790afe01041c883950036019c14a8ca71b324dbc87e537987260e54135537787220e4c1ca82f705ea160400e8270a6eb025c05d5373a56a32e29b8d2b519494dbe1f687bf26db1ff4442536b806616c41f6805f072a1ffc3fb877b0f821d8c04182430ba6040414b863505a94da61c8839526cf18040568294a6cb15d413545738ae617529b1c5f510c54d5e9ab8d7ea6c317dc2114d2b99fe34ac0de8e50a4bb166492e885ea6bf2264121535d8a8603bc0f9535b90061d82417c82f0f7d4d661c983950b8e01cc138535787260e548b553558afe006c13852d181324b4405f53538b42430a9a8c0990f7e1e0c05f534f8cda13829a6c5b107894d2e04e85f708494d2604c80bea68f12ec9a2c55909b101262d3840d00914d0e03490eea683195c339533f87220e4c99ec13d0cc60bf299dc55909c1183643a860ca6734ca405d5337872a4c4299ac87d0c794cce2d48250a6630e441ca9324a65f0aa48a8532d812e02fa995c2a321754ca63bf87baa64f0744751532581460a32991c3ed0b62017c1e550e5807a056c8728244a6430fa42d89160a63f12ec8b8531d8b4e103c024531b808a169c20790caa63314dc382531787220e4c17b82f50af24c5600a8252a627040494153118c8a0b5a987c65723094c3651e834916614c2e1c9835ca613011c983c5a904a54c1632c82f6a56b0e4c1ca806704d1485e1c586d910c919863a58221242d1976330865c8df71b6437d525f81de497a41dc22301ca4ad41df4821819e089c0ec470b81ca20ec41a882110aa113438592eea607021444c8244a603087c0c7879910b20efa97fc1b30dde13fa956c73f255903c607880f300554bf63ab92f2a3ef47dc1cd52fb83364be636c8370a5ef1a7419f52f58e7e14248eb52f38452157a083c21510aa216c3b7878d0372041a978c22325094bbe11183bea5db09d492352eb82ee1a0c25b52e98f821ed2973ca550c122942972c51717154b8e85a802b05ce0cea970c6190c754b7e43d87a6a5bb17345ca4ad58a12145c56a52db8c121bfa96cc18309994b5e34186a6a5ab068c0e94137827604dc10752d3882a17aa919c21f24654b462888424a2bb1b5c286915ca59f08743a0834f07354b361c881a7041d49e603f9278a597144c8d752c980a605aa1b9c3730fbf1f7c3f451f5844a47d290ac6dd242948e62959238a58f069c8b752c58cb219e22f6c7e7073517ae2f585750bd949f60d3927c8f631ec408550b9844642e408652c38086036a95dd2bb035a0bd2960c05d04c14afe03f8192a577447495d82f6a203086488052bd8dae1bea95dc66109fd4ae6022808aa56f05ec19b52b588964ace410885aa56303648b2512385ba448a957c18309954ab690e91d6a47b0eb41d584fc903f48f440f48258f5e2092955d1cd0219))) (q (q (ReplayFast.packedGroup 6 0x372e03483de9b8b1d4c29a92f295f3142457c4dbd8dde06cc1c14db38e821b5c9204cd58be6166c66a4da980e6482a6d3d1a50d4d368e3aa86ce9b371d4488a4d7f8b2e11f431a83b31aeb4a7c2e94d7180c2097a2f4c6cd0bd11ec604c87b09ab70a647674d558b760f826a2c6e309f502ee04c80ba9a77138434984d8884702642114d318b620fb402f83c8884717cc2114d2b8bea0a7484c4d0f8b664b02686c5b107da1752683c32d05f133fe34f92d899f701041234cbf813217cc8648422991b00e40198e96850f0a1c0d7837c97a70c549624b51a35a0eea3dac0410b3e0eea21ed2110ede1f9a1dbc21725110e1e3fd83ba86b304ac3288490810335440408db91be6348467a80410b3e0c1412287bf0ffa38844458359197e367a1accd21094a381432b8e0b1c4201042cf8db9060a09143dd88750f7e1ff43db882d0f820e7c04d823107260a6c2fa86130de60d6418f86c50ce6168421e8e1b1bfe16cc8ac87b5076e183c16f85cd16a10d662fa829b094a381432b8e0b0082167c18282450f7621d43de87db0f6e200441687c1073e323404d8231070e0e4c33d86770b421a84362843d1c3637546ff85b306460274441915921b61ed45e9835905620dac1b684230e82193410e818726ba219a21ec4a7087a384a678c32306b133be2cf8c9580823252170c2e1048d33b62fa861299cf1b1433c4ce38d8a19da44ac7f1112933763a386a7112a1fc41cd4cd989ca1242667c22124c9325e20980908ee31dc43ff40818102325c6a84cb987fe178a3b5c18b0ed5325e1c883930cb20c4c17b47b9a17a097a3b5c3ef23250206040859f0b3a3902040cdf3192e1ee40408ccf266e4cfc73984a5024e01041c883930cb232e417e8deb0ed6005400e82450f7e1e4c3fe815b0772062c1f3808b19b133561dd90f50c1d333e99b8d3a8103325c040811b19c5020666a8df30f72339c04d804102020c1c12287bf0ef2020408a839319b233746674ce79a1a341c1c98cdd8d82225a66ac11b19e232e61c883930cb20c3c17b408180ba062c0404c9787261f1a64ac2e104891ee61c987c71be601041c88393192a338c32c82fd05ee005400e82ff061e217c68e87bf0f721ff43b18cd51972325a66ac09b0b660e4c1f791a0992b37cc3b58c949997010c9a14ca780d2022a64ac04110be1efc3fe839f267e0e441c98ca71a0a129432c88a707720bf464a83e7002a007487b4cbf854a4cc2653c0410136217c99f83910726329c9c78015003a196417b830f1bc232fc665805d07de4c0a65fc7bf0ffa32e63f983e721dd329e3df87fd191f12941dd476b87220e4c17f930485c31efc3fe83ba84e30e5416b409b9afe0b849868599197e00cc138809b26ee0bfc42f87bf0ffa339c6f9409b84e2026c170930d0b3208fc6538d7e851f0a7c121427185c232fc019809b261a16642208433087e09c46e88cef1b8a372c14f85f30132090c3db87bf0f7620043c1887519a909c621f843308820b8465f8033261a08bc6bf935907220e4c1ca933f26ee0bfc42f87b70f7e20043c1865927060bf40908023003a09c42bf8295191e32e414f828f074602643b580bf00be34aa147c2e1088210cc21f933f197e00cc9868d7f26ee0bfc42f87b710020e441c9865905fa008c1ca801d04e215fc14a8c8f19720a7c9c187bf0f0636a4732828f1a6132e673b8e6b1d0e36cc04c85f70f61323e6878d051a06342c67685f3013a1ec62728424851f06f49964129a226183a04dc09b08820a3c094809b19720b8498685991afe4d64219843f04861ec43db87bf0f7633fc7238e5110021e0c43a8c8e99ab1094662c0bf194b144486d47b19afe4ad4147812919720b84986859904861ec464a87bb10ea1efc3c187b71002026c21f8433025232e4170930d0b3233546628c8fa1b617cc96847b182520b8465c930d0b32090c3dc87630f6e1d7c2d883ed00be17541e586a1095e382c04d840909b90a3e0948cb905c24c342cc8d7f26b20e5472b85b1256a33741f6805f2502090a094c2e11afe0a5c14781290f620a6414f8db28f6335fc14b828f05c233b414d8d0e8253110404dcd7f013604a43d88d551afe0a5c14782e105324dc23d8c2e1013604a46bf8297051e1ec498685991ab6339a3d8ccfb0532368a094c09b19720b849868599045e35fc9ac8387197e01dc12187b70f7e1ee43af87790ffa1d8c6738c8f1c4e33ec6a293a3074216c49bd93690796020c2ea821b02ee1d74081812902561ebc41f92ea813732e46bf8ca51ae24dcc9868d7f26b2389c2d88c8f01620b842cc838707da017c12187b70f7e1d7c400877907960f249bd8083043605dc0728437088639047168e3b0f6217cc274809b084935c66528cb905c24c342cc8cbf0eda339a65fd3131afd32966bf92b5197237cc6bf8297051e0b84986859926b232fc3f98d5b194a0a6c66e4d5b9afe0a5c14782e1261a16649ac936b1b4e0a6c7104cb99afe4ad417080330072010465c84411929355695a8c9499cf0b840198e530fe5326e2ce803304850b866bf92b51aaa0b846ad8c9b005e339a6adc2e11aaa356c018802f227e338a6adc2e11aaa325401b913f192d35569b2938705c24e4c2208d549a93019c9c04d459972017c71342e187220e546bf839304d615fc134801b052a366c9aa8d4500b2) (ReplayFast.packedGroup 6 0x626154824c81d316c42d98c731b6a16c42d9818904121524398854b0b9637740748ad51a4a357c180876b238a0cf4207c7c71af503a62d885b31bba062c2d885b318e64a0463d83ef006a14ec2b0856b0ada15142a3854b1c0a45f420786a1094a049c1dc8aad153e2aac3fa87ff0fee03a43ca877b0ec6055c04285d9033a142c02d874915291dae2d88dfc8d930c648a945af808e289229dc5490a9632448e28c8a831316c42d98c731b6a062224cc0cf02d112463fc88750c1510160e88168831316c42d98c730b6616c46ee8561093237440c48cc3080a103c248928118f5124609384a50ed5103e2a4854b1b1647147254405a17634920c4c4991ba216c42028e4b2176345c364840f0b6637742b085450a924c7463d81890f7e1ff43d883b8831337442d884051c961b242078127192216bc2b085690ad615b429d8cc507ce0ee48c987f50ffe06240c388270f2a1244247815d0972067441f87af01d22fcc18982451abd2fce2a58bf2994716a418991f28d93129498e8c7a881f103c01e8d5e881f00b42d985b1080a361c03385cb15aa00dc01f8d0118f6103c8a680d1011912662d985b11bba42ec68b84991b0e0824398833b0b5a45e42a2854909b216cc2d88ddd2176345c661818b093229242d88e051c9612942048c7a893316cc2b085ad0a92151c2a591c507ba1b242028d7b19460f9c1fc801d024a062c63d9193094a12646c54cc38a92152c66191c5194542ee2d985b10b96050456a8d5f090a34042a2854909b242ec020803318f60fe498d8cc2a1770f9c2b082450f7e1ff485d844118f542ee2b087f29b0337f42a4854b238a36026eec5490a9637748e28d7c9a0315242a58d00861b0c348694e63a17a1dca72dc04b02d537060208dc09abf15242a58d5e9c8b028c1484e2b9bc238226dac6c522f936c66ec83011b7536ae3bd880a9b4b01043f940a58a8e152c05284309a8f013c8654ce587d238e2670c2330b2a4d8a56acad500a2121485d82a919f12fa61a79299031d2b562428ce5009a16a4128848505523392242cd2519c22b5424291771c3a44fc6a384351ade2fa42198d5897d317d414e80970b2a0e7c01d8de11ace12848ad8be90fea1ffc3fc8369104e1e1443a92d9017e184c6a5851106b135e6288851718f1350694f91609a3316a418b4ce19a822b5489f8d7895ab121470e8ad50b3245dc7158ce10072090c3df87fd0fe610cc7224ce187ce432472d83ed19c226e47414bcd81620aaa5e5c05d11592b5668c848522ee38ac01c8e1d0b322b540db8bca95ab346424291771c5600e470e859915aa2f2e99687830f7e0a3a56ac48522ee08fc05882ab22ee38ac39587230a8a151c21a87051c2e2b545e7850b17992b562a285470a222b545e54d19890a45dc70e8d1922ee10d42198db11b6a00e42cc8da51cc61efc3fe83bb094237846d54e638072398a715c29f053236d2664c3bb254602fa242c4851a4a38ac9a18e251c3a16549868cc9013217cc99f9357087e35649958c9f137235aa99fc5450a8e1efc3dd8783267d4d5e70e8e25261a398e2ca828e9c6301148bf816a99934c3470e8e250b2a358c1478e1d1c6233244dc8e629c631efc3fe8595087e38c49aac3ef11094d0e89f8d24a67f21d405f8613266f06dc877532b9c3a38ac2428d251c4a17cc04c930d0b2a15142a383ef110a299c3ff86f30f0a02fc0db8538a62716cc02e825ea61b00e401d913f087e3562968d32b070547862cc82429c5738ac71251dd87de4e2a715c297053e34947438d529abf16cc2d88d43238a357a6d6c2250e9a0e6c89591bc9a5f4a8c3f94d178a92152c2d985b11a2e47146974cc58a8a152426c4825882646ca225c825089510162a4854b0809324e07290b898f715242a585b30b6236148e28e2a98e715242a58d8f238a393a512c067011d12c609882fa890b349424284b0937315142a487b3882613623d8c3e709b11dfe3a491e08c9f477431d44b18162111a242ce1d0b4e014c86583e7081210341fb846f08da398c70283a3013239f473884b11d06334c72785950be600bc02f85b10f62193c40d880507961214007822f046635ac9688dac8c9f20543bf8cc4896302642a285490a8e152c2728c7918ca26e46398a2518f6088c07286190e92393c1d1853b0962324c74183bf0b2a17cc42a881d10ca193c3d9530389ca0d62662c87519894b6632c8131062a0bea968c2a31d0d331604c85f30f6210946628297053e3a1c6b34cc58132331267dc59f19f54b1699692a311154ad61548e8696972d841a48b4aa50315142a49280a5131d9440a8422a503102426c5265a34a1aaa920d1d523ad20ae2f9882b0ed220543fd84250002222a905c0690d91479e2d38053234310248654c7d8b0e127a57fc5450a8e2bfc63e850b190145de2a3854b227b02b43008430a22b196417d50ef8de614e2076c01b01b503a607480ed0eb937462a485471ba143262a485470a960f741ef857f003610c284cc0410eda0eea767c6590cf50ace07782b29d0f014485d4405880a372a73bc2191ce739448eb4e6b8e9618641108e579c820e6a729c7490aaa39468ee863c9c8f1dfc3b24e41a3ce1fb271dd23f0df138b60338045220937862a485471bc1389e350917c9c0b195c8bb4de1826612626e8c3ad2279340668091c519d5)) (q (ReplayFast.packedGroup 6 0x36ae02f93231b56020a9bbc73f0a26475a40fc81f08994dce28b8daca6e3133c6c7536f82fa1272680c023034a34029b5c17726d51dd6172916e8ec31dd43b0536b87861a0c25c53698e920efa77ec7490a9d2f665ec8efc9f670fbc1f68fb2a6cb1a141a686aaa6c71d34919535d8272083a9acc5b507994d5e0d981ab0939445e0198e7d07da017c88b535583060cf29a1c4d10d9d427600e808a9e333c6484683eb21391db6020876c8c1b18343dd4d718b6a35c28f8c85d1046153c1df850503c647c2994c217112143c642187e88edb1db46d241df8072077c9ba46cd807202f40efd3290485071e36685ea838b43c42124195838a077c0e34191832a07840c841e783ce07028c3c5172202461c8bc533f80de09ba995ca5116d20d245a75321a0ae3b741f7903aa4530874914531ba1fe0cfa986cb33148a052c561520b8e8a482a96dc07304d94b5e3628366866701bc19950df8d0a437c8bb4c3d987a477c63f52af97ce477c5ff4efd9e223bf4778529f80e2130c1f14da7843e1a143a28da7077d4a5e3428175224149e63a29265843e0efa076c01101d9486e1a78b0e86670ccc13751df844a486a406c3c323be12e441a880c977b2ef41aa8baca4a3087490d522d878612e283fc3ed07de41fa90dc74d1033206485752198826156423e52118046036a905d265077d030636284e0817b030400080bca3e700d48f94407880e01a46aa5205882a02428f9c083227744ec44251e1a34a0efa440c88f11010b0e1618632a3a30cbc09a82f89cc700d41f7805d2626398c04151c9844e074a8dec06907c135d66ba87f28ee337743b89312911b223435351a180360a428c7c21b245911462fc845085e316341784a678b36299a645c5071915323e01f8c8ea313166c9b751798e7a4b6a8bbc21b24f1456e110921885c3167c1704c738a1631ca147c039051d121e25184869373165c4dc4d9b8722366a881c31b261543f601d83baa193166c86d50bf8442494285dc223231d429611b91c88aa714f42a94da58b3e369213dc29d04f539f601991e0991b01046464e4b842e4842715c229252d389e29592049bfb0e7c8ad48a7873e229a441c2331105214e1528852981f151c6074ddd8b2e4d526e8c59f094e0b8213dc0970bea09ea6e3c50723793686022816a9b33165c6cbc0410489363e34f92ae9b1716843608417235136262db85b90e6d361e32c830f0cf133c61808cf086571a141954d85850236f26bfd1d7256611326bed0a12156139485244ff835213fa6bdc5830af6178a6b7c07107bd358e0ff81f703a9357e2fc84309a9714b424e4d438b7e0f8268bc06d041d34060b581d499f316cc12f4ceb8cba0bea475c21d031d23a647488eb0b2127a610b8221043a27a2572c5151f0d2a2e5728ceb17c2052c5454ceb82a605345344ae594622b5c0a88ae499cf186407287ef0fda1e3c411887b24360432670c6290b213366304873d0c75330e072861908990b8602082e09947028c1494c918c32394a639c19d18e5322e454928b0aa131ce10c81c297fb1d1496b49b987d24742243c12719b1120e18782f88017002c707440f8086120a005d2811bee2ff42078d8107d2165c1d085cb001608fc56a85a918e600fc64583b90fea32dc651804713720942005cbfd0016172c243848519f1121e6c083e90b2e31cc01f83b90ffe1f042438d52991700d46c083e90b2e31cc9c68d9897fb36d46ec4a258b520c6412749b99aa603a41518dbb1c4a36843288ce092d3196417d82a30705103e7028e08801736041f485971c0a002c4b48c73007e0ee43ff87c1081e02946b38487860e0912207cd81001625a401f83e90b2e31cc1dc87ff0f82103c7028de3014a359c12282ff060a121c6e349699c563492005c00b1c4920fe2d48a24801736d400544878e56081432c832d05f20bdc00e8c8a890704549bf400b801602962d49126801736041f4859701d215142a5800b014a349401f83b90ffe1dec3e084831a9e046c6bf84131b32327a241c24507670c1c6ec40a587d2165c0528dc1076600d44dc8c9e87670fa42cb80e907721fdc3b18e270ba902961f4859701d202946a783b30ffe1fdc3bd87630baa0d4c4dc8c9f006a4dea052c2ff07d2165c074872b0e46010424183b90fee1d8c2ea86a10e0a19da005cd8118e6128469280a50016354c70b848385fe012c0e890bf1b6102962a28547008235bc8be81d10a7219b40b4400b87d2165c1d080e90a8e0294648875f0906218c005822f046a0f2c6a58481062a25a2241c5970a92151c24184870ca22ff418a883f1a9532463fa87f2814b165c2f785f3014a358c41fce2721f9103e6c083a101d2082439885cb1b1e339c2428ad51a4a33ac6a18de1045e16646c5840f1b6a0cf43e38d7b0ca2330c6c28c91048a365c3db883f10c5103e10487311b6a35f419e8301081d339e6398d81198636141f485cb1922165c1dc87f70ec6363c8be86a12641330e9408d8e992300fc0208ad51a85322e13482b7070531ce6398df71c0a12947044c7b8b520c646734c73887e4a04639480990121efa639ce051cfa128c7384bf3804610c2555c5ab00aa4682512c31904a520fe2f785f3014a36223d8c5a727320f7a3b5c11d231115b618c93088ad7019c29dc043220503a62d685b30b6203a4661920b0ed5) (ReplayFast.packedGroup 6 0x2dc0e154678b5219ea90ec16102c603da6f4c73f0a261b6490e854e9bcb37a46f2820ea8cb1fbc42e92ee90331d2c40c468f8d221a3c2c85463873607b43f58799257d51861108349253245da8fbc22123ed220644093fe8bc317846d1545f8176438c21151f7a3ee0432a2ec68319b94afe10d92be8f3b1e749fd545b80a24302a2cc74925dd515e2008ca6a8ab1c5431e50af86aa42baa29c69309955146027944f8b46432aa26c16301aa076aa25c5750af241e49b7849d003a0f829e8c3dd27a251262e18736a88f15d412945ab8b56432aa22c2390589493e927833ea88711cc16b544184420e72a18c2210e96339c1ce53ff8e864ffa92fc61f24be50c415a543f911e1e2a085d1f7021550f682d906b07de3b92a1dc5810bc54eae2c293aaa8731864a0f54378402075aa00c74328014c6e0c18d8f21d649b498d543586ce43e2a19c7471033089440c543190461f4a872c00b1c39057e2cf84a5024e43920acc15f0006056273bc7491ced4e462db93909f970ea47e554198e921cfc623540b97222e642888acc9597145456549558a0e2552161c5fb05854f8e2cf9418a6ab1d149f149f3843627ca912c61f2449217e019885e851f1674147452f8dc614ba96dc69f26a949b62e392da8897150c22551e18a6e49b2790d1e11e41500e318862505a148bea059368a3a7114c6a14fcb8b7e16427cad22f22153d6e10f91d29e5b3ad4a014f2b9e560a7c14e8f949e573cb414d8f249d433f2c7508f5a9d6b3ad4791829b1e553ad614f8eb4a85f41747988faaa72b16dc3194f5983261e741cb484b8776146c42587f89e63167c02093949dfb3cc47ac464f8e92193c77e45c18b8209aaa16cb2524be2d7aa15cbd928532d745bc8355148918ee31d93faa84f13845ec42c38b820b0aa12c5b7284716942f3500fa35e2dd27eacbad1b5a2eea7e4c5050e093e665878a3906aa2c7a731cedd1faa40ec73190569d6b0a747c94e919d6a3a42798cf311f320a747944eb5853a0a7c75a4f59a01e3d6414c8fc8a84316fc2298632a83f18ec8fc4e9f97362da41aa8a509d333a641f48e9e91131f04123463b911218ea9b0c09d26c12b2e2838acaa83b049c2529192a83733ec9178da4a833166c2cb8fcaa11b16642ce859f2119505e2d9925ca82b133426d5011867a225a761c7f510021092739c7491ce53a46748829b1d1d29ee1a58a7a9d430a648084d5b9d42356c7614f3185363cc2a09c5950b36421aa08c59d0b2a3f1aa07cf5f03163e8aa06cd4327fa007424e5201853e48029f4c66327d13ec677690771f62418401a8ddd245e217a9e5d1af14b128de51b93caa8171d247284e418e9639048fd540983360eda602c34d1809224e1a68892a80f08741aa93faa7974f649e554059e8a0a7c7d754039e8e400414c8fb08d531d1c354839aa8034da42e68e50a7ff173431e53fd8e5e16fc83c93d091df08744774bbd977a296a9fdc74b07351db62cf876c8c771d2c31d53f98262059a7a8c3eb1ea12b960a68ae4a7ef08943a683bf225647d29fac88923f1077e14c81dea3c30ea41d38418946f4f6410e8217146d2ff63a291e117f9225628992ac8d53225435453f3a1fe33fa9f8c06104c14fbe3948721263147f628c91fc901b01fc2e6868302ee20329f1c74727c527ce10e821313e54fb67b29013060a3e729f5c225077d4fa609e849ca7cf4f1426652498e521c84924535980c24d629f2c04301154d7e9af8084a7c71cec62153e1a07a41441f49034a7bf010401e8f78a717052c9c553dd8b7e0f929edc65905f103ce0798074915b017c4564fe580be01747f253d9844a086410f8a30a7af41bc82e83ef1dcd4f56285851518ad4f4e01182faa7a316fc1ee53cf81e605fc03a53c98aea4f229e6d09721560fb478753cb9522084c5734f219e4216fc20c53c98aee18ca9e3c59b23e502862e68f1521360fac845409f8142027c10753c580da0f829e1c5fb05214f0625288a6a77f28dc0a98a72a2df0b948b781ff0675079e1aa81e6a77b0d549d153a7a74e1e5a611c6d718454eee285819d1529079e0a6850f03cd4ee60bb8683276f0d4c8ea53b5829a2cda049c04d01254ece19587d911194ec611e833ea4831cfc92053ad87864eb41df53af8b6e179a9d6d2b324494eae00f83e0a753144c6d653a7833a1dba9d2c5810b0e18ca0f3c21303ce0e6a9d1c14d043a146444881e78fd61fbc3cc87a903cd224e0ba868511254e861a78b40a73f0cec19c817f04d94e6e39f814b0a2e4e2a3d5c5190f554e661fe84cca72713446c75241843e05442899240a71f069c1728380a71b08e411e8338a34b4694354538b8426475c42c88570f321e8c0f3c1e7031d33862db85e48c5b18b467053898a2a05342a891d3a3a606328eac151112542460258166a0f31324262818107c13ef61d683a909891c2610f814d23aa468a356cfbd07d63eda354c6ad0e121aa26bfc3c11afd3be677c909107de41e29c3c0ff041d4dbe265936f098949460a88ac6903f03bc0bc881e8f571be43d581c0a41f0d54928481f87861a3440f4195829a0652297c52f241d391e72380be9127224c35353838046007407f4bfb85ca43e257ec183067d12de0bc84b695bb2fec57e8adc97f7052c0a68bfa95fb054457e51b1a362475a9bfc21f043628229bdc7451735)))) (q (q (q (ReplayFast.packedGroup 6 0x1cda785c29f1f552d46020859f16a1242e1d383ad12163c2c25184a72105242e1d383ab075a3de47c18f851f0e1394250890a96a32d44981552786824ba444e4d978b3e365a974c6950671494e85e8ec2a47b418c1f4906e8927150429f8492a1330e341c4835699e31a84678422f845e00e404c92529a8b08bc2ce85f325d2091a4e3c59f2131242e1d583ad137a351491e950309f6271c0fa871d0abe242aa92d08309463de29ddc73f2775548e31a844908f95486a90811d218554868c190c2825300cc2ce81290485546e4a183c3127d430ea8d857b074e160c1d4952121862f62418c2e506720cdc3938830aa43546c49b46a9843a1aa2a8fc59b1109259e30d8619136a42a44b3551d8b360a7430790f5110944ee89d8084aa3711ac1d483a7083219144a9894f0e92546c9f5892eaa371d241d483a70832172c42d887b0c7a186422c893ea7e313949a54ec38b6a4fc22fbc09d0bee3b0aa8cc46f05b1149e2938d44aa2f1d240ce814b29f554561d483ad02ea05dc9b2c97719fe273284dc6090df522fe45f8cff119d22d693c88b49103235c46485cd119618641d483ad20fa0f0c4678cff117e23242e68743116a22049b2507d874e0ea41d6909b20fa128484a49dd93ba27843a489e293bb1d0c3a289dcaa2716342bd8672aa230c6c0b5529784364a5a6a2c3ab075a3512a87c6190efd242e48585190a2e2702485c90b0a262442a86c1530f55542e83590730942417a7dec69309a23ef2a84c4e51e19541e1d583ad0dc614ac27d55058a5a540a854c63121511c2e1e1870b243d42a61d483ab01fa115a849c1ff03ee075a7c6c3a9075a3e341f49093094a3dfa7c6d0a9094a3e32851c3a90756189422b4f0b874e0eb48519085094a3e1a777ccff09b13ab61d383ad1d5a3c2c2538eeeaa0706a491e522ba5e248ac15950b381fa42caa80c2e5200d53fe32f849697f70d6c5fd540b8dc61272565cacb281553f639b84f329ad53ee10c850b236153ce59294f316bd53e63a784d90d9d53de0558430a9eb2c949128b5ea9e74acc91254e9869e0d145a25387813e4e1a9f1c3531661437618d8366a11b1d3c36746758aee19d27e1c13d21d52a0629590dc94eb2a0453a8349068a2f9a7afcfb51f8612947af417d82fa53a27dcc65709391c8639787210d9d3ede84693e31f7216547db54f18cca19ac2c84a7594ea0d0c54954ef82fa13225ebc6930d3e0d8a540cbd715020d3c60654ed8b520c7433d54eb82663682a74c6930991539e01f87f2a9cb00eca71c5970b6635d23e5d3610f96220a6e0c59f1b81538687f90f887e70fcc9b454df962227dc03f8a3895fb1a7c57e4d4187de35046ee44ef89de4fa2a6ec319062643e2244c05f074a1d7c3ae84892645536e15190cea9b3113c03954d78cb61272a6ac6450bd5534e22783e0a9a314546d653f3a7e643e2a67c5770b0e19eaa66c72d0e4a1c12a65c3ef23e5532616e9012a4c3152493054c78cba0bf2136c2bd04d951562509454a8e3089c0eb54558b3e43f2087c04528e1042608481e3021d1aae3a187eb0fda223c43d94550d5553161c681750f5d20c60ff8380895b475c256883110ad4aae3a0819d0a220eda330c0e50cc14a2e11091fb81ca4aac66144eda3ae4a2c2764373a3f6066c1b954c38aea160433d51a184d609a42bf91a0a98314dc0ed4e518c361d247289458a97f13c424b54bd8afe161c17d939ea9774fa467f54b989024baa94cc191043a4a62a2ec21d28b952de11d823705554a8e95180bca96b15fc2bb85e4a96716142be85e4a88b08eca2254b19b1e49b496d535d872605ec9ae90078d2a0cea7a6d27b03a53cae79590071f720a647a6530b86324c2aa57c2d108ea0b3aa56c59d02520a3a8f4c6c123d1429e7c59089094a429a4f7c21d044227ba40fc61f103d433602890cca95708cc04b875c8c9f186432745ab80aa16aa952d2a5110952a608e82d2a94f166473e925b1a195296a2c912b27f5371e2838dc7251622a2a51c50d1151210e03f818c898b1a4c2624837908620da9d3d3a7031d528611380cd03b1527e2dd83dc835b06c40d6549d9c2a37d42538d22a937052c5fc54998caa195c27f549783661bbc1c05495914a1fc41ce54939cf2129472152a98a324aa48fe54919c864c7466f41ad835a00aa86fc34d21bd140e1008502a44306cc91046e78dce1bac2c8548f80a6432aa46c7c1051d31962a1853f18c9434600990d0a917150c29e8c66a9130b1c93640018a8614fc0005487a8f206f440b884d0a39521601d947910221fca869c4bb1c910c4618890d2a18f17cca3e90c70c15520e00e8166884314fc29e852d0a663172000c8050ebe20543fa842100021fcaa3cc5430a7e51e2a40c047011d51fe00e916ca8fb150c29f85f3083d4d362a18541269951ee2d685e6a8f3026421051ada35a51d2a3bc1bd0a3951d629f8541024e1232a39c42110022122a38c13300554a3e02f83c6a4bf1f0473e51dd8be61092802c5b300ba1fd48ee90bd258139de30c85151ced12e69b4928f0971400e077925e9f671994335862c9d930e4c34a873680e701cca384ec1a00640141f68ec88d5b3b047d986aca8e3171c1f04ec19d823ae41f48ebaa8df1a6c265465b8cbe196c39b46978d2e1cdc32f84cca8db16f4137546b8caa194c39b5469842a) (ReplayFast.packedGroup 6 0x460c861808b0142135426983ab125e249c4a18941129e46dc6e388fd128e540c28291ae8aa724bc1a48922811724bc04591bf068202841a482d72a6e22ec49b891d124612bc03f81e7040e428c49f951b244a4734422408b8042006404583ab215224bc1a4893f2a6e22ec49b83c300fe4a2c4a982c9004e16241d48293238224647658ebb05363c02293ce911ab5112e1f79008875724bc1a48923125e0d3c48f844b125e087405083410d2a45bc1d683ab2442251c45d89590dae11cc4a785092559112e050869507520eb467f892f069e0eac91083410202112c224891f22de251c4a1918312b2430c4e8894f09aa24dc4a0951b00fe120477d444b925e0d3c1b4844b0ec2247a21ec389033a10f2225d0a9127d0cae23984d883cf1a5419e40a1889623748ce832b11fa25040509513258e0b6c37283ad0756488446e81e7043e112c293857b271e17b44ba87ef0a0e21742a9457b8b1a15ec33c45ed83ce2374857844a8a4f1d1434281752765028619588dd03ce087c22587450142544c2938985120217b4a8385371316141c2a988590f32223c44e818f0282242c26d84af0dba1a14353432b8896079c3a288dd2a26149c19589852346541c42c898b107217b4384834d29721b722f6c8dd0a4e05d40bb86dc86570eb41d592210896237449783550656112c46e835503ce26f42858dac8657112c0f3874511ba02841d483ad23462164447870924e605c403b90c309b6133433f86a683cf24bc05081e711aa259446e821b2a26541c4ea8527131e1b94a8a844b11ae54c44e0874706aa47544b5879712224e3c4bb832b0bd91e5e29f879683cf0284a89950713aa2374293898f1382112c8b48911125e1d1c0f347ad806a44ea3cbc14d274d0286a8985270896008400c84730a6211c42358d7b011649a44c2897f1326230c470807f01411d868df892705ca549a38dc68506961a9a36ec3a9075a261c67f896c8d47156422345278b1a15ec33995070a4d160e3b080848a4f149c239852708d6160c010801909ba237a2c1c52707161a8c36e871b08e211ac6bd8531034214fc22583a9075a33fc2c187ad0f2e112c46689c312e61d0c2e690de8f5b269c464896f0e86186407292968f2f008400c808b08920e2c44080e5043601fc050897902ea0d343d6917681430e9c1d483ad0b9a028477a84a11e19160e29f844b11e6160c47287430c32173486b471b8a4e11cc38d845b0896241c465846b1b8a11c426e88e7133e26cc25787430b9a437c4b8471b8d46149c2258021074e0ea41d583ad0e3626ac287853108e211ac4d98d7b133e17340508d7d21164e047c6471b88b6149a351c44b0d46275c3a189bd0a4e0ea41d684730a6211ac22d88d11af6268c4d785cd20fa0f0c4e48cff12ea437c47646a388e2149e293895313ba1a8c4ea892f27d621843f8822507391a8e4ee838b08960ea41d6853f0dba068435188d7138254b4433883d0e3625dc67f89cd09024bac478471b8a7e2774a96844b11ae219443e871b2a5a1f6423787968fb323544b288f1043653123d7c481096d1e5e9ff89a48d47277422586a30f2e117c3d7861913562554283892f12e20d2c6d647af9282277436e853f0716112c4aa85070a9e215443286852a6d1e5e36e853f0716112c4668955117e1a143cb886510aa22d23cbc6190c36232c85488bc8d47068436e853f0716112c111945910aa1a8c3418c8b0f2d1a8ea2c88550a7e112c1d483ad0d4626dc67f89730d0a1e5e43286190c3625844d546a3a8b2215429f85070f2e1a8c34288650c32186c4d690a912c51a8ea2c8855044620344328e530d4652944974797a8b2218442a822307520eb43cb880d10ca19fc26681710f5e038c07287d8901b186430d87d992e242a44af4797844624bc1a594a488971e5c4ec844b13c2271428391af125d1e5e3cb950512291e5e4e2844b13c2541c4f38513075a0eac91089950db20864956452788da1384a90444b88e211ac2c6857b0ce6116c4da844b0ab25482225c5271af626a44f18967004200641d483ad08e6112c045897b19fe2032225c8f5135200841d38019075211cc46c808b00fe112c7798eff07d23c52225c47311b2086c0728175071a149c4ec853f138a49a44ca81a108961dbc2728797246e3ab2195c8d512ca14fca9887d90ede23a419581a105b64b1c4c748e9922254c446a819d12ca1dba46fc08b2185160e2c6857b0b12160c1d483ad0d061a144748cff11bd274639f94652881273e172831e8c3f187c9d648d787520eb4341868526c9233e4738177135920361d383a9075a3be446783c3101a273c783807f11ae274446c4f07874e0ea41d688f511e627462e680a109ca42524e7c3a9075a3bfc2728efa901b23444eb88ed101a2762467c58d0af616241d3858307520eb447489d1119e273c4e4807f0b9a54240504ef98b1a15ec2c4858307563be41e188e913a2233c4e7807f0b9a3c1a77cc3a707520eac77c496581ca038c4b2497187520eb44b88cff135922fe1d483ad117d067e0cf919e92bf0ea41d6895f19fe258aa9bc3a9075a250c67f8922a15f42bc497553581b2076aa99c74123ed54c61c4892eaa5f1d2c31e552d8c32186c4b2c9b1215225924b0d0a912c153ee0ce94faaa57085c0ce81c0aa531b5c3a086f89f0f1f7c97d4f85840a)) (q (ReplayFast.packedGroup 6 0x2c406888d301c6070c3f79441072e1d1c1a092e913bd070e050808d071e08f411c87a903e6070c0b882b2834309d411e823b0142155c11b81e3032e0b3415580b101a247d43f7878f05a223fc45b81a125e22434713890485a3065c11e823b0142155c0cd819d118226249788e2713010b364be819b1205078e13a808d059a038c0f188d11189078e04682cd01c609d40f188d1116d078e04681b3059a47d43f787a9055e039c07580e303c609d40dfc239046e3e3c11e8fcf052e0284379822d04760aac7ef80b101a217d42ce81bf115e184c092803d10ea1d92166c275047a08ec0508557046e0b3447f897d0e9a0aac05888c3076e1d4416842cd859a09d2168c0a10a0a1c143718836859b24ac3a693d911f214f4050808d071e08f411b8239047647d43f782ab03e602c40b8940905670cfc282927084eb245c0d9808d04ea0b420d9c1b30566266c45d808d046e08ec16688c5055602c4915845d13310ace0d982d10566252c11291f50fde1ea445d823b046e3e4c11e8fe901421bcc31a82ab200202c42ce861110f21f0447c824103362032168c23d047602842ab892485670a5c0d9c08d055a0b44495894b23ea1f9c3e782b31139028604682ad11520a5c1678469036602844ab88a9011a1f6423d87df04ea22f447f47df915211a405089570476400430489911226267492387df1c951f6623481b30142255c454808d0fc6226c13a87e10fb1226e47f851713191f8e481851713351f864ab846901421f8445447d988d202844ab88a9052e08ec80086090fb2276a3f0c08d0e82232c3f387cf0fba0acc22e898125da2412234c23b046e0234454846904ea06cc4ab8297055a3cb480080b1019e1bd416a846d08ba191422093ab1ffe3fdc7fc83e9132e456c463446991520234050895703660a5c156823704763cb406782d508e226342898982836722a414b808d055a08dc11d81b308d23ad406782ce88d30284234897d0366255c83a85330a5a26344c482251b6511a60d988a9011a08ec13a9001011a22a414b82ad059e08ec11b88a9019e3ad20d9c8f90142255c454808d08d225f413a819b036511a6454808d12ae392c3f387dd25da028449241b3a5da1f8c3f087dd0f521f4444d9469036623144ce846905662662050c8db047a08ec1be81a70142255c46e847311b2145c46b48dd847a08ec1be81a711ba02c449589570e82065c1db88f891bb22a411d82371e59236e454823d04760df40d38297046e009400b80db1e5923664868509121d235e28889d291ab0d0ca6448a99152245c468c2cd118522ee04682ad11860b42454c8a9011a0ab416782d70f5e24ac4ab892511f222ec23885171295233e08d82aa919b06a429694a091970e748fa88ee919311c404682ad2885230e04682ad046e08ec45fc2ab01a20b5a45ec519130522ee3a0819b046e08ec5e683b6915322a44ab48b988e611c416b48b580764cb2454c917047a08ec1be81a7014208dc495894511f22f34955489d88ba24ea194c47105a50236046894b27ee24aa193c36d064e0ca4890488181ca47da31dc6190c751f664ce874d13ca26444ae82370476244c79685170fb120de44089d3106e243a440c881121a141c48448818a1614544dd48378a1e26fa046c47301190e9e23882d8811b246c238846b074e15f42c285e7002e007c04690cb106e4eac5ec8932874f220411e8239074e2bf426e4881874e08f411c86c525d10e9e4a888b9125624cc46d83a71241219e00b857d2195211610382c4907b0884a1c483781fa18c4a224835906e22a2406c305037d1f6605894088f5f0364a5b470781b238aa37bc73d0c121bda37fc6450bc906ce39e909a814306cc050462b8c560b1237ec6ff0e0e1bf23cdc3c3103a20d4226871524590b8e130856905c51e5e25d8da88ec30e041be87098bfe3912377c2b705a11b7635886bd0e6d12462b384908bdb129c252904a8b1b1a442e4458983f250da1ccc7411c760e621d4c04305550e1601a8a668597143c28c8515190d028611e823b0dde0e12045c4e11b1d009e3a58e568043008476f83ed20bd00861f583e91dd500661d48473003224bc3a582cb0116162485480271192267c072802123ed009e2c490a9003224bc3a580270116028446a89b10442339c9fd40a18b1242a445d80a11f7a0064497874b011608849fd87eb19ce1e6446792bf11cd1626941801888f308743ce88ea875b1d2498043a9804e253a1d3c74b28c1023e1f6902e804f0e9c4974019804e00644a98923075222ec047893711ba022c0ba92bf04361e6c3c6810d22320374851893e875311ec46e81750116253c9b1892e874f022c8ef4027804e023e2368952804f008423a895280430e9c46e40198142009c00c80210596023c36290c2874f24dc03f88ba859724bc050952109aa022c8ef894e804f254c01380a1074e079c8df90a907520eb467f82ca874f0ea41d68cff040e428c165c46d2306022c1d488dd117624dca8d858c804f009c1668918804f11e41d483ad19fe548400c8021011e0a5c8e083a908d2022c05080270b120e9c36082cb052224dca8d86ad02363fbc14c8f368b1b01fc76b457b9dae0fa476d455387d60fbc81f43ab8d1a1eba045c8dd075611cc04543ab8af60eac86183a9075a3bbc2a9457b88de022a1d5c11d0117) (ReplayFast.packedGroup 6 0x15142a481fd040a379407384da83330ecc70e90e51132217a073c6a10d8200cc1d982cb1c2e387424280e919e6497422283ef1bb5002e0058e1d09ca039c702835f1ce2066489f88b683330ecc2a4854714da29c42408a6e81cf002c70e8e0506be0c742728d371ce206641f388e11c721294073419986be002c70e84e5116e38147388d37118216ac4638e39094a2a6a073c3b31a6e22dc09391930b363a0a005c35f0b962b5436482cb1c2e23941af85cb15aa1b240cc872b0596385c702800b087e38d2005c00b0b962b540c588af006202143b990bd1a1e0c8c12b80e70b2a374c18988da833315142a483e70b56136471c40e7824e0e940c5800b115e00c411880e907660b2c2a280850ee61ddc3bd90bd0eba1e443ed88711a1e4c4c073815521321754192834b03321a9454a8a908e570d7c2e58ad50d920b2c70b843f19791b2600580e91c0a15142a4803f0b2e1b246668cd3094a136426d83e711d91b2601f80e90a8a152445783ef0d92136c350916110de1de43fe8085114e062c2528de28d93083410481fd040a3794738900527810d7e364835f1c3a1cac35080e9196e35046fb472b84120d7c39582050e620c642d490e5107e0d8c1278257002a25a419f48f5a3320cfa1afc31906bd23ce20885ea91e30f9c46088c686bf1694395820502de094c008801505460e0c361835f24260b248cc435f84121cc488a833f06bd23be2c08678918f231c72748eb853e1db244cc89911d523b635092a1077123ae019805d0109239e2d488e691d3165c64748e78546093a472c43f1bb5238e011829287670ecc6ec8db51c1d2386165843f1c2d237e36185a1251a160437f43b3876644fc46f83031a49237e17f83b311be169412980150e56081412782a3070644546dd48dfa1ca0ecc56a830305fe095c1a08dbb11b716a43988209067a1cac102865905f20bdc00a92d087670ecc87284e51c1d0ece1a088db0765237614e92c491b70d04398820904ae0cf41a087c71b62354a46cc3231d85235e14d8cec8767354c1d98d2491a7047490248d18b3e0c1c64a48cb868a302a464ca45069e2d7245bc20d041207f410288b6918f334c1f58e38918b16f42f348c398fa10c2460c5490a96527a45ec5cd15a122ee2cb803f077522de6f28cd3031634da391c01129050b2e39582cb0e463f22459ce1d21ca0d668028ddc85970d6416588b315fd0b2e2a28547059622dc283850d161122de2a3854505962c142898b0291670d642a2854711662be457d48b38a8a151c6bc458380b6160a458c46d05b11396360841123550d66102850503fa07640eb80d51bc2382422084371bee380c71284a109ca20ac1ac880d1b7522be02e805f1b0122a629992fc913b146437c489b8e7e48d225bc68d096d2256009911a9113010c89c48378cde199c1934835a4da363a406c131062a05aa247c127094a123a2fbc5f71b491f8e3a4863c8fc314b40d494708fbf168433d47d980e2345a2efc5df0bba0c9a3e9c0ad0c020a423d7c45f08ba0b623b2c1ed03251b9e111889489db19c41934219833a086427646db8446455a347d16305924d9a345c5850b7a16ec03a802a8d134fcc03992da8cbf16f411c85a10d764384a3585ff064d176618993152229175e2ec85610bad16fe2df94488c5b20d41d54019803253c2087c019021d187600c86e6835b00640d6460b80323d322c8c01924f5163e00c868e8b17006490e457d8032489a2abc0191f6511ee00c927e88d3006431640f1803203c221dc01925c50ede00c91548187006406143978032469a1c7c0192285077600c81dc86df0064898436d803242d21b5c019216d00ae00c802a864f00642c842f1a65248fc37e40298052005c0b542df843a3d62168c2031f090b3e2508b50859b186ca9742b3844a5292158c5a1272106862c781a0855f0d6ca8042798e9a4faa13bc65f297d09d611289ee84b3011c128422d8e9a506207bc019055a023407b41e3843246c20e1c213271106fe10991fc83670fb46d541a18d320bc2067c3531b4d02862849206804b166c3054005814200140d08537104206a406780250b16117c2378431000a028429b857d002e432c22341a1811a0ab416787af000903ae3a99254800b23240d08921047a08ec0508557124a09d414b81b301421bcc046823d046e08b411c827903c63f3c7c782df05ba03ac30e8fdf0b3a184c8868879000a2222075c23d0472078c7e782dd03660dac04682791296070c29e838f01d606fc15a87d303e605d447141bf847202340d980ef046e3e3c13a829701421bcc11d82ab1fbe1674309887310f220043e0936119f63f6421d8fd681d708f411c81e31f9e0b7c0d9836d06d6023413b8279129614f41c7874d23ea09643f787e701c603ac3d488650d163f7c11c82371f1e167413a894b03860a5c0d980a10de608b488681bf116109668fa91350569078e0d9808d04f209d44a581c30a7a0a5c05086f3071e08f411b822d056209640f18f9b12561d348fa87e7055e066c1b788b110ca4074344859d22190abe8fa87e70fba023412c83710db608f411b8f9b052e0284379822d203a1674459910c83c7023415782b10a7a0e3c1b583270e9a24aa0e1c2250432240a0d0c1a104ea266c487823d04722bf44e58541042e08ec0508557131a066c04682370556))) (q (q (ReplayFast.packedGroup 6 0x405a144c28905e60e024e9c9d31dd1276e1b584c893b342ac7e29097222e3c3a4ebc0a9052927561b584bb00e9274e8398fad294e419235bc1370d6d27362708e0a93970e3c00c49c985b64bea4e2c659273d25064a0820493871d4438249c19776477c5d649bf878248924dec579251926ee8ef8a60936f05840b1802a936b019c2c649b3961e28e41a48b0c93632eb49fb8bba935f18843118836869b095c135809b069926ae6b789aa935b2bf49368cfe935749b497b83dc93530e8c6a24835906a2bf24d3cedf2042062c7b449a596f62dd428b8ac2835b06b427e49a3a5ca2b1a4cfc1ff015e0db214ccffd1e860a647d6499d87260db401581fd02720cfa4cdca4516f62d1c5998b7516e205d49204999949e2d9c1a48b4c932f14542898ad2932b2e7c52a8b6d171e264e1aa945c8cbb1974a3783268d371a6c2e442df82ee0b7a4c8cfaf05363ffa4c7cfeb1f3a0a6c816498d853a3ffa4c5d31d0d9d262675b829b1d8d261e1b68364930b15d42c08672930717fc102498196ba4fdc5ba497f96ba477c5ba497d96662d741a18b4692f73ad47504979973225de9fb8b6c9217002c48581fc92eb418477683ef20ed25ce816829d1fd5250e4a1844b053a245a4b8c07307ba35bc97b496f95fa01cc6c7496d947a290c1a88a5292d71ab448b829f128525a603a859092b325645ff496781520a4a4b2c6ed0dd2177a4b1cb590db22e624b0c5790cf1057e0c5815e92bf3f0c87c46038e4e180a4aed03b1dba0fac82046038c061a624accab302962c1a4abc5c9064d25564fd834513d5130626084de92a7190c8b6495187fa4714a7090ea9287250c74c83ef1ea1253e789908907de42b24a5c74f0a9109be860824f002209ba4a3c9eb069227ea4a2c34916a5250e7a48f4b07da3a5a465cbe511962a424a0d2610d360c9a49fc58705251bee37d92bd183924ee23191c4926f087c4f6493394ee3a6a497c643026e45b2495c5bf07c1249e4938f7d1d660fac7c04927924e0fbc1f48eaa924f3aa41f68f76924b3dfc7bd83eb1d611a6634e8699064d17f62fe820492473d6c93249218d661afc102491f9d7a3f1c1f78fb48d731ae43658204921f3d144878f3e923b3b4c81083eb2045246e6f98cb307de386a48cd06d094e3dba48bcf1920fe3bdc1f48f0088973b0448b844b1d95245e1f483eb1d99245662c93d515dd2446010891120b11d860518761051909be2ba826e92273b9c3dcc18b1edd1dce763818b1ec5020e01a805d010647cc3b985610f71244683383ef1dc1243e1f78e9485e70bcc193490d8af20c9a485c4c307bd24262cb8d74920f005446d4905826200aa08cc119022207f209fc201040e04fa481d11505ee05ec47849018c32390247fc36b099923f6144860291f330d41a48c1491e3079c19e85b90bc523b63499078838b17cc0e248e5a6ea52ac3be48e186ea0aaa46dc4e505f113e627c88c0916f22dc46d8f530532402a46dc29b053e3cba463c63f275d23062fe843089ef13dc168437b86f60a52222c099088910b621684fc916f3c9c7df829d1f2d140e77383eb20c510be21786eb0a06115a459c7530a62157a457c3b7113f03dc162479787fa1e5a44cc06f00d607f2444c13d0cc6341a437c3ef1b81021e032808700c60eca436c04726651f66011816a8f6707240fe4779815207f232ad40f1d79194e33987770ca6151632a85448eef50ec33942418b3a0902005c00b0fb11cde00591388e63002c444465f8016197a2dfc00b0b7d1b7600586dc8e57002c9c346c9801653f235bc00b29ad185600586148d4b002ca63469780164d7232ec00b0d2d196e0058cea813f002c04f46438016196a2bcc00b28d5152e00593d08a93002c7644547801636222a2c00b0c85146e0058d9a89cb002c32e448580164b3209bc00b026d1206005929a8767002c874438f8016227a1a6c00b22e90b2e00586b6841f002c1c7420d80164382104c00b10d905960058164840b002c39b41fd8016083a074c00b0fb20f82073c84d0a35002e2a380e907ce039c1d7854b0a92002c6e58e4f19ca1512074c0e700160ecc106820903fa08142728547080210547278e1d01d2165c7028e710596507425289b90fea1fdc85e876321ca12046b5856d1bca45841a68ec285970b2c70b8485088634222a3c4e50826002a2a2c8d31c3913968d9800a8903039c1d98dc0888b442c01c933886bf16042bc85e6833316d443140e791c2002c2a285490f6638e2005c0e7088a002c1d988e11e6232f2073c00b07662384073835f1e6238e2073c2cb1c2e110c073819911c2050427288b3090a33f20ccc2cb1c2e111421f8198888b15142a483e709b20d7a0ccc00b07663cc400580e71c7234a4272818b0331002e0058d6b0016327c073917d088a062c9408547090111168be800b1a261114240c6c11c3911160058c9f01ce172c1658e1702821214674844511663562073c48101ce1b148be84808a8f0ecc6ac859707de50747028d6689030d7c669800b1ad600cc1d982cb1c2e12042cf84430fe634247ca8e8289030b2c2408e1686bf334c1658e1706be38741f78481887e38e21afc8e111e10d2e15b82aa864b15e42f240e783fa0824106820501ce33146f240e783fa0824073820d040a37942048ddb09ca1b2470e40e78016353c657820d0412) (ReplayFast.packedGroup 6 0x3fea313c627149a2d0e7d5907105363fea313cd250882189a418c0fd0589189ea57862708da05e432290272852225c5ec92db16860b1463a857f1062328a63ac45d07b930f64f58a0d06aa27fa5a1d2db040e44dc34e833c961b0044520493b9276106253ec2c5295d293615b94ae9483106423183e493970adc8d049b58d320ce24d4c5a9224925ce2cb859b20ad255601a803f1d49252e2ef85fb0bfe08323efc9731e6504be1d5909121a204bc0968119254d1c3e16c870f295d1dfe3048c608e1f044c162470b82363cb236dc50925ea1b6c42a81e91082467a0b2c11102c919fe2d98d4082f305e4236867e8def414476c8fa30bae496c42f467faa3205e21a1d4e90685176e051854585764f0a25cd213003a52f225bca83267e514a217c6bb0d5e10ba0bcc17912ae409a0bcd29302f2110c692417982f225b4813417982f2409a217c20f0af21f7a1d5c395295d05e64648b0d252605e45858b3d147a27e403f8ebd085e457c1d587550e0a26d21d5c07f075510be03f8b0b25263af432283ab967e1d24789829f231d05e658680050a8a1c848af89570bb6293c4f5817914a21d546d185490d2628fc525870b135105e6111915f0e42516442c885710b620e4434887b0dee2954846866b129619fc349858f149228fc525921f096e05e425c83ab148e11fc1e0842f14991bde37b8cd88bb7457c390937f069e2d9c3bf94e90e1e1d542a445458d5e2c340028e0b0bb6293c4f585451492088c35785a11c164ebc1af85e714a2083433d85bd0b76516437286e3120621545208a4d26de4ba43ee8c8b224629f22edc6af000a382c4aa85458bb6272c2d08e0b0a8a19ea4aac5a11c164ebc1af85e7041a19ec2de86e512063b9c974807f12a91dfe4a594e88e1f2da45b693690c12215c3bf88690def1c3c37b4b0d92ae4a4c08d8d24830352c4134926d04d60604a374b058b76179a4dacb3d13f22d0c5998a3d0e7e01fc8c78ebd053e3c4a4d4c45d148d04d609a82fa92af323c58549199e663e7414f902c85bf15b416f83a9823a0e54048846d05ad0b7e08e809111620ea41b382ff023a0244209840106ca363c14b840d07ce237444a800511a60d04236846b08b20b5c86e830f272e342448c82df0ce219a415582b9056e255a16fc11d00ee0b7a48ccf5f160a4f7ca0d843520f6421c84490832102407c2d8865113510ea608e809107ce103420983a9080233ec1ae82ff052e2c321d4c11d0122100444a800511a62464332866d06ba1a543358c3905ae190428d838f19d20ea44da4c398d2a33ca48cc11d012211ac48c811d01220d0403b846d08b20b7e16f8c3d0e7a30e463a8aac9873477c63b8c3902ee2922557c6bf0af233aa48cc11d11ba344c9cb811d0122104c46e8da1081a0f9c557891920b92abe7af90a708862aba63bd23313da324c5444aaf9e8223ac82e42df955e30fc16f8c769a270474048846d05ae234c337840111ba001433383b71242344c2ff82b70b1a20da689cd1305552c165828f5f283654926a2d40520ed33ce1db8cf29a6f0aec75a4d29a5ba2e5a613cc591b5a309a692d0711e163d02684c365008615ac15289871a11345e251905a9a27010c2b5889e92af0edc16282850d32255a684c0f7249d341e07b862a99fb01140e781cb0e6d33ee2698d8e97632ec46d68bc499e732dc1074ceb8de2248246bc8d71f5d2d4e5a9824698eb31d416f8c3a8e3707fc38d4ce998160a52301c72f0c05339617d93a50cb5279e01f91ce826b04d44f34cd3841205aa666c7330e4a1b3a662c7570ea619da1a1ca3f0686290a65ecc95088d32de132858c995f2cc48ef8b3c993f1c0437188c1088d1ade3318cfe89ef13dc35b45fd8cf64e942bc45f98bf217f264ac8c11abe1522647d21b147131f611391ca92db25b463e8355274131f69f18b6a983b252c1ae4c158cd6083a605c5ff0bf62482423c54906b91976423865c96a701045a94b0396062da25f4c70f248525164a28b6c95ff0a1457f4bd58d2a10ea5e6c57f0aee179a5c4cb6326d62d7a215c69d0d3e1a6421583e496a700e401e8f1e96972d2c9b34b51a2c62d2ea4b913c864b16041924b2396460d2451d4b49948e2d241a48b5e968f2d848ef8b848d9b166436649b5800a02244da8326961b4174a0d8faa960b4214a0d8fc4917b22f45674b038b9a2daa57fc265064d2be634c857c91bb00548bf48d7a0360c147b9471b83ee074a043c01b010d08662858218887b085c21e46e98dbe502a305c0050c1518a62ce88d689071d1c38d42ed80762372153c6e905d9024e1538092885f18a4217442d8cb2120a0d8c1b108592bbe002832695ab1d049544a9b806a4a92117c3a3045d10f629f843c8ae317d4a8e44898ae2122254ac21d17d129fe14f94ac94ef1a7c98d447b847a11ea21dd38d08750a260d5828894e32d9c59e834f149d0f0e5b183c316bd29be19d938d06d929b61aa8ac093f72e245b08355149127be5b38b9706aa293a464c8c91665198e331935721fd15f69c6857c9197232c4f78a73068629fa4f7c349069e2f52144c00505120e0a4f3c13903f927964d28b751b5a2d72176c2ed06fd278e5a58a48920f241c12940f1800a03c24f0c377063d25164a28a5493bb26644ee49df85d60df24eecb99149e2e145b393a315990bce7b78fab060a)) (q (ReplayFast.packedGroup 6 0x135426883de944f2df4a188a0291eb1a6447a49a3858a0b5a457c9a31709197628989948997095c541809b09961c7c32e462d94f22a14547862d15190bae5af821f2a1d0a9e15382eb115d26ce4d993e8838f10440e349d187de1db24d9cdbd21fd2506393872f0e6625024d7cb4114d60d545ef460f9366183a471cafb016e289a352c5ff06ee238c35249a58a322b324c1d4af0c820b124aacb5d16f62dd44e88a0081f3002c0fe80e901f200aa48dc5bb23d11de65ae89a5201d0a1e143837d04021a2a053c0a70ef1242630891130481188e00a92108af71a4c9a145538cb24ba2047c08f0aa615ea128c47104a1188625e86c88ae33b644c1903487ab245c225829b0d59094648482510c461a54974875507aa079c0bd91150ae21964320854906ee1884a3382aa8c43094431186950c422426128862325d20f540f3817b222a081c3aa94af0c820b141bb85488c470f541a189088c43032406b857c8ae3146c00286210c460062233c17511350f5632282510eaa1a8400282ff135e0f5497481e70d2a4b6c17281ff03ee081c3678315062613641f3846712aa15c45218a49149e46e4517446783a619542e98a7c87ab191412884671be61a841ea846d123646ea33fc1d70886074a1eac09b195619fc6f543cf879e0f5426c4ab580fe088c8a2926494c72edc8ef8bce88cf094423a80050cda26bc23386dd0da2298c484c6450c6a2422255c3770955255681590211fa23b4c7ce895507de505a484d02b20423b4c1f7890894c725144f189990dce251a4c4c9891dd9251e4a389fe94bb01fc5214a4193fe477c504498387d640f22e9d3311306328a047d039011e3b52128c46d04a2225c96d84df08cd0946322825108da18d427085d2910301fc440425188da138412849b3a1ea1fca4cfc207133d257e5cc91df16d924ce4af89b312662a424d9c353069e31024d3ce8703b50c46028831092bf2d045f2835514e524ce1a88ab4921340ac76990211fa200d4a714871961e4fdc58d44918fe612444844571934e3cc475b818b1eb9119e2b8864508ce020c164893324da21c4a15457188ce020c164926d0c8a18d414b93e120a23b648299035207a00d4a0985711f464624121457185460aa42b849338eaa1c848af8549069921c62338645010610642a7c2c924d911de17e933d29dd119e43889330eaa191436786930e42457c2a48ccd0106153c23b84672376152c5ec454f93c60d0c33689450d261d5416489990e7e144c2a78855103a257c8dd8bd908ba152a4afc41908c60f044a7cb4929ea4894591493390e2191444b846d28522f6422e84ac90e3020c32286350ba70a5c8288ce91db2414c7e990350b660aa4a0983ef0ba63e8c92f88708cab034c062857c8c4f4ba41a145038a0641721a1c3431659183630682428ae340d476c90531e7215c47f844b58b4e351a255c5ff0de1020e0418473095512b60398c7489570e9c04143f59ec63c7414e8f7482f3098ca57407587a201d2041c17901060fd412886270cde19b43338b1b14722c7458a8b210e92087c289937710b220e44199519161e0b640808dad136612ac1d790cb1a8e12b402989330316053478886cd229a1952255cb1117b20f04255818b030e45cc0a68f0f1e1212d455c8b1712be352a255c4ab08fe43ac6d48cea8def2c6c8ef8b0e84a30fd4041817905fe189c35087550e42457c3378da30a921a4434989b308ea18d476c94df07ce1bdc8a68b0d04a1189e0418b1b14722c7c9078b0e87eb172c04186270c8a253c1d78b11163628e458e821f0e920efc5208859101e0fd422f94de929f297422f8a5d0236191404185cb1482253a52ec64505b1290658d8b1d1626087c8f5494f94c2298c52e87490c3218f48f88886906f3e8ca0d90348c4f020c2e58b1b1472087c3228b1d26d2216c43d87e30c32116458944f789ee07f2041c083229a189c69247c58a8e0c9a313c4410107020c5268c7702f21f1441b8083149a31dc0418a4d22522d0a041c7c50d42020c3138d09129d20de33791251481189e76c90511fa619fc81a40838f8a189c0bc90270106349433690cd20e2244c973408382f2189c3e2912920ba3b9c04183e7179a3b9c82e83eb000a418c2dd8836810752bc15682ff1e623e44041810105b133ae22f8c75a5b60f746b785c3067920c6a878ac48f8b33cc67587c5020220c463a914d19f6253c4188c75229a1f140808cfb1a13504c7ed906f1dce41741f78d0899f73b648289053206a3f4c02e941329951f164188cf318ea189c16982ad19d6453467d87c5129f253c68947c5a7ae1f12689d0ad1e2642247f385971a111f16a09906f1fb63b9c98987c50ffa221482e4d09a00a221267dced920a240d43b88fd299e726a463acd2510622906220817905fe4f5ca1748318c4e17ac237862705b118c63188830927735c49b687c48c4f189c8a68c751a49189e31386451b461a543498a4112762a0c5ec8c8fa376409a520c6270c8a368c34a86930d2205e43378c750c6a3494128801114820f8c5ec91bb19d131d6322862702f219bc63a846d1a8d31d63138da30d2a1a4c348846d204e46ec63a8bd88c4f323c3138ceb949a31da313cc8f0c8a189c2368635229a33a49eb942899d33b64828903507de3f4c8288f3929ca40d2647c9a90c4d31de7a09071053a) (ReplayFast.packedGroup 6 0x5840b189a3050a0b1c9b38446850b0aac8bd92710b1e001400c868f05ae0a0c15b828500560c9c2e483d307b211f2347c2ab13461a3c22349a381b2530402980d90a6e20342d390cb27de11b423791e707ee44fc96389a305565334938858f000a19b48468c0b041e36ac15b858c93470aac858927105ae0adc19f8997912e0d9481348d586ce36ea3e2d1a524f11dd630d922e84eb09d41cd468b854a268a2c7c0d90b1d18361b3877506c9163e2d086450b1e4b4c3228dc10f8a09c4155858f29820b5c15c828319c21794a5a8005064a18340b1816121621a2a3e2cdc1055619142c794b5044e0b1c29b89d68b1f1d3c2c78227058e47822c7c6451b8209c43a7912f055653043e2800500320b5c93e8285056e0aec2c7820f0b0216ec2ee91850cda1b0c36089030c1a4ba42628627165e265c46a8c1b180e0b7480a48d5a3be306446a8c209b8344fca6047c58b460364205948f2981183638187010af21f1201ec03d0c19068e10081a30d150e3e320838e9b7725b46dac4db204d0e3e29b838e999b2094666438f85925334938838f0a3603646d5c1db05561f6414a401988e20062306c59d0c19243647785a9121914d638288ef0b520dba00ccdab0a6a0064a9a82d89b57006429a89698236076a395c45b2279006600c8dc50aba1d4c29a912f0e0a10dc37081d908b653da1edc00512d1006600c8dc50a6a03646d5428d85260a342bf85fb072a083a1d9c4ad19fd00662978dc50a6a00646d54387813234ba096c84d005a0e1a00cc47308b611ac6e28535018e5334938930f0032012c00284d106d613341d993c507b603fc2c588ee803314d43a987050dc23714a66917b24e20724239800508b611ac2ae84dd0cda00643608e5b26f204b4104872b07be0af42e44db180724d446944daba3ce111a6d3d32d24de33b26cdc11d010536260b1805692cf08040d389669b0f076c4bd8ab89b03447497f92ba89d706742754d7d90da020a6bcc4750121226e39f8d79113535ee42d81ed23d935e60f690b89aeb18d416c4d6f843601fc3a3835528c647da3cdc0e522321e6c3c34d6b9ad61d249bd4d6b972a1d0c5cb4d67a71a0ce432c832684fb17d413e46278c4e25b2697c03b1a5e49626adcb9916b22b347c38e4a859b4fd416648ff8d2623fa3bbc5a10eed265e824904e915f265c4574d598b760ffca694d5389421ed26a7c4a719dd352e29492f29a5300e41214d2580664d7a329c6c10822194a68bc64511e51a6e25d869a9803458c2234bb989c24e6426d498d931a41da539c4e11e2129a67ea8bbb177e14245dc4225844a29cc10e8be481e3089c0ec816102c603c24bdcf6f1e8206f483647158e2a482a112c21f044a29a245bd0ad18023d5a293c32f06ea07f20d9c8b712f606cc29346b99746477c5d444e59f8a3d54222909e89831ae426044ab89ca12ac10242618b660982192c325251903c607881ca943b28744bf496792ce0b12689c59d24020a3a684d08d0cf530066008fc699f711bc2d54cf38b7e0f8a600c445214102a605481fc86f7004c0da42d1a3be3002054c0a905a217fc1bd4ceb87be0f740089446943b287458148bd917a2b0a674d4bb21f1230e2538d1681e703cc4614bef8b4e523a56ccad917ba2fc48dc8bee99174f249d74b3ba06e17b47b34b398a4e3cac1f7897a91df15d447746b78d6e43e249fc45f22790dd60548375127e04d24cec5a71b0d25064a084cc91874ec44ce40ab827602ac27a88c285970b2c2f546eba5fe458c14986eb09f51aae2e686aa943b477c6944523837a148a46dc27511b5286e13a8a1d0436286a58cc5110a2e2e4250ec27511b62a4250cca191436142450e493796322c6c2848b20908b15fc13292f70526211246dc223126d0bd617a88da965f28f459b8b3916762cbc59e937f191527a64f48a3094f729ec5444c6b894640ca4d2c53d0a82150c6354997932e26945cc4c238cce177a133c2670875227e36c8c22827f0b1409f889e996f3eb480c83012051074e0e980ae980b3e943b6903691f3301447c462f8c5e32da5eac35b17a9111614f8444838f19140e3457b8eae15ea63ec0cd18f913e605584f8920b08f4482499b92fa266a481c6591205275600889d4920f4c5c483495192a212b2329c5a10ca52b5610e8ad48d4b1514352469981b24242174c2e90d320cf41db8844980b0d546024831959a20c456745918b22076263bc6231d4531d67b29029037a3cca620c0d700ad2ff64cf833a937726ec52c46a58d4a08121b0d43506c12f3e17c82f70272459a4b4cf1b216225a40ec49418e3e2502595ca3b16560d5459240af834a02ba22bca832166115a27bd23d20b912fe00a909c897b12fc25e84f6973f005417e4b4184462ff217ac39105e92cb6034840123a52b2e56588ae964f00448a04997932e22ba3a2c7450d4d2c8e11485332561275e0ec916513ad2c7e5cc8b6d173e483c52a4b17a8363c8a58ac0c501a600aa0e9c20103f2074a4d5c7d902d60db4098833e86f30e4c1ee89ab0a9635bc1ef858100da0de22e0c3c11985115e93682690b8201ac22b428786fa07fc14341cf83ee073a589c61b0c322c9a586c46b09b5073e4a084c88397073c0e581fc951b2bf44d990ea8fb3004c3ec437983fa0de409a4a8586da0cfa53ec6e329fd29e62358b7094d7))))) (q (q (q (ReplayFast.packedGroup 6 0x12e625c916a93570e4c61c49038b42240a153c23d054d254e9c68bfc899708e42654029805226aa310c62112a5183e2cd860e92c3169c4b0401f803e27522c8c0050b21268e2568d8e842f087c92642138426085410b89ec930324444c04983aa1e2f7a2e1c8c913c9131e26484c70b860f824b9c66f2195227e080889e8c6f017401a859b1bba0fbc2d987f529c647cc3d68d41217a18dc10d88931a1d24ee1f5893a92830a8c52648b3853e271a44fc3ef0b2e227a1e7c3cf1189071604c828f038a17cc14f8db10a22344a44fd1f3000e2a6a44ac04328ad20eea46881a906f10d485947c380be4d6c991477783b62ae23acc31b018205a400c8ce28e630dac4a04235846a4e122f0cb0d09b913fe8cc94b51369118e5368ad088031d64979428ba4e245ec10740898802440c145808888030eac881828b0136095c39a820b0d161104128428b81a20eaa138c6c10eed02268c08087808a0474048808904e20eac043828a84e309c489f82ab039a07241d4c3a90e6109c602282a504e20474858919508020cde406833688030a940248271023a234c412809108020f9c8588297008a1164223913d08c613fc8af8897204d118e89f927724c6514c17f8897106d0a2e022811d112a465404882711e3601242c394af08c60a2c60044639e36161c16c846305262034a4b913d088d161e4c182d884e3161c08e827119f9161e89f84750122225467e83950e660e441d5809505560a542bb85870ce617843608ccc8f3f1f0c68747398a5a076a38fc03b19911b36253869d807e05748a783ba8d1f12fc9f284e12122019403182290f650e6644f83988c231414a948b928b9f35d42e745f185764e52175c47505d6290a2f4c5e924a22af22f4c14b27690bae5b482eb16cd163e32285a51189159e348869d06c50bd638f833105e914be370926a89d705dc109850f09d605343cf40bfa2161efc3c187b7100200e42f98099084a480c05f84e3266d14862c0857f1166157c29286f082bf0c1c0af406780ce43ea0b2c16518ed119e090816c87a72c9c90943cf8822020a1e4c5a51609068611b824b04920a0c0d08afe871f0ab467c41dd8b4a16ec20185e883b32e845d28bab175228442338a56825b081436e929503b9025606c89a301a6025481d8f3d0076163c82b83d3052e06dc09681d90ffe1e143e088b51fea0a8c7d385371cfa076c7188edc83b3034c2c789a3012a40ec4b98def20ae275c1e98005003237743f98edd07ce0fa498490411a7613841c7847d165a0f3c60a412da07600ec4b98101017a1e143ff811d26421fca04ac0d307a6268c2c782970de606dc09690390b2a036479a83c905463e7c297812d01a6268c06c8f35036e1bcc1e9858f207216541e482a31f3e00e41c7852107ce275c14b801903b21efc04a87ba8a4304b406989a301b23cd42c790390b2a0f4c14b86f3036e0f2415185211f3e14be08086cc87933cd414b82ab1fda4c241e48da68a430f4c06989d7025a036429089a31e6a163c81c8595052e006437981b7054607641c78f9f0f7e1eec01c80958f0621d405f8613012a02642f790310a6e11f4a609271216248e4537452193463cd42c790390b2a0a5c37981b70a42184c67686110ace3fb431b85370546104c1fe81db1f3e3b5481781410d9a39f408294a700be1edc692875f26fa0f2a290c9a31e6a0a5c0db887710f21e0c3e081d905563fb4984932d079300bc76a41d993460a5c1518d291f3d04b606c80d30b1e25cc4eb829700321bcc0db812d1e7600ec34790471b4e3fcc29b8601015a49c48bd90b103b641540ec87f50ffe1fec3fc875f0f0a213443a80bf017a184c00385670be21484537858f20aa1bcc0db84e3181e44bca4c851f263e1ce441d83c9207d14864eb853703b642c493880ad0c02163c00c83e709c21d3c8978a6e83b300ec6f58dfd0fe612841f3904d09c24c3c37186dc825b04b46e082aa825b034c2c7897313ae0a5c37981b703b2184c43b87fd1bba04b434788251d2504b60ec853713ae034c1e9858f000a0064938917b299a42c40ed87d90a5e4c3c5dc866b041e15fc2908a6f025a1284821452f93ae0f4c9bc87d901a6268c2c78005052e1bcc607949924c6043c98f802d011e299a0ecc5f10be617bc2b380d30b1e25cc4eb83d31346001414b80190de606dc597853724e242c40ed85210fb24de4250852f14de138c60781a9225e526493b9263021e076439c931f095e00b4028808f04221fcc3fa87ff0ff61fe43af87850f82213443a851f0c224da442d878d17b63cdc9918e9297b734bc05e800701be043441d83cd1cfa3e82297c52f261e410a597c5f30bde04b429b852193ae034c1e989a30b1e001414b801924e242c40ed9045015a29bc9bc8c0f2932498c087931f00a2023c602412d81a6163c4b989d707a6268c00c850524e242c40ed87d9025a29bc223412d8de606dc2718c0f0a4204b49314a6fa61e44f48ec8bb908b21334a7c49d781a6409a347c099219249bc92c465587fa1382258c82504a1034e06983d306850f665ed921517c5034e1e9896d07a6001434a866b0cca0f6437286e10e020dbc32a82650d1e1f64258913f14de034c6d546558d2a195485881e68d1f076c8cd932f071e0b5a1ecc74f26310f4e29b8285aa6a036429b8315063a0aac96386710cd2) (q (ReplayFast.packedGroup 6 0x143e04081c9136e07340054501810208ec4a544ed81024e9432144b3840e4f9a053c081014e0a52248c21b24750fd613294ae84cf171413340ff81024de407f8cd2879f2c0c5ae43c988be32521d5d4010b9a1c520a5c14b02090e3e33484ec86b317343e2429b810217f213dc12506061b320eec65718f5071e0408aaf0ced04160828f5d00ee3da47ba8441086610fc78e8f6d038a3dc2082c10500ee3da42048f6e820b01dc2d58f688153166c3e4888280ef01dc75388251edd01de1d78077038e3d7405483e707d60fbc7b58f6f1ee607742c78251079102a67ba859b06b23c7444287f910ea1ffc3c287f510021d7c05480351a3e348c13d8f6d0be6026421180bb0a2643242128d2f01ca1864082873d0a22067436b81c10f421e9c40e88410ede219443d8cc3233e12cc991863c84f73dd42cd83591e3a22143fc88750ffe1e143fa875f105a02a40e38f5d006a106c14d8f6112823d8c13d910726ea33b415680e30c36400c39e926d056a3dac3e78d3126690a6e14d8f730c8a01747ba859b110a1ffc3bd8035010a27b47b287b90d8223ca14dcf750b3622143fb87630fea42f40e3829b1eb90d660e380a51eb90a6e2d990051a1e45847b283210d420c641b140a9838e3d740548941014a0fd2054cf6101520d6414d8f7286b300d457f429b9ec202a414b81c71eba01dc1d78b2704a2020c2088b768153017414b81c71eba3dd42cd80a90c6a22143fa90bd05363d941ac8f731ede169416982ad04be1044a3d429b80ba0a5c0548b271ee60e3c16941c7838e3dcc6ee87f70ec60fbc79882ff1eea0eac14d8f63052e23ac78e8035015218dc7b082b710a60b4c31a84910bae1bcc35086748757071c4e88f72838f071c7b7420b810226f20e3c20b00ee3dd42cd8645038e10447b285a10d820f3c2f18f610b7601747b583eb1b4a3cc43d687f5068a494a105c2971ede1db41f383eb12363daa054cf7502020eac14b85011ed2166c2878f5d023a3a9c05485a31ed502a6040811d1d4e0eac163850f1eba3dd42808f690b360a5c23a810124da3d845e583e707de3dbc08f8113117e3dcc47985bb179a1b1c35a929f041602a22d1c3eb1159143e2808f6908ea04742878ea687f7168c2dd83fb0bcd14062808f7308ea183c2f586c11edd183e280840b1ee5140667d83ab052e04047ae811d1d4e39f401987bf08661e0c7b680bb02363c721d5c4750a023da408e8ea70756143e1e4811b1e3a3dd42cd81010a1e2a6c1fa89411ec201749e3450f82023dd400393c687930f9c1f783eb1ee60f247b543ab823a3a9c2808f690a1e0f9c1f783eb1ee63dac2d083aa8a1f3dd408d8f1d1eba14044758f688a03140408d8f1d023a3a9c01781011eea11cc219843f1eda3dc40ed809901762ae43be880123ba142c2878bc48a03046c78e8f75053e33ec7ae43ab88ea2c121cac6c101050e4e1a78bac872316ac18f422f84361e7495f420b8c825082101c5b30f3d07ee7e691591fc1075e524809b945e054c51e40818e8a07ec101850103ae14041d5829717b6082c117860f01020e4439283930e66384c396898b0d9e169c1ca90cb115e00549a7866505fa0d0c6db8d4d1bd6347404d8caa8e5b183c1ca89cc8a03183c5f78080872b0e5445c422f8c1e16ac040409b9cfa1edc4138081013610cc04085a70c1e351c68590cb002a1cb41018d030a023ee468284a32605026e09283051cfa1efc3c985990102183c2d390cb002a00cc04d805d0e5a080c11787351cca14040de8fb902ba128c72e4745887e020239ac433010105660c581bd02b10e8e1d1809925111a1647c8a7b154d183e04084091c15084e10989f313d1095e342874483bf167c01d82430f7e1ff46fe87bb10ea1e0c3db882d03be2cbc45a4089882612fa040c3ab17b6386c04082971be6022412b420b84164e7212bccb307de1db46a8420b8d8a382a044d30b055233d414b80891956227c105408981360d64659408197b637cc0408e1b0552011c151829719ea367c12b8e2081030b7c705829701020e541c880b105564d9c3078e211baa35446ff8d21038a0c1c0448e128c1f388416f839125b237546a88dff1b720c040e28e131c1602262ac80be810333d4044808084af04742fa803b072a0b5c31a860f07ce0fa46538df8841700ec04d82570e6a082c57f863514d92f6e7058bab8d82345a5d0c12502a92cbe10a910704f634ac45a8ced0a321cf48da92df2259153e32b931e8963153c2584b2d89764e5a593c31902dd2b465688f7491cf0c644734b0d882238da57fc3ef29c52b467a381bd20e929be83981bd1e8900c601b8031007e3a5a536c2d7058a0a8c16c4a1b808e01a4882428788da35e20d5c1ab050d2846151916283330e840cc49ed9ee6071c7b749e599b2182439e91908eff1dfc62f4775843e1dd24efc35b03cd06e61b7870480b7025c2cd839f0bea06ec0dc802f14ce183c4428a9b0e7a1fd4081882d04f6186c31e888703e6048c02d94aa93af0cb421648bb8632093200fc01b003d17ee25388ba846b0e9411a41c58b3a07122f8c5fb0be1144e2cd9108842f144c10b42f58e5e0bd24eaca251af909b6035826c81a70d0406941ab8356277a46dca1b0a9a236a06dc04b01b61ece0e680890f650596044816485d308f417444918b2a1242217c5a1085d) (ReplayFast.packedGroup 6 0x1241d785430e4a305c235847306921c5c6294725808a198c18d851f01d61b3487c8049075e1c442a181eb15aa1ee4570846b08e60d2438bd2b912391b36388854303d615046318af5185e2a8456a8c6c8cc705a421a851f26f2198c662804500920ebc2a1854100324bcc33b94cf09a213543ac865315421f642188c4b17ea11cca4c92b9143e53b4047807f0d5a0c046544663998a1c9433b8a6b25e605a228fc51f0a8614f45bf451f8852050429f81e503de07c429e845908be3174514818d1561011621a87c725b2011418a853f0a82203400880130d9a1c5c97f86630a3e316a38bc7c7062a196438b854303ca07bc386853d22e24c3c279842911e6313c5f68cc50cb64e4c54c93b718a11b36235831508b20b6c0a085430e1a14f45fb846f144630c4a2087eb0fae2a941a78308808b10d496c83150f8e14fc2a0853d008a4bfc40680130cc6116c2278cff1905198e2a1853f0a8214f42188c6f18d24a5426890ea808b10d498784f30852011478d831502d1011618a8169101a011418a86630f8e19648b8818303fa0f9c2a1853d104208a4552847d1862288c5fb807f13860d3c6688ce31959147e2278cfe881b33dc024803b07d21e8213bc2770d99012667b840d1bea147c219881700920f9c5f7884f1a6634fc3ce85ab1a21213e1f3843f12c2214c456884f0b5635b444c8d60915b3a2444c8e6c909f14fc29e879d115a399c3df81bd109e14724b0c5a707ce16ac865801512c2399c6b6879d1d11258625189611372195c8b689bd0976262c1f694910f3a331a4dece610f3a3a024dcce5f0f3a39e24c5ce590f3a39224b0cc9d1ad235941f6865722da12ec6ae481787ce39a4745879d0b5635ca28fcdf50866388c6fa840d19ee0f9c5f7843f1c0216ac2a1853f0a7a108c3ce88171a2235b442681bd0a3e1bcc3298d689297128ca3a45298a5206a411481d4881b10346fa48b5889e111a206c40d087e076c45a492fa8f2438c9a448b599ee10fc45a87b9037a38523dcc5430a7a1ee4235845915ed22d6497843f0866150c69c8d3f1a6651e440988030f6634b41fb87b911e616ac28c8d110b3a22d2497c92f00923262497c43f0092335c0de87b9081233423dcc5430a7a2bb422d8af08923113c5b7440d99ee10346fa83f717dd10362a1853f0a7a124471491e717de3964219843f08d61164205840d1c9231bc4d28e55198251e48ff8d8f10364b6460f8c130f82370c45682dd1aba0c745fb4491925e12443dc880b0f82252c72147b98a8615043d983c71976016402287b8929724bc89f828f1aad1246497894b1c8638fc2ca913f1aae00e414f84911c5a360a4a5c92f1c7e4d3440587c11976390c456913f1aad24be8f38bef0866102c206892b100a2054a3c8e6092574d343d98cda92431bcc33b44938b760ffc9a9412b8ca204ac249484b8a7e14f4253803f0b36212a486c805102a51f226bc4bb04ee175c26b490b87d220244dc47b38a8615049474065a8fa38ba031c06500c61eca47cd47d1022222a479c5430a7a316422d8c4891e3150c2a09358916b0a7c65f48998132150c29f9473113102ae25d844f07be2694055855d00151b1e3639180915b0a7c73e47a190121e8244fce3f07da32ea44cc53f0a7a51da429c53f0a7a331ca438cd6907751e440890fc901344449a647c987d24d323e2c03b0f411ee620a90f68f43166c3f9479f8a86150402f83eb078d1e762a1883b084512462d885430a820184121880907990b8e191830105c5063603f8491246206323c9c343200e25b2105c20b0ced152e3c983dd0a96069c8a5410b8442042a0e3d4cf038d1e4e00583de8e8b1fc4a20419380fe086c42c885b0f321e340c9873783da1242169c46d05a51cd622084188e672ab4a4d8afa84f32d842398475170e29245c2821d23f21fbc42e827880eb098c03a4325858e020a105c3250ea2082a297c6450d8617aa0dac1b508d614bc36184710bd514be3a98531036a11ac2d380050a5e1ccc36084dd25b616f40dc47338a621d4c2af847103ee2314478452f803214c40da844108d62fbc92584710a5e4c142d5834318ea1cca297c66d0bd5073e009852e836b06d423585aa836b11041d385310ea61c1437080eb2492492c2d3800500320aac33e846b08b6432c0098015036a14bc7dc82b70b921ec439a81cf0abd1cd62ae865e8e674fb455e472d8c2633b42f9900c8b9349c42e481b88e4b00640b443a788e60e9a38acb8716c2289c5b846dda8622cd2040c08119a51a3e040868e8517020414546cf81022432096c081025903c604080f08ca7020432946cd810233ca293c0810a4d0dd604083748983020426044ab810212aa165c08105951a9604086a4897b020425e41cb8102072a310c0810c4103e604080f88d9302044b0442f810210ba09ac08102691b1e0408cfc8d6b02046054669810233922fcc0810bf1197e040890a8cb7020449546438102248230ac08111310466040811881d30204074400b8102002a307c0810e6d17f6040865e8b7f02042df45d781021b722e2c0810d91169604086148b47020432d409f8102027a2bcc0810af1152e040854a8a8f02042a34137810204da240c0810901083e040820e841b0204106420981020822102c081040907f604081fc8b1f02044974513885242ca288c4f1088d))) (q (q (ReplayFast.packedGroup 6 0x7ac00384371c8638bca3e8813100623c49a68d831b1638fa043c131000e054c2cb87c9224e021a0a9c00702a620143af88150fea36940f7827f1ae634f4026831d24c509fe0f78da50cae1b0494682a128fa09fa150cd3f063a35da13fcda503e2358489f8d3283e310dc00341ef8a8614fca7385630b36107c00384371cd9054e00385430a820f1c02c840f0a8615041e285ad125610448f44131800e150c2a085930b4216a4043892b078e104c02c90fa810f001c3af80010fea369421b8d608007001c2208003010e04c46934087810e000c71b94751052200c0a980031c6e0f9c58684131255054e4788d83031a16840a9418d91e2360c00385431c7e34c42b58cba810f000c0988087094638f40b5c443000d04c60018e37000e04c40958829100623c46c1816b031a32ea0b5c5430a82017c3d99323079a0f9c71f85ad23d104c60a08dbf026205aa0f5c441000d07966878d1482d7001c043804b02d60c542208dbe810f001c2208d268007001c00184a1010e05762218e7a810f000c25084a5010e04ac414880302b9021e043879f0ebe1fd46ee800703ca110c7428dcd0b421b045e941e59a7a34e420886c12675021e0f5800703ca001c08b8413097e021a0f5c0070886335a0f2c4431a71059e4068dce8093001c3608417023a1a3a001c0030fea1d7c413879f11e21f24a3a81e4800714fc2a08049091a122c00185650775021e00380430eb2021c0b340499052200c3cf88f100921f240f2c04502bb1f24478800702ba079436084171b1604743478d1483cb001c69e8d93031b045c6a4415d91e21e7c650815d19b60fa449540499052200c478879f121601140248cdb194205762d0841102a71b048d44049807e20a440180488173019c6c94049882623c4003806711163652022c00719a2363473f841500cd001e0c68435008a001c69a8153000e0d240228cf70a86116c024852902ba2bca024c1530172001c0c68cf70e5601240aec1bd1cf501261a4804919ee37f43fd884d0a7e14f428e82ed1b5d02e67408007869233dc024803b0a7e14f470a8007017206f428e8849109a209c3fd894b1bfa0ed41f3818d1cb202ac73c40b9831a01140248d2d07fa53642108d151a7e326431b891b1a79001e67b8049008a0ec40038d3d1a7e37f420687f4800f33dc024803b0e321c442a1853f03d607940f781f10a8214f40de851d10922144426882d0ebe1e543c287fb0f3e23c46fe87b521fa0ed42b18561079a001c0049259017205740ab810d0f161e1c3c487990f9e1f743e692bf056a0c0c1b8827f0541108620981530ab60634227806923a6443c535865b0af231943718672881b1d7c3cf88f11932362c68a43b18092165c67b803b07d220243f94349808a01241d7949c831b06341a44271894a51d20c6c1530ab238320a9c1530a7e14f45c841538a7a2e14210852b086a01140248cf702a634cc69f84d30f3a34d468886531a7a10341f78d2d143632620a9c153009212947034153884214ac21a818d0a86150429e847f0852054c5808af70f722bec584849508ba2c1c36682710e45054e210852b086a141467b804900761c64388870d0a7a054ca458c8108ba31fc37c88a110f6380447c883b0b2e18e20a9c045009201dc2a1853d029a2a94024815319ee198c1d88429084213c432b852b086a141438c87110a7a117c22e80050e721c5c05b8a2d13ca28aa38bc5050e4a1c5a39cc5a90ce611a42eb8e0c8e4b13c40228049075e33dc5a989bd0f6e09c440094791cda39a42068e4908a612ec2eb84dc8e2f33dc024803b0e22150c0f281f10e1a35846b48d7728be09c465f8d730df20fbc87346638852108421a853d09a6053454e4429884214ac0c68045009233dc388854303d60794386853d07ce116423787b918ce31c4511950d016e506c2148e0c89a701140248cf71a6634fc2cd9484885314f42a18c67134a134c5529341029a16a46884421809201141d7844708525274a45418d831a117422c81b700920ebc29f85410a7a198c21a852d0a6e10846418c85190e31e438b84a50d9a194c3918e8b29260fa425d8e588e4733dc024803b0c1224bc7348e5f081a434a366ccf7009200ec74086cd1cc11c5e0228cf7009200ec6998d3f0d9b18244974663831a01241d7853f0a7a111c2e2c4291721149634986bd0b8a133224ac04500920ebc69f9493092a3a0459686531cb2147e1f48e8a831b14fc29e854318de1ce4022c04500920ebc223851f031a198c29e85251599198e29684468a4b063429585050a3e050438881eb03ca1c3429e81c10f52228c37c8b98831b063429f853d0a3e150c22c8c6e831b14fc29e851f1562150c637814103ca07bc0f88c5d08be0634514451f8a8614fc235845b08e6147c2ac85250a662a8c6268a210e4601fc95c8cd08a3f01141a4c049075e111a022c51f08b6147c0a0866306360c741a480eb1c561b3402287231ab215ec4c2846b07c1011628f8663063a0d24715872300891b36388854303d60794386854118c62bd43d58c6c8693150c29f872b1e5a0aac5e040458a3e198c18d80450a8603ac36690f90e2e2a7c6168c110692375a38bc51f01d60504388854303d6079438687250e2e2b8c3d58c368e4b1c442a181eb03ca1c3451987ab15511c5e02286630636147c07586cd21f2) (ReplayFast.packedGroup 6 0x16c29b926680b7041ca60805b020e1d3c33687d90a6e1c140888bef08de22c2088c7af193d016e02d8094820f016c0838095039a07240888115090104460e6804b0cda020c360800705b204440404107820e15ac02d8095023604aa083c10700b60014332866b022e02540958475295e0edc387412b872a001c16c4117820e016c04a81150a6e16242c34107800a19ac1528ca30afe14dc145405b8d861acc3a780050cca19ac336805b020e001c08b83b7041e174c1ae82650e1d045e02d94ae820f016ca5786b3000a1994335866d0e9e0edc102820f0e02076c96c87d9108a0d7202dc6b3000a1994335866d0e9e036408383b7040a083c1ae870104ca016a083c0d90cda03fc89f87d905561ad414a40ff81b2530202dc1db21624b6419f40018002016a07cc00121ad03b600094c481cf000408340d58002485a05cc00103e502ae000876e810b0004432404f88de2fba01ec27f0ced001e3aa8475000a1994336866b072e00f436286b30c861c04371804f000e012c0b287d9261e4de40e689db08da117407f808107be0af42e4400788ea19ac0028665072e00f4359804f0cda190c3628701010a081c2c480ed0c4611b422e86e9000e131c1ef40858cd6199401e86b3009e19b423a8005072e1d54107851b0ba6001c2e38586800f001c107407185e632ba027c66b000a199416482a9052e0e5c01e86b30c86146c36287010cda1a8416f835d14ee29f42368d47009e2f6406c8169020a274c4618b70809f11c423a866d0cd61d540028665007a1b14359839706ba146c1648a7708da0364115845d06f100f6336804f22be110401e84b1104a0254236806582d20414488930c807b013c23a80050cd60dbc3328397007a15ac44a858c807b19ac002804f08820dbc12883f50cda19ac3aa80050cca0e5c02787010882454437287270ba60dbc12885c7179e019400c86e30de618d423680d5018e01c401e930f11fe53e201ec97d08961ab41ea8927122e17d401e4071811e263c4e040658dc611d4097862308e211b47dc891115b232dc08288c31229013e33586650eaa00141cb8205088649c2004cef11e1e129c7574007a95e18bc1ae40038b4215e419340018002124c0014001800237ea001c0011bf6019408b818d000e013c03880091cfe379c6b48e6f02be34d402580031cf6074420293f905fe37246cb882f0255000e7378de702be34d41f784a100050026038804f00ca150c0b580ab00123a1473a84a1010a39a42278b7c810b001c08b8ded02be34f402582cf02cd0026055816b07fa01c40278065022e150c1f784910012399c07c8e8880130fbc01a85430a7e150405c84a1114e21bc3fa87ff0fee2004413877b0ec61234245800d001215bc2b48085084e45841a98dde8173397c07c8e78815705ac1fe8071009e045c0c680070a8614fc2a08d731aca35b41f7815d094234440258c491342315462b83d7089e06b2038c04f022e06342a080711ad202ac6b94071809e019408b854100e2379c6f680ab87fa12ec1f78b7280e301c45968e0c80e3013c08b8133027a01c46cb8f310f7a0fbc3ed8e7f1a7a373c3cb80ab031633c46c94071860e0c0468d406580e2013e032804f1be902ae0b583fd0cae12ec59680ab092e007409d91e5130a0f8a027c007009e0fe49224071822e063400380711cfe35a405c8e6f02ba34d418d80e70942101473d40e79cde057469a83ef000502e600380b91a6a012c07340b9800e02e4453886f0fea0bfc18290bd1b92447444483211a1e3632038c6c507fa05ac3ac80711d0a34f409881531ce904c60c68d7304e21da43fd8d5280e30ff43ac816b0d8a045c0f2813102ba34e425080708263045c1f7813083cb0ff40a9c4bb09b9045e65a8153000e00047268117192d054e0a98006831b0294003415d894a46b44534153822e225207cd51f102251f2038c53f0a82229c3fa90bd104e123409581211a3610b4190832d03c901262d085bb19710116038801d009607240e680f88007165c01a83b90ff621343fa8827000e14fc2a0853d10de0bfc703848d02423a8c99381b70a3a3852000c045000601240f583c117b200044954087863653aa000c0870092001c21b800081cf04cca88400381ce001c0218087008a01240018e6f1cfe34d43e492b5101635a43e0926305fe3662073c087008a01240038e7f121602e6253815c810f0124032c1eb1c6d011602481eb1c6e001c21b8049008a201440a8e8128fa3982000ce61100a20542a1853f0002158c20f40458b9601243cf88f10089012603280b90ca61bcc003853f0a7a110c04381ef1d12362c0248d951a7e23c425380e7100d021e0038443010e01941f580b90ca61bcc0f883e70b36054c0c688f1100a2054a3e8cc71cce01244258d32831b32846c88049109634520a9c6c10b42362c2de8cc70bc618d4863406581721b0404383e70b4207ac0328813100623c48d48d828173021c05c81eb02a502e60f881eb017238bc486818c8173001c04382a103e20f9c1f48e6928fa204c40188f101710a8615083e907d6336a150c1eb113d09fe00c84e083df07ac721808707d6337a0a9c51f1c85021e00181eb010e38cc098c00703e2397c73c8131014a3592098d47d10223692043c1eb010e04c465d87b3100a2054032c007086e01947214131810e)) (q (ReplayFast.packedGroup 6 0x101609586768807360421843f98df21d1445241bd816206f21fbc6ed11f906661188198834707fc0d1408f8b0a023a0c4c31903110fd631f85f083eb08040fa43ef8d160b6211bc2370a690fae1d087c287d352cc27f428d846e1b3a11dc23b05190f8e39784c087af088c36d43cd8e3a14820d1c1a503450f161a0862683430c640d040f181e247221bac4bd0b1d07d60fa837482ef29545078b8302ee2e3a1cec3c7172e11ac5b58a53043a0f145cd874b073a0f345bc43d597d2507a1e6cb6b078a2e6c3a583c7172e11cc22d8a0d19ce2e021e2c3c7078909d63a691a310c21fc42a6827480eb060c03a43c7a7ee2daa1e2c471172d08be03f953303da08ba1ddca51141601fc5bb43b78e7e4bba1dace4b250e06fa0d3c1a705ca22aa0a9c11d064901de74a8eb7053e3bb2031c30700ed010e021815300c60d4a1c2c273055509962f98384811f15d42bf8265136900d644b808e805f00d46468eb9005e3c921d8c47917650ea62ba85810d2234221cbc169044e02020b6c46f0686225c336847308ea4cac068811d020205b20e1c1c307d612a20b6c8af2376266451b936910aa20744a783c116260d0c17f922f07d20fb40b6843f122105b677985ab086605b475f43958d2a15f21c9c4df204d0e0e276849c826f4e0c09b42cf859e218a1bcc64705b1064e39f82ff06f2255c0c9437985fe255c1bc8819161d0de61bc8bb508ea284a1bcd3a906f1064e0c992ee86f3285423a8bc686e32efc5dd937317590dbe3a094952a5106f60a08505037a1dda1a9c005231a028c0e481cd120a00ac3b082b904110d3639088968693180c4a9433f91b2406a198c6bd0e064d02197c0411115045e0998657022d08e62dd8238864f079c1a142fb9516041217cc4e1204d0bde5fb863b17fd0bce0b48a8b1ec9068613181a085df0a8c3e942cf8d021b4c39d808511190ac659d85ed18d50a861249466852b144c23e423988064a7a105c5bd047210bc105428b8866106213fc4d1115109c656e81690209094e8d78a65059a2aca11ec115075108ae60e836684070bec3c941fb871a0e241c58c0283e7291c5228a3b1496207c51f41f1855a52ba0f7c6af0bf2000a01ac03b006a010474741eb86a630d20bcc62d1491034e02d834101a6225c4b68537289a49c40bc843b018e42c40ed8315067507963808703040905e6008801b02f215f20bbc177043601fc3cd41d999b221fc8bc41d789364b6c88e41b99d5e45cc784416d9e0a3c5c2228e9c822f01442d4831d29da045c0b641af906e11f20d6cb75235e2d720b5c4730b6e11d4a1181ad023606bc2f88efd02d6047404183410ded06be0b59402835b11d4158416b88be11d41638c8a80cf131432b936e801317a40eb4007800e0a1c2208066800f0024220847108da191414386c517b2001c23a895480cf019c128416784c62f52033c46d0c8a11c4004844100ce2602085cba50726296a038c695069901163a3810a801306b4362844108861174238846d035a06bc00e8ccb00e61d54002863502ce05ac022866f072e190c00485ad07ba23b430e8fb8808b110422e846d00e605ac00381ad0d661d540b38443086e11c40d7801d003611d41a0800528ce533ca61867b07ba512c8ff911515fa01c406c8045052606e2038c4410886117421b847108da06b40d7801d0d6601cc0b580070eaa059c33d94c307ba512c8ff911528ce0d04751807083732d0c17981d8835f332c31a8d5507c216b43628007298600261a086a105fe0c6c18c8fb712fe2d1c48f80091f12174442f41ad88da1174039844108ea2254128418d8c8208120b5c6c3080e09420b3c5790cae18949fe415f9d363c0c75e8f13038a3c3a0a9c0a3258503d687a862881e70c3c1b3830f0cb219ac35980f506ba0cbc0af80f3002a04e41298119055503ce187815f1366196433586b301ea0d7419686c5151a0cbc19081530e9e016c46f82df068208f4379911506d21b941c18dbd040a1c140fa8201035e11a428280f30bde046c14b81690d420aac1298011005a3c849ee8bd908e6309c853941314ce3bc40b38fe281e711a46af850506420a5c3798fcb01e600b45ec841902d21a842398c27214e504c396887310ee20b43fe87f31de207ec0b3c203210d057e18786590cd61acc07a835d065a0b1c02d81690e9e054c16f823d05461ad4152832700ae057488a86e508f616fc9e7415d80460bbc14a40f58e9e08f40ae832d295e044407a8549058a1b949e9828c82bb0be45e780230d49054e18788df133a1d3c1ae815306620c3c2d390cb002a4454372815c82a70cb4198815302bb081421f917a82a7169c11e87290e020fdc2e4413ba952020a098c5a10a8e179a095c05b0cb204ac2d086710b4e16a409892d921fe0bec17b813b0a6e15dc011817b012a0a4c00c927103b60cf42b582d9177211b422e8951204e2d0c5ec8bbc827704ac338805b06cd04c60d392750256169c338805b0cb2183400c809511aa0b64a5782b704a24b6c46e82f8825704ac3a8805b003214dc93889c324ce4b64849858902624c1499e91c3061e008c04a86a511ba161c0418a83282904c629b812b0ea2499c96c90930cb208f493881b900b619e4187833d012a0fd2095c05b0cb219e4187809505b1045e02d867882230ab404683b6820f004c680405b8e9e) (ReplayFast.packedGroup 6 0x17749cf83130cb2140445f94ae80af0204357938d17560234a5886bb0b42172c8d988c50bce04c45e6835f01064ba419e85bb03fe05fc0bd809101fa0c4c33682e5062a4e5c37882d70186472402b8395117206c451b8505013d03f604085a1118a179c97486bb0262240c37294c2813f0ca42818253150d024635780810b42231419e817b02fe4ba45d591b301061aec098938d011a0244481915306ee107c16b409197de02042d088c525d22eac8d980830d7604c40468313139e513c0099257117d023635786bb01022eac2d0809101fa08342bc808d236623142f38bcd01060c94974833d0b7607dc10382c50502240c33686f1079a0a52046c091011a027a07ec111057e154a046c08117561abc1b0853b01061774156808d01ae03242be8167057e10ba04fc09111a6177404f80811756020c07e82ad011a168432c85010bbe044415583f70bb103f60408bab0106177404f85a10d5e0ab4046820f0d760ce480382bf0bfa267c2bc82a10555027e156808d0d5e1aec04085a103de17e415f8d6681230ab4046809f0122259410682c1057e08041a1842c8123234c5d5808101221aec04180fd057e17f4a368579003a0bf410582ab0d320c7a07ec5a10d5e0ab4046809f0bba083c04886bb01022eac1e280dd040e03f415c82c1041a15e421786d10c3a054c26484770829054e5d5808102a6020c15580b103f6172c216894503222d244a3873d0c32333c07c8b630d1a2d121e2c0811756027c10082a78686409a100c2ad011a199c61185010c55027e0408bab2366020c2d088c5118e024404f8281058a080421680811756020c45587c7050216841a182a718825144155409f975646cc2d085e70b760d7c04f82fd002a513c0bcc42d0a0646ea04fc081236616844628091081a16842f385bb01022eac8dd83c5063e2fbc281409181022eac2d089d505460b1c0488179284a23142f38a6d0b76081c21691bb013e0924a27850283730c4c483417997562754151913f010205e421482070582409c156808d0bba1684106861d0d7615e43578bab13aa020404f8313049204fc24b83ff00cd05e62d086af055a02342ee820f1756275415182c7012244fc35d808128da0afc25b801d041a15e4200861d093e10b44f18179081606e20bcd13f085a04144a2818b0816278c0bc846b118646bc4cc442d81021032214c2ad011a02045d585a1058a18ac0888c230cb20f148134091855a0234048876b2612011c46e8d071845083e3328111041d10863df824681031b0c210808108de14ba040c64511be0c6c187852f000a1b0c2d091990bca33842dc82df06ca0b5c16c8081040e0fbc1628283150a102c02b442784364a12210c31906cd107e06182aa88331c0c33b42b185623d92207c619081d105e30c90d524191056987831e881f1d0c31e440d9756409a203c96d072510064b2915e87f3461c0c8414b82d2052a1f2c22324ca35ec49143bb843e48ba193c4bb064d0e16014816486171b2c3ad430989ee46f49eb42bd857a0dd2178c62109e62fca0ebc31303ad09d62d483131d9d069e10081f90c1d06567968b1b14722c2c5908193162106465b4827514a22e1c0c88b4f02ea069c59f81510e822a520c8c275170e069c59f8a5102a20f94505821b16d21d04967834f0fd61f5c18482db03220e741b393b921f22e320c8c3e5170e294413a81a7167e2da40ca8acf259e1fac3cc834f070a05441fc84d5077606420cac34f02a24b3c3f587d706161fa443487ef0f521d0428c82f1032a100444e43f9870a1d5c5288275034e2cfc5b492cf0fd221a497e8d4b0c210e1613a8385170d069e0d383e505b1069e52881a7169e05d45b4932b04ea29445c383e51416086c44887ef10ba085c5ca8741081a48a20d3cb8704ea069c1c2cb9525962da20d3c385159e09d41f28a0b16d21d040d38b5b0db20fe413a8b870a1a1c1c5c941a7870a2b3c1f281a705ad0e165288b8704ea0f945b4838516b60ed40ce8b931b0a0b5a1c2c27514a22e1c1c28b6884eb2e742038a5104e22e743368b6914a22e1c5ce8407159e05341f2839d1d3e1d1c13a8b952532103623583ba880f00645ca80d323be2da2200c6d514fd0f965b4847327ee2e521c2c19b07690d86008801b04c615f2194c913204d026e2f4809a864f0f741ef858128fd04de09b838285a735bc527423d9712290a0ecce4b21e248220e8c7010a7105f630c81d8818f1f441c29146813f0c9c4b64081a96a23d2014c11b02fa0204063800503920734025846d08ba027c28780e900e60d8c2b38028813f05f42368441013e074420082d3039a072411e830d86822f644bf417d81b20b62040c09f039a072411e82d303a24bf40038081061a1cd423e4081818e027c00281c9039a012c287800b1cb60204931845502fa0f9402d94c285a71b0c169430d81b210dc85994ae85a7031c0e681c9000a012c1b3898702c207f407b9310813f1b1404f85e082f32924547850d02f1027e002804b013e031c1b5409f81b20724025809f039a07f409980f7295d027e02580d9039204640e6809f03fa0ca4002830d11fe13841b0858b05a50d861868bd709990c3602581c9061a073404f80050a1e07f41b08afd06b90d8615e926c8653012c268830d06c20364063800503920734025836b136e07f408c80fb0651)))) (q (q (q (ReplayFast.packedGroup 6 0x11bc3558b74809f11d40c8804f003e029e23980a7163618245cc40a788be11cc51b8053283e18645bf405388e62d9a027c475009e25dc00f83f908ea4fdc57480318c1200c2027cb21003e2ae488088610fe2392c587403188e628dc22f8031009e461ca878c36809f543c5d74031aa1e2b8a00fc053003e013c018834108e611d40c8895f0c121bda029c03102360c6ca604031809e00c4069801f08e611d4029404f88be06c2018c031003e046c3ef84730ded00c600f8227002e11cc08e84750062044c027832505760adc2088d1703221bdc4bf8bcd0cda259c4af81fd0c1208e44ae404f803e52ba018c01f002e11cc08e84750202064408d94af0dde1bdc1568e630c12257c48c8537134d007e066804f0e3631f400f846f014d00be8158ed31e6603c4810401f88de0334239811d009e076c2828105002e00c40d982270c1601640898297036e0bfc08081ad27ae06ac488890f09c21364a4480bd003e1e04a1e8791074a049c0aa88e50d8a11d40c880cd052e06dc00b8473023a040404a89790c0e00bc15187731fd5013e080811d002e0bfc0db8297019a0124027831d005f00bc7d881cf017a054c3c184211f5d073e79f890f162d054e05e87830f7e054c7d480f11d6d068e8108f33020203c69518ddc814f11d45e6811d002e03340d98227058e03c405381a3284622fa0d9c2491b1106ae00b811d12e9057e23a81910cda005c239811d08de117c3bc897903621824438891108ea0644239866d12f21cf422f82c708de28dc08f8113078201cc32f81ff13be05b40af83bf23be53ca0afc47313b903ce2798510809f0c747db4017809e005a029c15f10e100b623a8685186630d41d58c24802f33ec016844108be11bc239811d08ea04047468053052e49145d5801109b212bc00b81b300e6350c387401780a603cc00b802d08de11cc27086bd248a004c2d382970356175c2bc85ff0cf6278414941ab852e151200bc473005a11bc27086bd1a76491400b80130b4e0a5c0d58441269e199475a823b0dca04b408893c283732adc9fb8a9682bf0644304897881e700b423784730181026e25681830d6e07f202ac09b168d014e029847310e1014e0298113023e0b1c220843f03b600b422f846f08e611d40608bab09c2136435e805502da0ecc96d82c306e901560c881db18ea2b3440c8ac080a71104155402d88de01542978055005a014c1ae40678c120642029c1b900a6110423785ab087e00b4033866d03b60bfc0d5843308e604040af406786ca0152016c1b900a611bc2d58055087e11042198475020200b417f835b03b625ec45e88b6805b06e41de805508be11d40e7802d0cee1afc163829a805b0a5c0dc802d08de16ac02a81ab088210cc22f811d02021bcc079896f0f62504403390db10ee21e43c187c101763a6c7948e7d1ead073e0dc8053087e11040e78d8680cf019c7e041cf83720ef423788670b5601540d5844108be0d9c35f81cf01e619944b787b1135652ba0e7c4750cf60a6c69b8578837311bc922415f915e1392033d0a1211e445c7814055a04e10fc08e80830372019c0299535064a117c23a805507f605b2033c1b9112e0d0c237897280ab06e444b843f023a020c1a1866d08e611bc8dd832503561104219845f08ea0154029953502be073c1f68066837301240dc41cf9e9e423c84b81c51f7506e667d811d010611bc0dc8bef0d2a11cc22f89a329f2457c21f84410866044c08f8697272e13ec0e78d6315960474041829708de117c256843f020227620e7c69717de401c0fe865911c2080c4b9953506f506e623784750bd611bc220843308ea040474f942912da067c17f8cfb116d06ae2d3846f291e10fc22081db035506c6239847503220bac9fb8a4f16fe0874a1c41ab88be11cc23a8a37106210fc2208ad0833f17341ce417b88ea2c744dd83ad076105e6365835d259232f20b3c12b062a19da08ac07f07c9017e2f985b107421654431805f074220043ae8489033e4772021c1150085054e2ce8246827708741ea413188ea064207ec1b708cd03464ff8a5d16b9032e8f792b30aa9030e0f589ae813f0d3c1a28ade80af11bc04f404997560204813809f08160f9c46980570c8a01242d091991dce3f6c838905d20c63f942da859b23e622143d6893b02021fd43ff8329055a42f43e0913f05aa4b047d58297068a090204fd4d500af191402b4091952e29648c38a30811b4efc0a6815115b5019e51b8191162622bc7398999004e2d9a02bc5a1011a027c02b82d700ce11bc2f3835f0d7604c4068809101960204a278b9f0185032ea2785ab039d030e5f783912985024604682d70b42015c23785e70b762eac08e817880cf1aec2d080910bce04c437294c30d76024409885a10bce16ec35788c7223e023416b811d00ae027c0408bab0b96019c06182a306ee0c7c5f7847308be323c2b88999032207cc58983ba8187168404885e7011a0b5c08e809f018606ac06582490555030e2d080910d76231c04682d700ae027c0dc88ce8123001404682d700ae027c2d085dd12ca0a2410680910cb24f6c2808313117d02461bf846507e9015e046809f0d5e1aec040938d00ae17749cf86590a02177c04882d708ca030c94e81ff03ce0f4c45f40c38cd212e40bd833c813f02045d5813a81230234357808100ae) (ReplayFast.packedGroup 6 0x14e00f816908e600b45f28a91019a30ea016c031003e005c239811d08ea00b4549874908de117c5438a890c32014c5248091146e28c4545922f0a2a078c2e58066812314dc4b4408b803e126401880d322d2458c3ef90cf0e15014e00f802d093211d4549845f151218642378a870e9229640188017023a05a429b916923e2044c2239163110e0e5c3f180510b962ce2016c01f08ea087c0168be70e92014c56b8be102d22a2c93288570f46145423a801f17ce1d2400b811d08de117c5ee8bdf0c3239dc2e581c100cf249c0f48d7e80a700c408980d3044e11d400f802d17ce1d2410f8be124ca21643cc80530a0e2f8c0d487e103fa0504033405388ea007c0168be70e92499442a88410062046c0698ba3002e14dc8b484470836458c1ec87df0532433c3f0402d805a014a033c171031d014e00f816905f500b6018805b08ea0644016821f26d2216c43d847508de117c6158c25079e103a016c45f07ce087c016801f002e11cc08e80530682030c2568619245e172ca134053843e0eac1ce402d843e11d4029806708de117c0168619079e48ba033cc45019e3032029c01f06ba00c400f8067204e034c1a2809f00a605a4603852b15c9019e018801f002e11cc08e847500ce034c1a2809f14ea014c0b48a8b180e1d2428a81e3032e11bc540852b09b225f425d892480cf00c400f804e80a7007c23a80d3068a027c53a95171811013e02d82f28063013c018845f16da11d45b4860908e60baa018c031003e11cc9fb8a70809f11cc00f803100a64fdc0274053803e11cc5d18bb314b22edc23781930215013e5d4834f14c100c623a80bd009e014c28280670116029c0488ae900622baa048c475045a0244549939b188d02469c58090814f007c2398ae702962a42045c04f00a614146d680a7003e11cc23a82711565019e029850508de013c05e847308ea2c7407880671b5a029a033cbb301162eda029c45f08de013c08d80bd002e11cc223805300ce2ae40788bb3176e145c0454067823e044c08d801f002e0474a57806706ba03a4512870a81d302b489e86eb22c6149c27a84f30701019e15687df12323b4c81082b702de3f443b8902a80a7005c08d844708be007c027806700a64a4c48c405381d21c2c0298b5081d311d400f8473219e04148ef80a712b1019e0278475163a4fdc053404f817a11cc02780670fc224dc5d889bb019b05440824067809e044c08d801702820334223806703950336027846f08e626c4066841b028211d40278b1d08be06dc08d80bd002e11cc4dd8a6302f6064c39e81ed17662f0c94c81a3082d033621a804f08be11bc00b8473023a11d441084f903520694a7b8a6908a215fc165830901da2442033c1710261013e22f811b002e013c22390b10236076c08f811303fa12140d494f722c615dc3ef83170e15013e08f8113017a11cc23a85050a5a013c24281cb020a03341168dad027607848eb885710d203a403386fa81d306e40a88c3e819b11cc0668c8102a22ada066c47304f205441cc8a90809f141422f846f023e02f400f801708e6047423a817103fe033409d804f02a609e40748ab302fa2a92074c1511eca0204a6180e9124d054e2398475188632046448ab702a211e209dc45f08e611d41168dad02a606e461f81510275054e23a815315262a24304864e82a7490413c40cd83fe05c4282846f0226046c00f8141072e014448c88df019a013c6d68152809f11cc23a877f009d033608d8017023a03344b54153802e11cc08e8475045a04ec9808a93150e18244ba413ba60206e2098c47302f503c61b88ab8819b047c089845f08de005c08e865f27ad02f600f8475019a02f423992af0c120b445f540ed88ea0c2c1f18204819b007c239822508ea117c06682f717c9033622f801f08e6089423a91df13062f9a05ec01f08e61ae2045c1932795014e08f8113003e0d74293870a809f11cc23a8a9d1852318409d8c5e804f026c26c83a9138a342200fc02701020d0400f866d08e611d4237934f143a41ba013c46f004e005c08e84750bd6013c813889728522f6422f84ac809f11cc27080278cda007e01381310e92013c00f801708e604740458a37017a2b04066815f00a62aec237845f15862b145ec861f23be5224564834125b605b2066c01f017a009c098804f0b960b1c5178775157502f606680bd16d903360138517235e11bc0138a4316ba440442a881d10b220cc4308517003e11cc51b804f08be2d7c0668b45071a05d41638b2529ea50b4077841b277603b45b2819b16aa48845b0847f029a070a066c08b08be013c5ae80272202215440e87dd019a0f0c16394f4819b0d6c5fd90f913922d52045c027026211cc1e380cd148649e442c883901e2054c1a0846f16ba117c256808b0479054e23783c714860d645ae40f1948649e442c888f112e095c5a240cd88e62c7c01383c7003e483c9118a2e817b009c00f8473115e46ba013c47316ce11cc5cc80270262007c2398a37002e047456680bd26521fbc411805316520b342e5846f08be057c5ba8b7f137e2f6205ec47313320d0400f8acd004e04c400b811d08de117c5ba84ad16fe24042e5815f17b1014e163804e804f014c00f8131009e11cc4f78a37017a009c0cf846f16e902f62398a3713de4fec30d80bd058e2f4205ec47313de)) (q (ReplayFast.packedGroup 6 0x2dc835401f809a3d1421a90690132002c082802d0ab2033482f803f073e0d0400b84a520d616a432b8059052e26344a082591fba075c00f8eeb0462406c0c5805d060604943b387910fb6027a02cc02d00160414066905f0b5201347a2843520d202642ac9077007e00bc3c2934901760524016804d1e8a41dc066905f0016041470c807b1ffe01641f3841300023baa03dc00b020a033482f803f073e0a8c4a082591fba3bac118805d001d0166016804d1e8a41dc0058105019a417c01f839f1c3208cc007805929023bac03d8000805f166c3ff881b10f21f141f3802e805b01347a29077019a417c00581051f5e50141838dd120e6156421a802d20d101362219073019e110c8399077019a417c0058105007e129c44587f910ea1fd4400843720d2166c00b804d01263ffc9f8934b20d6138c9f48fb92036188c13d82971949033e0058105019a417c25380cd20be002c08288d11f5d033683b8441087e41cc83784091e8a10cc83485ab038a3eba063c6a308f9030e1d78faf138e00e4a8580c327ad002e043834120ee44fc019844120be3ebc005899120de110c4e380392a16030e2a789108183239c7ff40b9886a41a2051c0170d8d021e412906e80733ebc3b680391e6101a67438104808744fc7d780410b3e0a5c1d78505138e090ca8587b70266195c043906f217a4c7c8158da120ce38b418a833f1fb900e6035899080673d140a08faf20ee351401980391ffe02b4219905f116623ac0218069104a13da034c005086a01a4087950a808724449eb84350a9e542a01cc14103be10cc82f4033851e1eec43a87bf0f061edc400859d007241a40e280990be602ec9a484232212184c8ee8215033a18640e092df2189002e7d782a500863bac019801708824634060905f20ee07340e480590c2a002c7ee89110eda3ebc2ce902b00d6091405187b7203642f43ea832304b60b8c15683692649028e7d782970b3a50140218eeb006609143db90bd002e0a5c051804b120a46340e681c9001618548338fdd03e235c2035d40501463ebc14b82ff0172012c1c2902b0602406c48281f50f8e05fc08c918d01b604ac8e3806b072a19d205cc2ff280a3ebc14b810511ae0c1c0fa902b0cb202e48e8811881730a5c183902b01863f7417f84410172417a061c32d139502e62219073094e0cbc3fa90bd104e030c156843720d202e4775805d04be096c2b48321090e447483540c38bb6028c384829105aa190c4e186748183012c1a940bf8882417c2219073017b129c4e340b9a0e6129c16f88d12055024e049804d809a06dc06c824d04aa0c6480d827b205502de9f4901a814f03d4445409f97420c8c05b83572372285a04dc2930b0d024666e935514321a9ca1f8108811b2c3ca198b1a8103118c517406788324a5414640578162040c0ea81970171015605880c6809f00148798af88063066c05c402f802e108ca919108805b0a7c05f4027802e0b5a00fd2db09364adc8b6401780ae11cc23784e1003e11bc013847300aa266c02b8067005e044c00f8169002e046c01688cd00620aac49f84470396130c02a835d023e11bc22f808d023a2472017c02d003e01541ae80670226047c237845f011a046c14b8017023a040402781b718fa1f84040802e809f007c02a835d00ce044c08f846f08be0234027405580ae019c00f8113023e11bc22f808d0236060c04d809100aa009c02b847508e6007c08f811300ce117c237809b061600b4163811b18fa1f8496a8669070626b2048c1fd0fb208240b481cb035205e2046c34101360d0a040c057004e11d468b835f179a05ac37885a480cf11bc195805780ae0204466802c80af00b4163801f00ce015c0c092db054d015e2378057002e04740468bd9004e007ca61845f07b90236033801f1192409a033c08100ae00b4163811f0226046c013801f002e11cc08e836706ba1afc237845f011a44fc033854b0619023622f802d003e0204163802708ea31f4a6194cf0c66071a045d30d0209020602b8027003e005c239811d27ae11bc2e14067906a060c53b88e103f9015600f816908e601540824027803e009c1b3802d058e009c3a7802d003e019c21a87050dc61b949b388cf06ba20fc00983c880cf001401386b30cca19ac03381e508d2016c00f816908e6009c1a0850501161acc0f286c50cca0204379802d052e005c08e846f0a5650344938eaf1ef23e2c1328f82811702346d68a8a80cf005c08d8446804f007c013896d005a025400f804f88e6014c8ef82f2804f1994335806702221cbc0168095003e11cc089811f00ae013c1a1938d0aae11bc01340678cca1d3c0168095003e11cc089811f00ae019c10286e5026a013c1a190f908de53e2027c04f23be014a033c6950d620a9a018c051072d00b601893f70059014e0b4808d1ec900c6239846f00a6366c26c801f00ce117c018847500b605a4045808d1eca232c256868925b633a41618dbc811b0234399408b803e11bc0298d9b006211cc033805b02d234ec26c874f08be081437281050d124c1404688cb20262d645fc82dd1831019e49982f880a7007c1b3846f0062007c00b8473023a020406093d700b605a454e8bf1019a3162016c473005a007c5d98031002e014c11380d30236117c29b9169020e111c8b1808b0fbe1f8422888c10455) (ReplayFast.packedGroup 6 0x15645e28017142a088c2a8885710d200bc75b8ba706263b4402480010b2e32c4328804107ce4d3c9a28435179212bc77186fd255a123c36b882a8083049401d83b913ce1fd405980e701c208d201ec02f1d0e3ada00ac0211d2a0054763829d1dd9005614b8ed3005e3adc0108e95075e250476282511dda3b9c00a83fd0082113c22a8453007a20043fa8dfd0096111c02c84d71dc901660178eb7094a01a2025c55d0ab615641ba80931dd101061fe8017018e11f421a8a1105de44f42ae82b925fe13d432f403d80423a54224844f010d00560248001005e3adc0108e950076165c1d78ee112221fcc3fa90bd00c23b0c768832104aa0c4c00a93da805f008411f8077075e008474a8049000201743df87c10ffa1db44e3891127ae00f477484350ab23bb40178ee2807b008474a9455094e012a010c0a51d6e00f414b844308823ba476f8021017a0412010c0a51d6e00f41528ec708863ba42208edf086e3b8c024804109423b9c772930f02662cb427180210bed01060528eb71dda00f41528ec708823b7c020829700b20b8405382ff1241012e0488104807b020c00b803d0c46110476f80490002029475b85990082012c3f987f5217a022c17f810500c60c14769809d1da1020e01e808b05fe059201ec08b05fe00f404b83850105025e0528eb701160bfc02c8017020a0c142028ed0809701242208edf08863ba404582ff014a3adc0008017009604bc311810500c60c142fd8ed31da21fd485e809c8097012422093d7007b022c17f804b00b200f2045c049014a3adc22184411dd23b7c6a7808b19de0414010809727ad02462a78ee480970f9c0248001014a3adc2cc80b1002e110c21b844108d63ba47718edf1b4a1fd43fb90bd104e1d8c04582ff0096018c0828ed3060a3b4404e813d0272188c77284fd0cfe04ac24382110ad2192c04885ce813b012400089d727b63b1419085b303e20972025c0a507ce110476f808b05fe3adc6d287ff0f82010402480010b32016400b804b070a3b4c121830113123b440b3918a81173cc475b40898d8a3b9a02ccee70d8a016475b82a900b226a475b40598116022476980490042110c2208ee91dbe4f5c02c89c7012f153c049c4a11dc9022e003829700d50226220876d1dbd021e2118ee280f710fc76f406186460184130407185463b1a035c01705b1019e89f810480433b84220802080bb166473e8d291d29016608283071a9e110476f40578eaa020c6d1915f059201c2028c3510739013e1b3836522920e3a021c46d00921174021825100e601364888038808711b425a403f802e280201ccb5d27ee11c45ba403382d2022a016c0490af500a61b38094804b05040c28056803f18141674013886a3b8a006c4a51dca07747734001810e3bac00f80b120ee0004a028faf004a41cc066905f193600e43e093d70ab210d4017906880030034815856d00523f74118800d20560c64012907320ee007c066905f00760e7c775805d00024f5c2ac843520d20264009802f0f0a003c9a481b702d204140a38149166d004e006902b06320a5c949400180523f74775805d04620034815831920ee007c066905f00760e7c00b87c50fea00cc3ae812100020a5c4c6945b21824a44127810500260aec2bb81250526406c1bb82f506f20812000c01f1dd6033482f800d205641dc3e280291fba00cc1cf82310fea00ec02e875d0632166c70c802d1a5e00040a381431ffe0a8c52b4033803e00948398099017100b6006902b003e0414016809729b63ffa016c10500a2033482f801f001a40ac83b87c50fea00a47ee805d04620c6401d859b073e34bc07e875c805300348158319004a41cc01483170aea09b419981cb02d100a60148eeb003e25047ff800d2056263418c802520e6033482f90771c32041441f801100020f9c9eb89110d8a474c0334001812e166c0008d2e805300342b6902a804b00940828029001a34648154029804a041400f80b10065009683b801f019a417c253802511663eba012c00d205641dc00f80cd20be129c058850514de0bb4060401f9e8a10dc00f844120bd007e006902b002e007c0c48faf0052041401280be805300a48c64025801a40ac83b801f031201ac22190731a9e3eba00fd0770886007c08292b513224ad4839800d205641dc18d83850086030a00fd0731ffe0034815907720d2386401f84a711161fd43fc880110ea4d849a584e909ce007c14b88bb1321007e416809d0b3617cc66a90c904fa220c30c86f501de431407c888710fa208c3e787dd244a0ad497c864d0331003683780cd20be41dc2cd800b020a00fc0268f45005a007c8398a6f094e09ec445901b0ffe1e54012869d02b20034775871f008e0a5c12a4025803e41cc066905f00160414253804d14de076c51a802d001604142d482ff20ee0134066801f088e417c7a29073094e29bc1768fff0c02166c13d901b0682005c0c58eeb0826011c2d78089009e4f6a00fc02d009a3d1483b800b020a033482f803f002e00142ac843520d202642f9801f11161fd43ff87f910021e5443a91dd09c6016403d815702b606dc0dd82ff0a7216a40e887030de604b401290c90c2e48bc471407ba0ee01347a2843520d2033482f800b020a00fc00f888b0fea20042118449002e062c77584131af2486202cc127024a))) (q (q (ReplayFast.packedGroup 6 0x8a023c0470ada039a023c86d0826011c2b680c3260e16a43b582a300460124030862b01120d3204dc2970039024e07d802280ab015485f4091843a0e6c3f587990eca47da046c45916fd022e0cf8082800f001c0764005800e0012041c007032101de00380c080df001c05c406d800e02da035c00701490186003809c80af001c1f4404d800e0242021c0071ad500e600383ce804f001c0304023800e009a00ec00700d5005e00485310ea608da008ce9f000f11b43228007002e004444b4007800e004423882f8802f11c400b801d000e0044238839308ba268a00ed1b3003a001c22e84ad00460044238942913de034c26f808117b227ec21f85152799008e00e845d000e12b434f80cf0dc633a200ec007002211c422e84ad003a13844d1401d802250a423889ef2366137c5ec843f13f619749e6401780221382003c471002e00e41a08011000e0b7c18c801b00ee117417f863501a21bcc2708ebd12123c4a00dc39d018e477c169802e802f005c00d801108e20d9c96d84068037005c008845d00360cd4067801d0cee001c37280cd193d006e0118471002e004400d402388ba01cc01c801d2366191496b8bd8803b004432086470d91006e87c8406802f00441b18471000e0d1c00b8919073a0074046801b05550076008839d08e20b24046401780220d8c8d9809b0592005a00dc45d000e18d48168f331f3a03bc53f90250bde10d405684031695005e0088363236645341378250802300240088017087e1174238800717de076c3bc80d112f229c49fb873f16be031c649803c8023002401c847108ba191432080d12366006c00b843f000e2fbc2d59245063e076c00888af003a0f7c26c93cc803b0b6c04587550d260814368801d255a25e200ecb6713322fec6ad401780121174238801700370d04068897e802f46cc32280230592005c320845d08e2001c128807300ae19bc2eb84d9003633a40798cfe80371d542bc800704d609a42bf801100360074037809301b6144424e40239af211c4011834112fe03e4011c64508ba11c4003800904a2020c0398a4d128621c200bd1b3002e1914026401788ba002400b94c307c1005e22e80732366094400b8011107d005e3aa864108ba01cc8d9825106ba03c4004869500862bf403684ab06ee17fc33e90ed00460574164801680db11c400382ab0329010e03983df12e233ac00e806d0b460ddc02140f98682002422e847101a3257c06891df0e822dfc5278881005d03465b38a4301a200f207ac341202102ee05d8b7a81e3211c1b3409781c20432021c0070556025a003c2870c8a001c22080f108da010c22e836506ce00e45ec830f12de25c2078c46d000e11c42704035950600d2077c5f3025203a2076c06b1b0a009a074c00d01cf46cc209902680b7145c2aa885710d21cfc8ed40098cda016c0b4800880eb03ec03a40db8a4a514a044c2e90111034603f889a819f191c0c640cd80464452004c0090209026e852915304a1013e2969534800b0c3c3368005004d005e00b809a800b001402740c7802e0342061c017034d030600b8136817f00141c740bd800a0d2205dc01702ed02e600b81ae816f005c14a40a7800a2c52001c0050005029600b8714813f005c109409d802e29b204bc0170b0d024e00287308123005c1f7408b802e236a044c0051369021e00b8a408107005c4aa407b802e30f2038c005085501a600b937e80cf00141b64063800a0daa030c01708f900ae002802a80bb005c4fb4059802e2812025c01713f1010600b89f0807b005c4ff403b802e27f2018c017140500be00b8a088043005c4f54015802e283a009c017140d003e1c58030801b3bb40068edf001e2aac773400f801a3b7c2198ee300423a540078ee9038a3ada007c07b001b003c044800d00260e72006c00f005e3adc0068d1902090036007802f001a3ada009cee7001e00bc75b8d1900263ba40108e95001e3bb46fe87fb109a1fd441386a1005e3adc18c8341002e04140ed919713ea16a433b81dd0cf21bcc77286490a462d04247401380423a540078eed1bfa1fe443a86a1005e3adc18c84351dc619dc51286f3052e4322007cee7002a00f400785590076004c025403b8ab200bc75b80490002165c1d780211d2a00ec08284a51dca16a41988059086a3bb4a738ee30132010201dc02f227e3ada007c02f1d6e3ba400784a70942041408b8ee4801f00bc75b913f00423a5402480010b2e43f43ff8785001e00540178eb70076465c99680708027004c0108e9501320104776404b809200042cb802121fa3a5201ec02f1d6e019c0db8015009200042cb83af00423a540a081db007a1294772804b086a0e1c771403d801e02540db8ed3005e3adc02480010b2e09d4768812506061a72007cee7007a041400a802f1d6e017400782ff252501760178eb70b52008474a81bd1dd2156401d80490002165c1d784a51dda3b94198805929ce1ffc3c284351dc602649a481b7008101661f38911165a12ec00e8276808317cc3fa87f9100221d421290c909c643ba007c03d020a00bc75b8015174e0c4c76881251dce008474a81bd1dd215645e28017142a088c2a8895b1da600ec02480010b2e0ebc1cf8cb114be061c0208ee500960ee44f387ff0166039c070800e80970f9c9a389108083008474a81bd1dd2) (ReplayFast.packedGroup 6 0x1fc9fb8949129a08748fc87ed10f61fbc4118389013600445bf800b107a198400386192692181c01985b1003d002e0418019005d002600d800300020d54041821d23f21fbc3c781b701364fdc4bc802f129a25245c2803900562dd40828049001600cc04640038042000c29b82850039000e000800906820084001801b010600a456682b3008100a60008341010600fc0018b85029a0c6c08240098036020c0148009073a00f4020945910c21fc4a038000807b00a4004803d0106000401fc2b329a200c201ec01b073a0d5400040298042000c00d8acd00122e140a689ef000600241ce8043003601a46da8f65062a224c87c8b4c8043000400d8009073a483c00d801700020d3c00483670006014c00480290039006e000801b27ee293a00dc46b0106008452280012862006a00fc01f0ef900e63f7878f0fd61e64110802d005608ba01bc033000d00ae0c58145029e0434084809700b5009e28c836e800b001401f4019a3de2dfa002c083033e0e740008005004201ec35440058032020c0cf839d00021d0c0018d6f0442295401380050102392c673801a804f39ac00dc45b148d00661f3839d008a009c4f7801b07ce0062013d3f700010066a6a91b314e50046041800123be021c6618b7e800b0014a6a8047285100160008051002e026c7cc8897003205840b18005039203140e680a700ce024c0fe4005804e000402880170032058c04d8f99112e0d0400890b11e36008c002834b066d0016002831104960a8c05e833b249e015c131807105150046013800100a2005c00c809b1f32225c00883410146008c0b1816101ee072c0bf806705060aac05783110496023c37f843921b1009e0008051002e006444b801109b6009c2ac8163004608a42c8841304c60ff41ed40198032009e04d80d91f3100660ed85330002076c282807b217627ba008c34101363e64008889700f643e401384cf082627bca2c885b006e00ac00c40378f1a225c1a090f905ce4b6c04d8f9900f6004400080550096029c03a8b2a80574fa4188804e804f43e417392db21d6363ca5883d1014e0d2c18882490342076c01584ef03a500360a6802c800f18648624001800e2d9c2358000800f020c01e8223003a0a5c00083e7004e1d0c494892d00460ab401b8b550502001c5b280390aaa215442b87a3009a2b04a7d819d18e602c405a80b305560014006805f0e26387c7088d9d043210fc0548df0809b020c01e80390aaa215c434801d006e2d540038b65004649f45b6915d16c100e600e803716aa001c5b280230a161424560927d16d900de01c8ac1006e020c0138743007a00e4560819b0716088c00083e7125224b42aa81e32266215442d80b501661e34026805f820602ac0c281230b0500e600e80270d4200e45b680ff21ba025201cc03d0db21b9c5b040378a2a2d82000c0270d4200e4a6a8000804f00f4521821b073a020c01b802708d609fc22d8b5d018e2d7c1e191fa804f009c5b0405b81be391a013c02716cd013688c804c804f009c5aa805f1bd22db201bc083007a290c0138b5500be2db4560805b16ce066c5b0814d037e1e943d387990f1a00b42358b5c805b086c39b8842804f001c01e8083005a2d9c3a48037018e324c0138b5e806f017c5b6802d006d017e004839c806f290c041803d16ce2d843a4926510aa210440e8b650a0e086c494845916be032ca878c931922330c20e859500fa343402f886a805b00b4560809b16462c3a016cb6516c211ac01e8a430436000c5b680830e7a1b5c0ce950d002e05341ce80c7236613ac5b184d11d5e0c6c01640278106018c06383c1010600f45ae8a430e924bbc42c880f07e20ebc8c780b1156a037c070822307e604541ce800916da24a4496854d004e00dc5b2852d158205345b04037806e0f5c09391e311d1018e5ae803d0e921534031839d00122db452183b7156a21540f480e310822c94859806d083602845b24063818e2d7401e854d0d420114a6a8e51164a01b40378b6500c62d8428388252155018e78a850716c1013622c8b5e80970d2c011404781160002022c5cd010500d65228b6f084e00fa013c8b5004d0066875865519fd005e59880191666020c02580170db900ce07286190e9608841c487ef0fce1fb43c7882310f6446422692e100f216c430386050ae61754369886b010a1d7c34383ca802f116c00b401988d6005e59e93f71661000e2988002800b011c8d94003874e000c2ae927122f61d4c38280eb08b611ac0da80090032137401980170192035c0318035004602c400484dd013e1b84938917b058a209407a80dd009a12cc477800501d20e7404180c727f60114355803e809b002426e8bab22f61a6c19380bf00c900d603984cd057a01da00bc3a7036a03ac0198003001211ac26e8bab0ea61c1436f86e122f6116c1558447002e46cc63d8249063a0c4ca6e82f1004604fc44b803505622dc2001c3a701d606d400180338e560a9422340038ea61c1436f86e124e245ec075845b08d606d400c804d017e2bbc001803328960f748d98bd8809b1d4c2af8705001223bc002804d0626008c047809c809b0e9c3a98705001223bc002846b29aa15d42af81f903ee1b848bd81b50556032406b804d04ce132c04440058dc2001204ec55d132d022626e8da9236650ac81340618502)) (q (ReplayFast.packedGroup 4 0x2c8c01d827f00b2528c3838012800f008c00d800100060054020821d0136017401883b5004e066c0054005800e001423580088017004c6c2803a800f0024235800b003a0024114839d0036000404194070fda21ec3f788230f1e1fac3cc87e71ade0d5410e874b0712000c4988b7b0a662c8c5ab845b006a2dbc30c91ef1986446400380d5013201f4012868307d605cc0c7400b873a006c0008083280e1fbc41187eb111e35bc004800b1586264c2418ac9157e11849b885c11589002e1ce801b000235bc004800b277a29e2005c39d0036000404194070fde208c6b7800900062dec4ca84cf08c2265c5c185c126e1002600d8001000600240058b99159a003c1ce93bd1709003e001801b0012002c566800f0296005a007c00b173200045668e4b0fde1ea404d8b1b129200bc10e8011169a05d400780611b7a2c645c892ab03b254ac21e8db3016a050c07080e50745003e5cc8e4b0fde00bc041896316b20dcc007827301c6039401187cb16fe076431885c508ad00460058b9900022b3404d8b1b00222d640cd83b51709004603080108017000410e80830032002c89591f88033000445790ba80230b9415781ff06f9002e00a8217006100260418001003606dc3a580030012021c048897900fe25fc22c8087010600043a5809100fa) (ReplayFast.packedGroup 3 0x1b0106026c000821d001200143508007001606dc00191f90fda21ec235845b00d6003c041821d23f21fbc3c787eb0f3250c4016822f127a24e4015400380160024002800308d6116c13f80ba8017001c004801b0002087404d8003010647e4005800d11f623dc2358ac300722b1a006c00908d6006c001800100120014003800b010608748fc86a108b61fb443d87ef0f1e1fac3cc8001010601ac006800f926224d401b8b6e8017020c10e91f90fde1e3c3f5879915a611ac5bd800d1715001e04d805d0006005400280090036000410e8083000e00c48fc87ef0fca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27573 : (runProg 6 (evenMask 217) (s27573,get4 s27573 0) p27573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6305 := (m.poolC false [20, 29] [30] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h20 h30 h44 h76 h84 h88 h94 h96 h102 h104 h106 h118 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R (R (R Z7442 u30 30) u94 94) u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R (R Z4774 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1851 104),Z5583,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2745 113),(R (R Z6503 u30 30) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3828,(R Z7743 u44 44),(R Z162 u20 20)⟩,⟨Z1051,(R Z4988 u76 76),Z1051,Z1051⟩,⟨Z2084,(R Z5849 u106 106),Z2084,Z2084⟩,⟨(R u63 Z3019 63),(R (R Z6683 u44 44) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z353,Z4144,Z353,Z353⟩,⟨Z1290,Z5179,Z1290,Z1290⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨(R u122 Z3209 122),(R Z6854 u118 118),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z556 79),Z4482,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1496 u94 94),(R (R Z5290 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z6252 u30 30) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3376,Z7142,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3684,(R (R Z7633 u30 30) u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z766 15),Z4878,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),(R Z5689 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R (R (R Z6526 u30 30) u94 94) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3877,(R Z7809 u44 44),(R u65 Z225 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5030 u76 76),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2141,Z5967,Z2141,Z2141⟩,⟨Z3071,(R Z6729 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z406,(R (R Z4202 u20 20) u84 84),Z406,Z406⟩,⟨Z1341,(R (R Z5207 u20 20) u84 84),Z1341,Z1341⟩,⟨(R Z2373 u38 38),(R (R Z6126 u30 30) u94 94),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3250 127),(R Z6896 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4562 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5327,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6308 u30 30) u94 94),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3451,Z7229,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R Z7658 u118 118),(R u1 Z45 1)⟩,⟨(R Z886 u20 20),(R (R (R Z4925 u20 20) u76 76) u84 84),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5748 u96 96),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6562 u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R Z273 u38 38),Z4002,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u88 Z1165 88),(R (R (R Z5062 u20 20) u84 84) u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2223,Z5995,Z2223,Z2223⟩,⟨(R u122 Z3111 122),Z6761,(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨Z459,(R (R (R Z4228 u20 20) u84 84) u106 106),Z459,Z459⟩,⟨Z1394,(R (R Z5233 u20 20) u84 84),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R (R (R Z6987 u30 30) u44 44) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4660 u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1765,Z5392,Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6414,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R Z7267 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R (R (R Z7695 u30 30) u94 94) u118 118),(R u1 Z104 1)⟩,⟨(R Z941 u20 20),(R Z4948 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2061 104),Z5785,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2956 113),(R Z6611 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4076 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1254,Z5119,Z1254,Z1254⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6024 u118 118),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z6830 u30 30) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z491,(R Z4344 u106 106),Z491,Z491⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2509 49),Z6203,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R (R Z7057 u30 30) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z727 15),Z4716,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,(R (R Z5535 u96 96) u106 106),Z1814,Z1814⟩,⟨Z2690,Z6470,Z2690,Z2690⟩,⟨Z3594,Z7354,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z7458,(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R (R Z4780 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1855 104),(R Z5603 u96 96),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2768,(R (R Z6512 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3832,(R (R Z7761 u44 44) u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1058,(R (R Z5004 u76 76) u96 96),Z1058,Z1058⟩,⟨Z2099,Z5870,Z2099,Z2099⟩,⟨(R u63 Z3031 63),(R Z6695 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4162 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5189,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2351,(R Z6084 u44 44),Z2351,Z2351⟩,⟨(R u63 Z3233 63),(R Z6869 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z577,Z4494,Z577,Z577⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6264,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,(R Z7164 u44 44),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3699,(R (R Z7639 u30 30) u94 94),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),Z4894,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1899 102),(R Z5713 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),Z6535,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,Z7837,(R u65 Z237 65)⟩,⟨(R u88 Z1114 88),(R Z5035 u76 76),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2158 u44 44),Z5979,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3095 u44 44) u58 58),Z6738,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4209 u20 20) u84 84) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1356,(R (R Z5218 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2378,Z6132,Z2378,Z2378⟩,⟨(R u127 Z3254 127),(R Z6912 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4584,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5336,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6318,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3456,(R (R Z7238 u30 30) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,(R Z7673 u44 44),(R u65 Z65 65)⟩,⟨Z907,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),Z907,Z907⟩,⟨Z1977,(R Z5761 u106 106),Z1977,Z1977⟩,⟨Z2912,Z6571,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z283 102),Z4012,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u88 Z1212 88),(R (R Z5067 u20 20) u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2238,Z6000,Z2238,Z2238⟩,⟨Z3115,Z6783,Z3115,Z3115⟩⟩,⟨⟨Z466,(R (R Z4237 u20 20) u84 84),Z466,Z466⟩,⟨Z1400,(R (R Z5239 u20 20) u84 84),Z1400,Z1400⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6182,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z6992,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z702,Z4676,Z702,Z702⟩,⟨Z1788,(R Z5402 u106 106),Z1788,Z1788⟩,⟨Z2645,(R Z6431 u44 44),Z2645,Z2645⟩,⟨Z3517,(R (R Z7285 u44 44) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R (R Z7709 u30 30) u94 94),(R u65 Z118 65)⟩,⟨(R Z964 u84 84),(R (R Z4968 u76 76) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2066 104),Z5823,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u122 Z2998 122),Z6619,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4098 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1265,(R Z5145 u96 96),Z1265,Z1265⟩,⟨Z2304,Z6036,Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R (R Z6835 u30 30) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4401,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1447,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R Z6215 u44 44),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R (R Z7118 u30 30) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R Z4733 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1821,(R Z5540 u96 96),Z1821,Z1821⟩,⟨(R Z2697 u84 84),(R Z6476 u44 44),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3615,(R (R Z7412 u30 30) u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R Z7486 u118 118),(R u65 Z19 65)⟩,⟨Z758,Z4785,Z758,Z758⟩,⟨(R u104 Z1861 104),(R Z5625 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2777 u38 38),(R (R Z6517 u30 30) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3861,Z7773,(R (R Z192 u76 76) u84 84)⟩,⟨Z1072,(R (R Z5008 u76 76) u96 96),Z1072,Z1072⟩,⟨Z2108,Z5918,Z2108,Z2108⟩,⟨(R u127 Z3049 127),Z6716,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4176,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1322,(R (R Z5198 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2358,Z6103,Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R Z6875 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4502,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5303 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z6279,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R Z7183 u44 44),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,Z7644,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4910 u76 76) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R Z5728 u96 96),Z1923,Z1923⟩,⟨(R u127 Z2852 127),Z6540,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3903,Z247,Z247⟩,⟨Z1142,(R Z5047 u76 76),Z1142,Z1142⟩,⟨Z2203,(R (R Z5985 u30 30) u94 94),Z2203,Z2203⟩,⟨(R u122 Z3100 122),Z6744,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4213 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,(R (R (R Z5224 u20 20) u84 84) u96 96),Z1371,Z1371⟩,⟨(R u102 Z2388 102),Z6138,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3258 127),(R Z6941 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4636,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1726,(R (R Z5366 u96 96) u106 106),Z1726,Z1726⟩,⟨(R u49 Z2597 49),Z6336,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,(R (R (R Z7246 u30 30) u94 94) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3749,(R Z7679 u44 44),(R u65 Z69 65)⟩,⟨(R Z913 u84 84),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z2006 104),Z5766,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2932 49),Z6586,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z289 102),Z4032,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R Z5071 u20 20) u84 84),(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2274,(R Z6011 u44 44),Z2274,Z2274⟩,⟨Z3124,(R (R Z6807 u30 30) u94 94),Z3124,Z3124⟩⟩,⟨⟨Z475,(R (R Z4242 u20 20) u84 84),Z475,Z475⟩,⟨Z1407,(R (R Z5245 u20 20) u84 84),Z1407,Z1407⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6190 u30 30) u94 94),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3292 127),Z7006,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z715,Z4688,Z715,Z715⟩,⟨Z1800,Z5504,Z1800,Z1800⟩,⟨(R Z2669 u20 20),(R Z6442 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3540,(R (R Z7332 u30 30) u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R (R (R (R Z7725 u30 30) u44 44) u94 94) u118 118),(R u65 Z129 65)⟩,⟨Z969,(R Z4974 u76 76),Z969,Z969⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5834,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u122 Z3009 122),(R Z6656 u44 44),(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4108 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,Z5153,Z1277,Z1277⟩,⟨Z2327,Z6054,Z2327,Z2327⟩,⟨Z3175,(R Z6843 u44 44),Z3175,Z3175⟩⟩,⟨⟨Z512,Z4440,Z512,Z512⟩,⟨(R Z1470 u30 30),(R (R (R Z5270 u20 20) u84 84) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2522 49),Z6222,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3328,(R (R Z7124 u30 30) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4751 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5547,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2701 49),(R (R Z6493 u30 30) u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3619,(R Z7429 u44 44),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R (R Z7584 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R u15 Z762 15),(R Z4854 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1868,(R Z5634 u106 106),Z1868,Z1868⟩,⟨(R u63 Z2814 63),(R (R Z6521 u30 30) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R Z7788 u44 44),(R u1 Z201 1)⟩,⟨Z1082,(R Z5013 u76 76),Z1082,Z1082⟩,⟨(R Z2131 u106 106),Z5959,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),Z6722,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4192 u20 20) u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u122 Z1329 122),(R (R Z5203 u20 20) u84 84),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2367,Z6112,Z2367,Z2367⟩,⟨(R u63 Z3244 63),(R Z6881 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4522 u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5309 u20 20) u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2545 49),Z6298,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3434,(R Z7197 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z7649,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4921 u20 20) u76 76) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1955 102),(R (R Z5732 u96 96) u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2880 u40 40),(R Z6552 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z3982 u20 20) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1158 88),(R (R Z5057 u20 20) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2214 u44 44),Z5990,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3107,Z6754,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4221 u20 20) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1389,(R (R Z5229 u20 20) u84 84),Z1389,Z1389⟩,⟨(R Z2397 u106 106),Z6155,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3264,(R Z6977 u44 44),Z3264,Z3264⟩⟩,⟨⟨Z676,(R Z4653 u106 106),Z676,Z676⟩,⟨Z1736,Z5377,Z1736,Z1736⟩,⟨(R u113 Z2622 113),(R (R Z6406 u30 30) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R Z7255 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R (R Z7688 u30 30) u94 94),Z88⟩,⟨Z935,(R (R Z4941 u76 76) u96 96),Z935,Z935⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5770 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6595 u118 118),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u102 Z293 102),Z4044,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z5105,(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6018,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),(R Z6824 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z482,(R (R Z4252 u20 20) u84 84),Z482,Z482⟩,⟨(R Z1418 u20 20),(R (R Z5254 u20 20) u84 84),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u104 Z2491 104),Z6196,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3298 127),(R (R Z7029 u44 44) u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4704,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1810,Z5519,Z1810,Z1810⟩,⟨(R Z2673 u20 20),(R (R Z6452 u30 30) u94 94),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3572,(R (R Z7345 u30 30) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z146,Z3817,Z7733,Z146⟩,⟨Z1038,(R (R Z4980 u76 76) u96 96),Z1038,Z1038⟩,⟨(R u104 Z2075 104),(R Z5843 u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u122 (R Z3015 u106 106) 122),(R Z6667 u118 118),(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4122 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1285,(R Z5173 u106 106),Z1285,Z1285⟩,⟨Z2341,(R (R Z6060 u30 30) u94 94),Z2341,Z2341⟩,⟨(R (R Z3200 u30 30) u58 58),Z6848,(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4460,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R (R Z5275 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u113 Z2527 113),(R Z6228 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z7132 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4770 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1846,(R Z5568 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2738 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R (R Z7435 u30 30) u94 94),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7444,(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1852,(R Z5587 u96 96),Z1852,Z1852⟩,⟨(R Z2750 u118 118),(R (R Z6504 u30 30) u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z164 u20 20),Z3829,(R Z7754 u44 44),(R Z164 u20 20)⟩,⟨Z1052,(R Z4989 u76 76),Z1052,Z1052⟩,⟨Z2086,Z5853,Z2086,Z2086⟩,⟨(R u63 Z3024 63),(R (R Z6684 u44 44) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,(R Z4146 u96 96),Z354,Z354⟩,⟨Z1291,Z5183,Z1291,Z1291⟩,⟨Z2347,Z6070,Z2347,Z2347⟩,⟨(R u122 Z3215 122),(R Z6858 u44 44),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4486 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1497 u94 94),(R (R Z5291 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2532 113),Z6255,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R Z7147 u44 44),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,(R (R Z7634 u30 30) u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),Z4879,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),Z5698,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R (R (R Z6527 u30 30) u94 94) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R Z7833 u44 44),(R u65 Z226 65)⟩,⟨(R u88 Z1103 88),(R Z5031 u76 76),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2143,Z5968,Z2143,Z2143⟩,⟨Z3080,Z6731,Z3080,Z3080⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4204 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R (R Z5209 u20 20) u84 84),Z1343,Z1343⟩,⟨(R Z2374 u38 38),(R (R Z6127 u30 30) u94 94),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3251 127),(R (R Z6906 u30 30) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4572,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5329 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z6310,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,(R Z7233 u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z7661,(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5749 u96 96),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u88 Z2903 88),(R Z6563 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z276,Z4004,Z276,Z276⟩,⟨Z1168,(R (R Z5063 u20 20) u84 84),Z1168,Z1168⟩,⟨Z2224,Z5996,Z2224,Z2224⟩,⟨(R u122 Z3112 122),(R Z6762 u118 118),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z460,(R (R Z4232 u20 20) u84 84),Z460,Z460⟩,⟨Z1395,(R (R Z5234 u20 20) u84 84),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6172,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z6988 u30 30) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4664 u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1770,Z5393,Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z6415,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R Z7278 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R (R (R Z7700 u30 30) u44 44) u94 94),(R u65 Z115 65)⟩,⟨Z960,(R Z4949 u76 76),Z960,Z960⟩,⟨(R u104 Z2062 104),(R Z5817 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2958 113),(R Z6612 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4078 u76 76) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1257,(R Z5140 u96 96),Z1257,Z1257⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z6831 u30 30) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z502,Z4348,Z502,Z502⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5262 u20 20) u84 84) u96 96),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2510 49),Z6204,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R (R Z7071 u30 30) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),Z4724,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R Z5537 u96 96),Z1815,Z1815⟩,⟨Z2694,Z6472,Z2694,Z2694⟩,⟨Z3595,(R Z7357 u44 44),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R Z7459 u118 118),(R u1 Z10 1)⟩,⟨(R u79 Z754 79),(R (R Z4781 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1856 104),(R Z5604 u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2774 u38 38),(R (R (R Z6514 u30 30) u44 44) u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z189 u76 76),Z3854,Z7763,(R Z189 u76 76)⟩,⟨Z1064,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1064,Z1064⟩,⟨Z2104,Z5890,Z2104,Z2104⟩,⟨(R u63 Z3036 63),(R Z6703 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4164 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5194 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2352,Z6086,Z2352,Z2352⟩,⟨(R u63 Z3234 63),Z6870,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z579,Z4496,Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z6272,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,(R (R Z7165 u44 44) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3701,(R (R Z7640 u30 30) u94 94),(R u65 Z34 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4898,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u102 Z1900 102),(R Z5715 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),Z6536,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3885,(R Z7843 u44 44),(R u65 Z238 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5037 u76 76) u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5982,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R Z3096 u44 44),Z6739,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4210 u20 20) u84 84) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R (R Z5220 u20 20) u84 84),Z1364,Z1364⟩,⟨(R u102 Z2382 102),Z6134,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3255 127),(R (R Z6935 u30 30) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4624 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5339,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2577 113),Z6328,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3458,(R (R (R Z7243 u30 30) u44 44) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,Z7674,(R u65 Z66 65)⟩,⟨Z908,(R (R (R Z4931 u20 20) u76 76) u84 84),Z908,Z908⟩,⟨(R Z2001 u40 40),Z5762,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2926 49),Z6580,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z285,Z4020,Z285,Z285⟩,⟨(R u88 Z1218 88),(R (R Z5068 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2240,Z6006,Z2240,Z2240⟩,⟨Z3116,Z6784,Z3116,Z3116⟩⟩,⟨⟨Z471,(R (R Z4238 u20 20) u84 84),Z471,Z471⟩,⟨Z1401,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6184,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),Z6998,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z704,Z4678,Z704,Z704⟩,⟨Z1789,Z5408,Z1789,Z1789⟩,⟨Z2647,Z6434,Z2647,Z2647⟩,⟨Z3524,(R Z7290 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R Z7720 u30 30) u94 94),(R u65 Z126 65)⟩,⟨(R Z965 u84 84),(R Z4971 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5824,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u122 Z3002 122),(R Z6622 u118 118),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4100 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1267,(R Z5147 u96 96),Z1267,Z1267⟩,⟨Z2318,Z6040,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R (R Z6836 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4408,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1464,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1464,Z1464⟩,⟨(R u49 Z2516 49),(R Z6216 u44 44),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3325,(R (R Z7119 u30 30) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1822,(R Z5541 u96 96),Z1822,Z1822⟩,⟨(R Z2698 u84 84),Z6482,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3616,(R (R Z7423 u30 30) u94 94),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R (R Z7567 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R Z4788 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1862 104),Z5628,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2778 u38 38),(R (R Z6518 u30 30) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3863,Z7783,(R (R Z193 u76 76) u84 84)⟩,⟨Z1074,(R (R Z5009 u76 76) u96 96),Z1074,Z1074⟩,⟨Z2109,(R Z5934 u44 44),Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z6719,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4178,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u122 Z1323 122),(R (R Z5200 u20 20) u84 84),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2360,Z6104,Z2360,Z2360⟩,⟨(R u63 Z3240 63),(R (R Z6876 u44 44) u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4504,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5304 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z6283,Z2541,Z2541⟩,⟨Z3418,(R (R Z7191 u30 30) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,Z7646,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4913 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5729 u96 96),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2855,Z6547,Z2855,Z2855⟩⟩,⟨⟨Z249,(R (R Z3907 u20 20) u84 84),Z249,Z249⟩,⟨(R Z1153 u24 24),(R Z5051 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2205,(R (R Z5986 u30 30) u94 94),Z2205,Z2205⟩,⟨(R u122 Z3101 122),Z6745,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4214 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1375,(R (R Z5225 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u102 Z2389 102),Z6139,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3259 127),(R (R Z6971 u30 30) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4640,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1733 u38 38),(R Z5369 u96 96),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2598 49),(R Z6342 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7248,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R (R Z7680 u44 44) u118 118),(R u65 Z70 65)⟩,⟨(R Z914 u84 84),(R (R (R Z4935 u20 20) u76 76) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z2009 104),Z5767,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6590,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z290,Z4034,Z290,Z290⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5072 u20 20) u84 84),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2276,(R Z6012 u44 44),Z2276,Z2276⟩,⟨(R u63 Z3125 63),(R (R Z6818 u30 30) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z478,(R (R Z4244 u20 20) u84 84),Z478,Z478⟩,⟨Z1410,(R (R Z5246 u20 20) u84 84),Z1410,Z1410⟩,⟨(R Z2477 u44 44),(R (R Z6192 u30 30) u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3293 127),(R Z7007 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4694,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1801,(R Z5510 u96 96),Z1801,Z1801⟩,⟨(R Z2670 u20 20),(R Z6444 u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3542,(R Z7338 u44 44),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R (R Z7727 u30 30) u94 94),(R u65 Z130 65)⟩,⟨Z1023,(R Z4975 u76 76),Z1023,Z1023⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5838 u106 106),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6662,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4112 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1280,(R Z5165 u106 106),Z1280,Z1280⟩,⟨Z2338,Z6056,Z2338,Z2338⟩,⟨Z3177,Z6844,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z513 15),(R Z4444 u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1471 u30 30),(R (R Z5271 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2524 49),Z6223,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R (R Z7125 u30 30) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z741 15),(R Z4757 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5559 u106 106),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2706 49),(R (R Z6494 u30 30) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,Z7431,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R (R Z7585 u30 30) u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4855 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R (R Z5656 u96 96) u106 106),Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R (R Z6522 u30 30) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3873,Z7791,(R u1 Z212 1)⟩,⟨Z1083,(R (R Z5014 u76 76) u106 106),Z1083,Z1083⟩,⟨(R Z2133 u106 106),Z5962,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6726 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4194 u20 20) u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u122 Z1330 122),(R (R Z5204 u20 20) u84 84),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R Z2369 u38 38),Z6119,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3247 63),Z6884,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4538 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1629 u30 30),(R (R Z5310 u20 20) u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2547 49),Z6302,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3436,(R (R Z7216 u30 30) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,(R Z7650 u118 118),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1957 102),(R (R Z5734 u96 96) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6554,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z3984 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u88 Z1159 88),(R (R Z5058 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2217,Z5991,Z2217,Z2217⟩,⟨(R u122 Z3108 122),Z6755,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4222 u20 20) u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1390,(R (R Z5230 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2401,Z6158,Z2401,Z2401⟩,⟨(R u63 Z3265 63),Z6979,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z682,(R Z4654 u106 106),Z682,Z682⟩,⟨(R Z1737 u38 38),Z5378,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2623 113),(R (R Z6408 u30 30) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z7260 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R (R Z7691 u30 30) u94 94),(R u1 Z90 1)⟩,⟨(R Z938 u20 20),(R Z4942 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5774,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6596 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z294,(R (R (R Z4054 u20 20) u76 76) u84 84),Z294,Z294⟩,⟨Z1235,Z5111,Z1235,Z1235⟩,⟨(R (R Z2291 u76 76) u106 106),Z6019,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3137 63),Z6826,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z483,(R Z4285 u106 106),Z483,Z483⟩,⟨Z1424,(R (R Z5255 u20 20) u84 84),Z1424,Z1424⟩,⟨(R u104 Z2497 104),Z6198,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R Z3316 u96 96),(R Z7034 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R Z722 u94 94),Z4710,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1811,(R Z5521 u96 96),Z1811,Z1811⟩,⟨Z2678,Z6456,Z2678,Z2678⟩,⟨Z3585,(R (R (R Z7348 u30 30) u44 44) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z148,Z3823,(R Z7736 u44 44),Z148⟩,⟨Z1046,(R Z4983 u76 76),Z1046,Z1046⟩,⟨(R u104 Z2076 104),(R Z5844 u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u122 (R Z3016 u106 106) 122),(R Z6675 u44 44),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4123 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1286,(R Z5174 u106 106),Z1286,Z1286⟩,⟨Z2342,Z6062,Z2342,Z2342⟩,⟨(R Z3201 u30 30),Z6850,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),Z4464,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R (R Z5276 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u113 Z2528 113),Z6244,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,Z7133,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4771 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1847,(R Z5569 u106 106),Z1847,Z1847⟩,⟨(R u113 Z2739 113),(R (R Z6499 u30 30) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3637,(R (R (R Z7439 u30 30) u44 44) u94 94),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7450,(R u1 Z7 1)⟩,⟨(R u79 Z750 79),(R (R Z4778 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1853,(R Z5600 u96 96),Z1853,Z1853⟩,⟨Z2755,(R (R Z6510 u30 30) u94 94),Z2755,Z2755⟩⟩,⟨⟨(R Z165 u20 20),Z3830,(R Z7759 u44 44),(R Z165 u20 20)⟩,⟨Z1053,(R (R Z4991 u76 76) u96 96),Z1053,Z1053⟩,⟨Z2087,Z5863,Z2087,Z2087⟩,⟨(R u63 Z3025 63),Z6691,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z364,Z4158,Z364,Z364⟩,⟨Z1296,Z5186,Z1296,Z1296⟩,⟨Z2348,Z6078,Z2348,Z2348⟩,⟨(R (R Z3227 u94 94) u118 118),Z6859,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z567,(R Z4488 u106 106),Z567,Z567⟩,⟨Z1499,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2533 113),Z6256,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,(R Z7158 u44 44),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3688,(R (R Z7635 u30 30) u94 94),(R u65 Z29 65)⟩,⟨(R u15 Z768 15),(R Z4884 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),(R Z5709 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R (R (R Z6528 u30 30) u94 94) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R Z7834 u44 44),(R u65 Z227 65)⟩,⟨(R u88 Z1105 88),(R Z5032 u76 76),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2145,Z5970,Z2145,Z2145⟩,⟨Z3089,Z6736,Z3089,Z3089⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4206 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1349,(R (R (R Z5211 u20 20) u84 84) u96 96),Z1349,Z1349⟩,⟨(R u102 Z2376 102),(R (R Z6128 u30 30) u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3252 127),Z6907,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4576,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5330,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2571 113),Z6312,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3454,Z7234,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z7663,(R u65 Z63 65)⟩,⟨(R Z888 u20 20),(R (R (R Z4927 u20 20) u76 76) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u102 Z1968 102),(R Z5750 u96 96),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6564 u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z281,(R Z4006 u96 96),Z281,Z281⟩,⟨Z1181,(R (R Z5065 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2236,Z5998,Z2236,Z2236⟩,⟨(R u122 Z3113 122),(R (R Z6768 u30 30) u94 94),(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨Z463,(R (R Z4234 u20 20) u84 84),Z463,Z463⟩,⟨Z1397,(R (R (R Z5236 u20 20) u84 84) u96 96),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6174,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z6989 u30 30) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4668 u106 106),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1786,(R Z5399 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2635 113),Z6418,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,(R Z7283 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R (R Z7701 u30 30) u94 94),(R u65 Z116 65)⟩,⟨Z961,(R Z4962 u76 76),Z961,Z961⟩,⟨(R u104 Z2063 104),(R Z5818 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u122 Z2992 122),Z6614,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4084 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1262,(R (R Z5141 u96 96) u106 106),Z1262,Z1262⟩,⟨Z2300,Z6032,Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R Z6833 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4356,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5263 u20 20) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2511 49),Z6211,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,(R (R Z7107 u30 30) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),Z4726,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,(R Z5538 u96 96),Z1817,Z1817⟩,⟨(R Z2695 u84 84),(R Z6474 u44 44),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3613,(R Z7365 u44 44),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3652,(R Z7463 u44 44),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R (R Z4782 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1857 104),(R Z5605 u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2775,(R (R (R Z6515 u30 30) u44 44) u94 94),Z2775,Z2775⟩⟩,⟨⟨(R Z190 u84 84),Z3858,(R Z7766 u118 118),(R Z190 u84 84)⟩,⟨Z1070,(R (R Z5006 u76 76) u96 96),Z1070,Z1070⟩,⟨Z2105,(R (R Z5911 u30 30) u94 94),Z2105,Z2105⟩,⟨(R u63 Z3037 63),Z6713,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4170,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1317,(R (R Z5195 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2354,Z6090,Z2354,Z2354⟩,⟨(R u63 Z3235 63),Z6871,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4498,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5300 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),(R Z6275 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,Z7167,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3703,(R (R (R Z7641 u30 30) u94 94) u118 118),Z35⟩,⟨Z811,Z4900,Z811,Z811⟩,⟨(R u102 Z1906 102),(R (R Z5725 u96 96) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2849 127),Z6538,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R (R Z7846 u44 44) u118 118),(R u65 Z239 65)⟩,⟨Z1129,(R (R Z5038 u76 76) u106 106),Z1129,Z1129⟩,⟨(R (R Z2162 u44 44) u58 58),Z5983,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R (R Z3097 u44 44) u58 58),Z6742,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4211 u20 20) u84 84) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R (R Z5222 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u102 Z2383 102),Z6135,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3256 127),Z6936,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4628,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5363 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R Z6332 u44 44),Z2594,Z2594⟩,⟨Z3460,(R (R Z7244 u30 30) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3746,Z7675,(R u65 Z67 65)⟩,⟨(R Z911 u84 84),(R (R (R Z4932 u20 20) u76 76) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z2002 u40 40),Z5763,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2927 49),(R Z6583 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z287,(R Z4024 u106 106),Z287,Z287⟩,⟨(R u88 Z1224 88),(R (R Z5069 u20 20) u84 84),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z3117,Z6790,Z3117,Z3117⟩⟩,⟨⟨Z472,(R (R Z4239 u20 20) u84 84),Z472,Z472⟩,⟨Z1404,(R (R Z5243 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2454,Z6186,Z2454,Z2454⟩,⟨(R u63 Z3274 63),(R Z6999 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z708,Z4680,Z708,Z708⟩,⟨Z1791,Z5411,Z1791,Z1791⟩,⟨Z2664,Z6435,Z2664,Z2664⟩,⟨Z3528,Z7297,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R (R (R Z7723 u30 30) u44 44) u94 94),(R u65 Z127 65)⟩,⟨(R Z966 u84 84),(R (R Z4972 u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5827,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u122 Z3004 122),(R Z6623 u118 118),(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4104 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1268,Z5149,Z1268,Z1268⟩,⟨Z2319,Z6042,Z2319,Z2319⟩,⟨(R u127 Z3165 127),(R (R (R Z6837 u30 30) u94 94) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4424,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1465,(R (R (R Z5267 u20 20) u84 84) u96 96),Z1465,Z1465⟩,⟨(R u49 Z2517 49),Z6219,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3326,(R (R Z7120 u30 30) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4740 u76 76) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1828,Z5543,Z1828,Z1828⟩,⟨(R Z2699 u84 84),Z6483,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3617,Z7424,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R Z7573 u44 44),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R Z4792 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z1863 104),Z5630,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2779 u38 38),(R (R Z6519 u30 30) u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z194,Z3864,Z7784,Z194⟩,⟨Z1075,(R (R Z5010 u76 76) u96 96),Z1075,Z1075⟩,⟨Z2122,Z5954,Z2122,Z2122⟩,⟨(R u127 Z3051 127),(R (R Z6720 u30 30) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4184,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u122 Z1324 122),(R (R (R Z5201 u20 20) u84 84) u106 106),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2361,Z6107,Z2361,Z2361⟩,⟨(R u63 Z3241 63),Z6878,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4508,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5307 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6287 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z7192,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R Z7647 u44 44),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4914 u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5730 u96 96),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2859,Z6548,Z2859,Z2859⟩⟩,⟨⟨Z258,(R Z3976 u76 76),Z258,Z258⟩,⟨(R Z1154 u24 24),(R Z5052 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2211 u44 44),(R (R Z5987 u30 30) u94 94),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3105,Z6749,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4215 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1382,(R (R Z5227 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2390,(R Z6151 u44 44),Z2390,Z2390⟩,⟨(R u127 Z3261 127),Z6972,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,Z4644,Z669,Z669⟩,⟨(R Z1734 u38 38),(R Z5370 u96 96),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2610 49),(R Z6344 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z7252 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,Z7682,(R u65 Z71 65)⟩,⟨Z915,(R (R (R Z4936 u20 20) u76 76) u84 84),Z915,Z915⟩,⟨(R u104 Z2010 104),(R Z5768 u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6591,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u102 Z291 102),Z4036,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u88 Z1232 88) u96 96),Z5083,(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2285,Z6014,Z2285,Z2285⟩,⟨(R u63 Z3126 63),Z6819,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z480,(R (R Z4248 u20 20) u84 84),Z480,Z480⟩,⟨Z1413,(R (R (R Z5247 u20 20) u84 84) u96 96),Z1413,Z1413⟩,⟨(R Z2478 u40 40),Z6194,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3295 127),(R Z7027 u44 44),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z719,Z4696,Z719,Z719⟩,⟨Z1808,Z5517,Z1808,Z1808⟩,⟨(R Z2671 u20 20),(R (R Z6450 u30 30) u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3553,(R Z7341 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R (R (R Z7728 u30 30) u94 94) u118 118),Z139⟩,⟨Z1025,(R Z4976 u76 76),Z1025,Z1025⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5839 u106 106),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u122 Z3013 122),Z6663,(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4116 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1282,Z5166,Z1282,Z1282⟩,⟨Z2339,(R (R Z6058 u30 30) u94 94),Z2339,Z2339⟩,⟨Z3191,Z6845,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z518 15),Z4452,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R (R Z5273 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R Z6226 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R (R (R Z7126 u30 30) u94 94) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),(R Z4761 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5560,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),(R (R Z6495 u30 30) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R Z7432 u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R (R (R Z7586 u30 30) u94 94) u118 118),(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R Z4858 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1886,(R Z5658 u96 96),Z1886,Z1886⟩,⟨(R u63 Z2824 63),(R (R Z6524 u30 30) u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R Z7794 u118 118),(R u1 Z213 1)⟩,⟨Z1086,(R Z5017 u76 76),Z1086,Z1086⟩,⟨(R Z2134 u106 106),Z5963,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),Z6727,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4196 u20 20) u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u122 Z1334 122),(R (R Z5205 u20 20) u84 84),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R Z2370 u38 38),Z6122,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3248 127),(R (R Z6890 u30 30) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4542 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5311 u20 20) u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),(R (R Z6305 u30 30) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,(R (R Z7227 u30 30) u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R Z7655 u44 44),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1959 102),(R (R Z5735 u96 96) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6555,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z271 u38 38),Z3992,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u88 Z1161 88),(R (R Z5059 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2218,Z5992,Z2218,Z2218⟩,⟨(R u122 Z3109 122),(R Z6759 u44 44),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4223 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1392,(R (R Z5231 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6159,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6980 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R Z4656 u106 106),Z689,Z689⟩,⟨(R u102 Z1757 102),Z5380,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2624 113),Z6410,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,Z7262,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R (R (R Z7692 u30 30) u44 44) u94 94),(R u1 Z91 1)⟩,⟨(R Z939 u20 20),(R Z4944 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5779,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2953 113),Z6606,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z300,(R (R (R Z4056 u20 20) u76 76) u84 84),Z300,Z300⟩,⟨Z1236,Z5112,Z1236,Z1236⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6022 u118 118),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3140 63),(R Z6827 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z484,Z4302,Z484,Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z5258 u20 20) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u104 Z2498 104),Z6199,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3317,(R (R Z7042 u30 30) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z723 u94 94),Z4712,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1812,(R Z5532 u96 96),Z1812,Z1812⟩,⟨Z2681,Z6460,Z2681,Z2681⟩,⟨Z3589,(R (R Z7350 u30 30) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3826,Z7738,Z152⟩,⟨Z1048,(R Z4985 u76 76),Z1048,Z1048⟩,⟨(R u104 Z2081 104),(R Z5846 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u122 (R Z3017 u106 106) 122),(R Z6676 u44 44),(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4124 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R Z5175 u106 106),Z1287,Z1287⟩,⟨Z2343,Z6064,Z2343,Z2343⟩,⟨(R (R Z3202 u30 30) u58 58),(R Z6851 u44 44),(R (R Z3202 u30 30) u58 58),(R (R Z3202 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4470 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1494 u94 94),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2529 113),Z6248,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,Z7134,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4772 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1849 104),Z5572,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2743 113),(R (R Z6500 u30 30) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R (R Z7440 u30 30) u94 94),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R Z7451 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),(R (R Z4779 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1854,(R (R Z5601 u96 96) u106 106),Z1854,Z1854⟩,⟨Z2764,(R (R Z6511 u30 30) u94 94),Z2764,Z2764⟩⟩,⟨⟨Z174,Z3831,(R Z7760 u44 44),Z174⟩,⟨Z1057,(R (R Z5002 u76 76) u96 96),Z1057,Z1057⟩,⟨Z2089,Z5865,Z2089,Z2089⟩,⟨(R u63 Z3030 63),(R Z6694 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4160,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1302,Z5187,Z1302,Z1302⟩,⟨Z2349,(R Z6082 u44 44),Z2349,Z2349⟩,⟨(R u63 Z3232 63),Z6860,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z568,Z4492,Z568,Z568⟩,⟨Z1553,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z6260,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R Z7163 u44 44),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,(R (R (R Z7638 u30 30) u44 44) u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R Z4885 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,(R (R Z5710 u96 96) u106 106),Z1897,Z1897⟩,⟨(R u127 Z2841 127),Z6534,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3880,(R (R Z7835 u44 44) u118 118),(R u65 Z232 65)⟩,⟨Z1108,(R Z5034 u76 76),Z1108,Z1108⟩,⟨Z2154,Z5978,Z2154,Z2154⟩,⟨(R (R Z3094 u44 44) u58 58),(R (R Z6737 u30 30) u94 94),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4208 u20 20) u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,(R (R Z5214 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2377,Z6131,Z2377,Z2377⟩,⟨(R u127 Z3253 127),Z6908,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4580,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5333 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6314,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3455,(R Z7236 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,Z7664,(R u65 Z64 65)⟩,⟨Z889,(R (R (R Z4929 u20 20) u76 76) u84 84),Z889,Z889⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5751 u96 96),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6570,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u102 Z282 102),Z4010,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 Z1211 88),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2237,Z5999,Z2237,Z2237⟩,⟨Z3114,(R (R Z6782 u30 30) u94 94),Z3114,Z3114⟩⟩,⟨⟨Z465,(R (R Z4236 u20 20) u84 84),Z465,Z465⟩,⟨Z1398,(R (R Z5237 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6176,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),(R (R (R Z6990 u30 30) u94 94) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4672 u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1787,(R Z5400 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2636 113),Z6428,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R Z7284 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R (R Z7702 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z963,(R Z4966 u76 76),Z963,Z963⟩,⟨(R u104 Z2064 104),(R Z5819 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u122 Z2995 122),Z6615,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4092 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1264,(R Z5144 u96 96),Z1264,Z1264⟩,⟨Z2303,Z6034,Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R (R (R Z6834 u30 30) u44 44) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4364,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z5264 u20 20) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2514 49),Z6212,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,Z7114,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z731 15),Z4732,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,(R Z5539 u96 96),Z1818,Z1818⟩,⟨(R Z2696 u84 84),(R Z6475 u44 44),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3614,(R (R Z7390 u44 44) u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R (R Z7481 u44 44) u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),(R (R Z4783 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1859,(R Z5606 u96 96),Z1859,Z1859⟩,⟨(R Z2776 u38 38),(R (R (R Z6516 u30 30) u44 44) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3860,(R Z7771 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨Z1071,(R (R Z5007 u76 76) u96 96),Z1071,Z1071⟩,⟨Z2107,Z5915,Z2107,Z2107⟩,⟨(R u127 Z3045 127),Z6714,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4174,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u122 Z1318 122),(R (R (R Z5197 u20 20) u84 84) u96 96),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2355,(R Z6094 u118 118),Z2355,Z2355⟩,⟨(R u63 Z3238 63),(R Z6874 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4500,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5302 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6276 u44 44),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,(R (R Z7177 u30 30) u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,Z7643,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1911,(R Z5726 u96 96),Z1911,Z1911⟩,⟨(R u127 Z2850 127),Z6539,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3895,Z244,Z244⟩,⟨Z1141,(R (R Z5041 u76 76) u106 106),Z1141,Z1141⟩,⟨Z2189,Z5984,Z2189,Z2189⟩,⟨(R u122 Z3099 122),(R Z6743 u44 44),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4212 u20 20) u84 84) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1370,(R (R Z5223 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2384,Z6136,Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z6937,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4632,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R Z5365 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2596 49),Z6335,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,(R (R Z7245 u30 30) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3747,(R Z7678 u44 44),(R u65 Z68 65)⟩,⟨(R Z912 u84 84),(R (R (R Z4933 u20 20) u76 76) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u104 Z2004 104),Z5764,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2929 49),(R Z6584 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z288 102),Z4028,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R Z5070 u20 20) u84 84),(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2273,(R Z6010 u44 44),Z2273,Z2273⟩,⟨Z3122,(R Z6791 u118 118),Z3122,Z3122⟩⟩,⟨⟨Z474,(R (R Z4240 u20 20) u84 84),Z474,Z474⟩,⟨Z1406,(R (R Z5244 u20 20) u84 84),Z1406,Z1406⟩,⟨(R (R Z2475 u40 40) u44 44),Z6188,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3291 127),(R Z7004 u44 44),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z710,Z4684,Z710,Z710⟩,⟨Z1797,Z5414,Z1797,Z1797⟩,⟨Z2668,Z6439,Z2668,Z2668⟩,⟨Z3536,(R (R Z7321 u30 30) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R (R (R Z7724 u30 30) u44 44) u94 94),(R u65 Z128 65)⟩,⟨(R Z967 u84 84),(R Z4973 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5828,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u122 Z3006 122),(R Z6655 u44 44),(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4106 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,(R Z5150 u106 106),Z1273,Z1273⟩,⟨Z2326,Z6050,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6842,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4432,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1467,(R (R Z5269 u20 20) u84 84),Z1467,Z1467⟩,⟨(R u49 Z2518 49),Z6220,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R (R (R Z7123 u30 30) u44 44) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z737 15),(R Z4747 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1834,(R Z5544 u106 106),Z1834,Z1834⟩,⟨Z2700,(R Z6486 u118 118),Z2700,Z2700⟩,⟨Z3618,Z7425,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R (R (R Z7583 u30 30) u44 44) u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),Z4834,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1864,Z5631,Z1864,Z1864⟩,⟨Z2806,(R (R Z6520 u30 30) u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R Z7787 u44 44),(R u1 Z200 1)⟩,⟨Z1076,(R (R Z5011 u76 76) u96 96),Z1076,Z1076⟩,⟨(R Z2130 u106 106),Z5958,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),Z6721,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4190 u20 20) u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1328,(R (R Z5202 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2364,Z6108,Z2364,Z2364⟩,⟨(R u63 Z3242 63),(R Z6879 u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,(R Z4514 u96 96),Z618,Z618⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5308 u20 20) u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2544 49),(R Z6288 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,Z7193,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,Z7648,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4917 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5731 u96 96),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2870,(R Z6551 u44 44),Z2870,Z2870⟩⟩,⟨⟨Z261,Z3978,Z261,Z261⟩,⟨(R u88 Z1156 88),(R Z5053 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2212 u44 44),(R (R Z5988 u30 30) u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3106,(R (R Z6753 u30 30) u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4216 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1388,Z1388⟩,⟨(R u102 Z2394 102),(R Z6152 u44 44),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3263 127),Z6973,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R Z4652 u106 106),Z671,Z671⟩,⟨(R Z1735 u38 38),(R Z5372 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2621 113),Z6402,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z7254,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z87,Z3759,(R Z7685 u118 118),Z87⟩,⟨Z917,(R Z4938 u76 76),Z917,Z917⟩,⟨Z2029,(R Z5769 u106 106),Z2029,Z2029⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6594 u118 118),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u102 Z292 102),Z4040,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5104 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2289 u106 106),Z6015,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3127 63),Z6820,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z481,(R (R Z4250 u20 20) u84 84),Z481,Z481⟩,⟨(R Z1415 u20 20),(R (R Z5248 u20 20) u84 84),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6195,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3296 127),(R Z7028 u44 44),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4700,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1809,Z5518,Z1809,Z1809⟩,⟨(R Z2672 u20 20),(R (R Z6451 u30 30) u94 94),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3566,(R (R Z7343 u30 30) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R (R (R Z7730 u30 30) u94 94) u118 118),Z141⟩,⟨Z1037,(R Z4977 u76 76),Z1037,Z1037⟩,⟨(R u104 Z2073 104),(R Z5842 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z6666 u118 118),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4121 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1283,Z5168,Z1283,Z1283⟩,⟨Z2340,(R (R Z6059 u30 30) u94 94),Z2340,Z2340⟩,⟨(R (R Z3199 u30 30) u58 58),(R Z6846 u118 118),(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨(R u15 Z519 15),Z4456,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,(R (R Z5274 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R Z6227 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3355,Z7128,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4768 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1845 104),Z5562,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2719 49),(R (R Z6496 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R (R Z7434 u30 30) u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R Z7592 u44 44),(R u65 Z26 65)⟩,⟨(R u15 Z765 15),Z4877,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1892 u38 38),Z5683,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R (R (R Z6525 u30 30) u94 94) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R Z7808 u44 44),(R u65 Z221 65)⟩,⟨Z1095,(R (R Z5029 u76 76) u106 106),Z1095,Z1095⟩,⟨Z2135,Z5964,Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z6728,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4200 u20 20) u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1335 u94 94),(R (R Z5206 u20 20) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2372 u38 38),(R (R Z6125 u30 30) u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3249 127),Z6891,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4560,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5312 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z6306 u30 30) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3439,Z7228,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,Z7657,(R u1 Z44 1)⟩,⟨Z864,(R (R (R Z4924 u20 20) u76 76) u84 84),Z864,Z864⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5737 u96 96) u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u88 Z2892 88),Z6559,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z272 u38 38),Z4000,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1162 88),(R (R Z5060 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2219,Z5994,Z2219,Z2219⟩,⟨(R u122 Z3110 122),Z6760,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z455,(R (R Z4224 u20 20) u84 84),Z455,Z455⟩,⟨Z1393,(R (R Z5232 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6163 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R (R Z6982 u30 30) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4658 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1762 u106 106),Z5381,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2632 113),Z6411,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,(R Z7263 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7694 u30 30) u94 94),(R u1 Z92 1)⟩,⟨(R Z940 u20 20),(R (R Z4945 u76 76) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5783,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2955 113),Z6607,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4072 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1248,(R Z5116 u96 96),Z1248,Z1248⟩,⟨(R Z2293 u76 76),(R Z6023 u118 118),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u127 Z3151 127),(R (R Z6829 u30 30) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z485,Z4320,Z485,Z485⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R (R Z5260 u20 20) u84 84) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2503,Z6200,Z2503,Z2503⟩,⟨Z3318,(R Z7048 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z726 15),Z4714,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1813,(R Z5534 u96 96),Z1813,Z1813⟩,⟨Z2687,Z6463,Z2687,Z2687⟩,⟨Z3591,(R (R (R Z7351 u30 30) u94 94) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z159,Z3827,(R Z7739 u118 118),Z159⟩,⟨Z1049,(R Z4987 u76 76),Z1049,Z1049⟩,⟨Z2083,(R Z5847 u106 106),Z2083,Z2083⟩,⟨Z3018,(R Z6679 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z349,Z4142,Z349,Z349⟩,⟨Z1288,(R Z5177 u106 106),Z1288,Z1288⟩,⟨Z2344,Z6066,Z2344,Z2344⟩,⟨(R (R Z3203 u30 30) u58 58),Z6852,(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z555 79),Z4476,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1495 u94 94),(R (R Z5288 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2530 113),(R (R Z6250 u30 30) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,Z7141,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4773 u20 20) u84 84) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1850 104),Z5581,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2744 113),(R (R Z6502 u30 30) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3641,(R (R Z7441 u30 30) u94 94),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27573 ok27573)
