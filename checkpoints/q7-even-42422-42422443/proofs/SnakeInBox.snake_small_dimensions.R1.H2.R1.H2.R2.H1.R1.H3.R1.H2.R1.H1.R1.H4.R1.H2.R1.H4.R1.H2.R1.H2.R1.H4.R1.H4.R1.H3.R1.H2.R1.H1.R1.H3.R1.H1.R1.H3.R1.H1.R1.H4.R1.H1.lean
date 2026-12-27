import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s33667 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 1319069) (lf 9298140914424935563348) (lf 1319069) (lf 1319069)) (node (lf 128656686538890) (lf 801717702841630732) (lf 128656686538890) (lf 128656686538890)) (node (lf 16040714415) (lf 1098989367538040880) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 8043555121041219354652) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 105015306240036) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 9002776801278559600660) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693423836756623416) (lf 9002902928456405270596) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1204243) (lf 7822257251347178405932) (lf 1204243) (lf 1204243)) (node (lf 4094107699) (lf 990896933730746424) (lf 4094107699) (lf 4094107699)) (node (lf 8191345281055680184474) (lf 882798990016725028) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056383)) (node (node (lf 14698111123) (lf 131953878499386) (lf 14698111123) (lf 14698111123)) (node (lf 138001260109979) (lf 891787497707962376) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 7674674288259443916838) (lf 7852630117) (lf 7852630117)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 1004423672310235144) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532684431) (lf 882782497342357516) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 7231970451485188653106) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720901) (lf 116558702215196) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926672416781) (lf 122610311200804) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330785941) (lf 7674647256766074994708) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615675) (lf 9003002015344788996178) (lf 8389615675) (lf 8389615675))) (node (node (lf 5704491029) (lf 136350985551916) (lf 5704491029) (lf 5704491029)) (node (lf 4093943829) (lf 1004423676470984774) (lf 4093943829) (lf 4093943829)) (node (lf 139103322218715) (lf 828760191729549348) (lf 139103322218715) (lf 139103322218715)) (lf 17249050849)) (node (node (lf 86322065875085) (lf 123159127523406) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399599773) (lf 828737101985349640) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911015) (lf 7231952432688632627242) (lf 16040911015) (lf 16040911015)) (lf 3293509))) (node (node (node (lf 4764917767) (lf 94567664025616) (lf 4764917767) (lf 4764917767)) (node (lf 22542605918217) (lf 1004423672578670604) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 7748515293456293724172) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664576213) (lf 7305793459875714990136) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745239183) (lf 8264916056523206393896) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971431) (lf 105015306240048) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134423) (lf 7748479269057321205780) (lf 14430134423) (lf 14430134423)) (lf 68727329366077)) (node (node (lf 12282159251) (lf 102266258800686) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 134153237332076) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 909830483788398628) (lf 794719) (lf 794719)) (lf 3457297)) (node (node (lf 6936696433977169445004) (lf 131956025983066) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 7674674271766769500168) (lf 1613893) (lf 1613893)) (node (lf 136355549839528) (lf 990889780730806320) (lf 136355549839528) (lf 136355549839528)) (lf 3162451))) (node (node (node (lf 9731907719) (lf 136349106503696) (lf 9731907719) (lf 9731907719)) (node (lf 32438747504683) (lf 1004411578487455764) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668972421138) (lf 828743699055018004) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7986667575) (lf 9002956965054864048184) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429028706310520840) (lf 136350717116456) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 62125695672337) (lf 1004413779524010034) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354475983060) (lf 936830093601931284) (lf 136354475983060) (lf 136354475983060)) (lf 1139548161054572732)) (node (node (lf 1515669) (lf 116560447045686) (lf 1515669) (lf 1515669)) (node (lf 136351858475176) (lf 6936642379230459625480) (lf 136351858475176) (lf 136351858475176)) (node (lf 15101304993) (lf 114356457701412) (lf 15101304993) (lf 15101304993)) (lf 3309861)) (node (node (lf 1319055) (lf 131955623329876) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442438) (lf 8117513223126915891208) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13429788193594314407980) (lf 945859281344233520) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 1843361) (lf 9298167939321234718810) (lf 1843361) (lf 1843361)) (node (lf 44535523139655) (lf 891789696731217932) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510795824) (lf 1098992666072973360) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624500363) (lf 100066027552796) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416811) (lf 105015977410596) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327672045637) (lf 882786895388868628) (lf 64327672045637) (lf 64327672045637)) (node (lf 2040055) (lf 9002947964452679057476) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 117659287601196) (lf 10134659219) (lf 10134659219)) (node (lf 4094058533) (lf 1098983324787834936) (lf 4094058533) (lf 4094058533)) (node (lf 1810525) (lf 1098971775351734308) (lf 1810525) (lf 1810525)) (lf 1958111)) (node (node (lf 8043618171440365453450) (lf 8855419042361449857082) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 74774038741000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 8117504232420335550502) (lf 7852564517) (lf 7852564517)) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 1099000913752653832) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125265038) (lf 1098955282677366796) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315731) (lf 9002857882564526833714) (lf 16846315731) (lf 16846315731))) (node (node (lf 6346382602072256233604) (lf 131951865233436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59927477723149) (lf 134155384815652) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416773) (lf 6936804515414115024916) (lf 16443416773) (lf 16443416773)) (lf 16980599019)) (node (node (lf 117108525670547) (lf 8855364991469339918380) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363716799950966112276) (lf 122609103372362) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 139103053766813) (lf 936846584397053988) (lf 139103053766813) (lf 139103053766813)) (lf 3162371)) (node (node (lf 121506572230797) (lf 117661971955796) (lf 121506572230797) (lf 121506572230797)) (node (lf 103916332482716) (lf 936823494652854280) (lf 103916332482716) (lf 103916332482716)) (node (lf 16712081639) (lf 846770195682263082) (lf 16712081639) (lf 16712081639)) (lf 3457353))) (node (node (node (lf 11208302727) (lf 95667175669776) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061861) (lf 860278798225293332) (lf 31339370061861) (lf 31339370061861)) (node (lf 132505178595473) (lf 9002902897670079692812) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104664461525) (lf 882806689282687032) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222791) (lf 95668786282536) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260774) (lf 107764957872176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116066455) (lf 7305793440084505690132) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792886373586534460)) (node (node (lf 14429905047) (lf 117659421818926) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 6789032397843495747592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 103361341259812) (lf 1843423) (lf 1843423)) (lf 3326229)) (node (node (lf 8117414155484147122316) (lf 136354475212896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15302434948) (lf 7305757404690416893960) (lf 15302434948) (lf 15302434948)) (node (lf 7315742763) (lf 882806686598234160) (lf 7315742763) (lf 7315742763)) (lf 3342675))) (node (node (node (lf 92918464454789) (lf 119856431841296) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082665643) (lf 945860935041040404) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361377491) (lf 936830091722522644) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 7674728343549600366652) (lf 16712130743) (lf 16712130743))) (node (node (lf 79724190736521) (lf 117659019165736) (lf 79724190736521) (lf 79724190736521)) (node (lf 11216124826914660876304) (lf 1004423675128807474) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 67626072694859) (lf 9003001981259928535060) (lf 67626072694859) (lf 67626072694859)) (lf 1007735)) (node (node (lf 1515657) (lf 131953610063926) (lf 1515657) (lf 1515657)) (node (lf 94902964506261946789871642) (lf 7674512142180183867400) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 120953527566372) (lf 876645) (lf 876645)) (lf 3424553)) (node (node (lf 1269903) (lf 123159664394326) (lf 1269903) (lf 1269903)) (node (lf 5436383241) (lf 666609713080860684) (lf 5436383241) (lf 5436383241)) (node (lf 7584211023) (lf 891820483057057840) (lf 7584211023) (lf 7584211023)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 105012487553032) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 1098955282677268492) (lf 131405666967755) (lf 131405666967755)) (node (lf 17248952529) (lf 120953527566384) (lf 17248952529) (lf 17248952529))) (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898317) (lf 108864469516324) (lf 33538124898317) (lf 33538124898317)) (node (lf 12544308438262509879364) (lf 945837291111579668) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712114361) (lf 1098986069003436100) (lf 16712114361) (lf 16712114361))) (node (node (lf 12013723795) (lf 136350985551916) (lf 12013723795) (lf 12013723795)) (node (lf 7852154917) (lf 105015977803836) (lf 7852154917) (lf 7852154917)) (node (lf 68725718605909) (lf 107756703318052) (lf 68725718605909) (lf 68725718605909)) (lf 8658067577)) (node (node (lf 51131384569877) (lf 1785946) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124077) (lf 7231871349203642138632) (lf 4094124077) (lf 4094124077)) (node (lf 16443547845) (lf 846770192460939306) (lf 16443547845) (lf 16443547845)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 819750800968704134) (lf 122604942032908) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7583965263) (lf 7231952416195958210572) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 9002947954557074407474) (lf 2007157) (lf 2007157))) (node (node (lf 774704907278172292) (lf 8265096193911231774748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103365704237196) (lf 1098983323579875366) (lf 103365704237196) (lf 103365704237196)) (node (lf 134705007206549) (lf 7748461254658811691028) (lf 134705007206549) (lf 134705007206549)) (lf 16846315707)) (node (node (lf 954848892909928580) (lf 8265123224305089069100) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 1098992666073096272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053717661) (lf 882806686598234148) (lf 139103053717661) (lf 139103053717661)) (lf 3293443)) (node (node (lf 121506840682645) (lf 136353669906516) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135011022429847708) (lf 1098953083654111240) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16175112361) (lf 891806191956049962) (lf 16175112361) (lf 16175112361)) (lf 3244363))) (node (node (node (lf 11208417415) (lf 102264245534736) (lf 11208417415) (lf 11208417415)) (node (lf 10920724719606218145800) (lf 860285395295158292) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131955422773392) (lf 9002947933666353479692) (lf 131955422773392) (lf 131955422773392)) (node (lf 1117027414004498644) (lf 9002902921859335503928) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1187857) (lf 102265856147496) (lf 1187857) (lf 1187857)) (node (lf 26941189365801) (lf 122610311200816) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761493) (lf 882786898073387028) (lf 1761493) (lf 1761493)) (lf 141304224719069)) (node (node (lf 12416376969) (lf 136351119769646) (lf 12416376969) (lf 12416376969)) (node (lf 1515577) (lf 630578721870413832) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 107759387836452) (lf 1843297) (lf 1843297)) (lf 3473693)) (node (node (lf 270351) (lf 138555109113976) (lf 270351) (lf 270351)) (node (lf 5839118407) (lf 7674728314962298044424) (lf 5839118407) (lf 5839118407)) (node (lf 16846250187) (lf 945857082320945200) (lf 16846250187) (lf 16846250187)) (lf 3408215))) (node (node (node (lf 1138699) (lf 138548129792016) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 105013293449236) (lf 129205167038635) (lf 129205167038635)) (node (lf 1089990970954121427) (lf 747678905225494548) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16577781943) (lf 891816087560699964) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697043081) (lf 136350717116456) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213631667) (lf 1004406083345154104) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733439131) (lf 846767993437601828) (lf 121510733439131) (lf 121510733439131)) (lf 2105595)) (node (node (lf 3959660571) (lf 123157516910646) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 9002677715489687502856) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 828753594659766310) (lf 1892581) (lf 1892581)) (lf 3309867)) (node (node (lf 1564823) (lf 136354072559706) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 6936642381429482881036) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 990899676335603760) (lf 16175194347) (lf 16175194347)) (lf 3228003)))) (node (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 860285394489851912) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967695) (lf 765688909715030028) (lf 131405666967695) (lf 131405666967695)) (node (lf 7986896979) (lf 7305739413381651562546) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887652997286160605188) (lf 131951865233436) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 26941055082509) (lf 122609505796132) (lf 26941055082509) (lf 26941055082509)) (node (lf 16443416787) (lf 6789203541226405904404) (lf 16443416787) (lf 16443416787)) (node (lf 17249018041) (lf 9002947967751213940810) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161436819) (lf 117659287601196) (lf 14161436819) (lf 14161436819)) (node (lf 7852236857) (lf 1004423676336767044) (lf 7852236857) (lf 7852236857)) (node (lf 53332555767837) (lf 115454224236580) (lf 53332555767837) (lf 53332555767837)) (lf 8658034785)) (node (node (lf 85837127663781805736280084) (lf 2064508) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860061) (lf 9002758780282980319240) (lf 68723570860061) (lf 68723570860061)) (node (lf 2023655) (lf 990885382684278826) (lf 2023655) (lf 2023655)) (lf 3178821))) (node (node (node (lf 882786900221427845) (lf 92368640737296) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1035927981531652230) (lf 1004403881369075724) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62127843434513) (lf 9002839847275296391180) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566549) (lf 7674692312553558081592) (lf 8389566549) (lf 8389566549))) (node (node (lf 5301739535) (lf 9298167905236374257692) (lf 5301739535) (lf 5301739535)) (node (lf 26941189349415) (lf 1004403883382341674) (lf 26941189349415) (lf 26941189349415)) (node (lf 12618104422856248672278) (lf 7231970434992514236436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9298289549712696230074)) (node (node (lf 1237139) (lf 100067235512366) (lf 1237139) (lf 1237139)) (node (lf 101717107957911) (lf 1099000918718709842) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520860) (lf 101162317971492) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3178765)) (node (node (lf 103914386137229) (lf 131955757547606) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 9002812823478508863496) (lf 516143) (lf 516143)) (node (lf 1117024664420122792) (lf 828760191729549360) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3440975))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (node (lf 11342766217) (lf 860290892853379092) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 1098955282677858316) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 8117504242315940200504) (lf 8121147507) (lf 8121147507))) (node (node (lf 44533509398541) (lf 116559507521576) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695688745) (lf 1004403883919212594) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711950549) (lf 7674755343157132083220) (lf 16711950549) (lf 16711950549)) (lf 1153060609606975708)) (node (node (lf 12416458901) (lf 9150512897748741242926) (lf 12416458901) (lf 12416458901)) (node (lf 8120639529) (lf 6272559592575707807752) (lf 8120639529) (lf 8120639529)) (node (lf 106390194929471084095471648) (lf 1098987168514752548) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3522847)) (node (node (lf 778263) (lf 136353267253326) (lf 778263) (lf 778263)) (node (lf 126458200178887) (lf 9002920909869565952008) (lf 126458200178887) (lf 126458200178887)) (node (lf 68727060930605) (lf 882808885621522480) (lf 68727060930605) (lf 68727060930605)) (lf 3359067))) (node (node (node (lf 9597722763) (lf 92369446043676) (lf 9597722763) (lf 9597722763)) (node (lf 1053944579064430763) (lf 105014500835364) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1089990970954113170) (lf 7748380189865518874644) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1693423836756623476) (lf 9002947960054632546364) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 936828446616682632) (lf 100067101294636) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133053390700723) (lf 909832140437930040) (lf 133053390700723) (lf 133053390700723)) (node (lf 138003407855819) (lf 91266713174052) (lf 138003407855819) (lf 138003407855819)) (lf 2105535)) (node (node (lf 10537361547) (lf 116560715481146) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 801715503818375176) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 1098969576328527910) (lf 1990887) (lf 1990887)) (lf 3211569)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 666609717912698892) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 945864778902454320) (lf 16040943823) (lf 16040943823)) (lf 3244397))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 9298167936022699835476) (lf 10805813393) (lf 10805813393)) (node (lf 128657491845258) (lf 828739301008506892) (lf 128657491845258) (lf 128657491845258)) (node (lf 8855513644349823500462) (lf 945870276460675120) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 8264916049926136627228) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131685) (lf 122607492284452) (lf 26941055131685) (lf 26941055131685)) (node (lf 64327135158341) (lf 801722100888240148) (lf 64327135158341) (lf 64327135158341)) (node (lf 1693423836756607032) (lf 9002920942854914785348) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 3422724115) (lf 1409068) (lf 3422724115) (lf 3422724115)) (node (lf 3825623077) (lf 1004423675531460664) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956933029675162) (lf 891806189405683748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023663)) (node (node (lf 12550627467) (lf 136351925076026) (lf 12550627467) (lf 12550627467)) (node (lf 138001260044443) (lf 909801896485879816) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 7674728331454972461094) (lf 7315693637) (lf 7315693637)) (lf 3408183))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196615) (lf 1098953083654234120) (lf 96218610196615) (lf 96218610196615)) (node (lf 8781650092566125297862) (lf 936825693676109836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 7305757427780161077298) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743109) (lf 117658213859356) (lf 95117487743109) (lf 95117487743109)) (node (lf 33538124849165) (lf 12818677796) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832804037) (lf 7748434233061047418900) (lf 14832804037) (lf 14832804037)) (lf 8255266875)) (node (node (lf 10182981046450943836164) (lf 138550008840236) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7852236837) (lf 1098987173548294214) (lf 7852236837) (lf 7852236837)) (node (lf 123709890977949) (lf 846774590507466788) (lf 123709890977949) (lf 123709890977949)) (lf 17249018097)) (node (node (lf 103914386186389) (lf 131955220676686) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100906021037) (lf 846751500763267080) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577781959) (lf 7453313361573549899818) (lf 16577781959) (lf 16577781959)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 7600833256674315042832) (lf 4765048839) (lf 4765048839)) (node (lf 31339370061863) (lf 1098983321835044876) (lf 31339370061863) (lf 31339370061863)) (node (lf 12396716473473078771728) (lf 882782500026875916) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 139104933028069) (lf 7674728341350577111096) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892722831) (lf 9150359772062875484200) (lf 13892722831) (lf 13892722831)) (node (lf 131403384971407) (lf 105015708942384) (lf 131403384971407) (lf 131403384971407)) (node (lf 16577650887) (lf 8117414150532183326740) (lf 16577650887) (lf 16577650887)) (lf 68727329235005)) (node (node (lf 14429642899) (lf 1425454) (lf 14429642899) (lf 14429642899)) (node (lf 135801968418983) (lf 5460866824533992112136) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 936852081955274788) (lf 778331) (lf 778331)) (lf 3490065)) (node (node (lf 8117288054694580748428) (lf 136354072559706) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221260487139332) (lf 828737105475076104) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1925227) (lf 97863783039024) (lf 1925227) (lf 1925227)) (lf 3227987))) (node (node (node (lf 92918464454791) (lf 138548129792016) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994736881380318609451) (lf 909832138022010900) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 120410953392339) (lf 846758097832935444) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130803) (lf 9003002001051137835064) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907429036952849072140) (lf 138549740404776) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 62125695639569) (lf 1004417078058942514) (lf 62125695639569) (lf 62125695639569)) (node (lf 1794139) (lf 9002947938064399990804) (lf 1794139) (lf 1794139)) (lf 1153060609204125884)) (node (node (lf 12416458889) (lf 117659958689846) (lf 12416458889) (lf 12416458889)) (node (lf 1531963) (lf 7231790284410349322248) (lf 1531963) (lf 1531963)) (node (lf 17248821457) (lf 1098992666072973348) (lf 17248821457) (lf 17248821457)) (lf 3326245)) (node (node (lf 1564833) (lf 136353669906516) (lf 1564833) (lf 1564833)) (node (lf 5436399685) (lf 9002956938666584981512) (lf 5436399685) (lf 5436399685)) (node (lf 13429788191944845590572) (lf 990895278289027120) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3342709) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 122604942254092) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 936825693676011532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323012656) (lf 990907372917112880) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7453250302387237781643) (lf 102265050841116) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898341) (lf 122608163455012) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995510293) (lf 891794094777827348) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130745) (lf 8117513256112264724548) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094675) (lf 119858310889516) (lf 10403094675) (lf 10403094675)) (node (lf 4094058517) (lf 1099000916973879352) (lf 4094058517) (lf 4094058517)) (node (lf 53332555817045) (lf 97859890708516) (lf 53332555817045) (lf 53332555817045)) (lf 1958079)) (node (node (lf 1286173) (lf 1687630) (lf 1286173) (lf 1286173)) (node (lf 9224227824150619963546) (lf 1098953083654012936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 9002947947960004640806) (lf 6778560549) (lf 6778560549)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (node (lf 127004935774343) (lf 860268902083624972) (lf 127004935774343) (lf 127004935774343)) (node (lf 8781650092016033906830) (lf 6789203536828359393292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 9002893911361545863218) (lf 16846315699) (lf 16846315699))) (node (node (lf 702640716170477700) (lf 136349911810076) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915460059277) (lf 860285396503117862) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295802005) (lf 7231952420594004721684) (lf 14295802005) (lf 14295802005)) (lf 16980599003)) (node (node (lf 10537312389) (lf 8855392013067104190508) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 1098989372571549770) (lf 1499191) (lf 1499191)) (node (lf 139103322218709) (lf 97863783039012) (lf 139103322218709) (lf 139103322218709)) (lf 3227907)) (node (node (lf 121508719730843) (lf 119860995244116) (lf 121508719730843) (lf 121508719730843)) (node (lf 138551150198956) (lf 945830694041813000) (lf 138551150198956) (lf 138551150198956)) (node (lf 16175128745) (lf 9002857878166480322602) (lf 16175128745) (lf 16175128745)) (lf 3490121))) (node (node (node (lf 13355786375) (lf 95667175669776) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 860280997248581652) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353681) (lf 7748569336651822268428) (lf 132506252353681) (lf 132506252353681)) (node (lf 9298276040563618513108) (lf 9002893914660080746552) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892706439) (lf 95668786282536) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664260750) (lf 108864469516336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 7674728321559367811092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067245789)) (node (node (lf 10134659209) (lf 119858445107246) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925142) (lf 7231754255613330292744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 1098981670956531748) (lf 1827035) (lf 1827035)) (lf 3375389)) (node (node (lf 8117414157133615890572) (lf 138553498501216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125358554259588) (lf 7674692286165279014920) (lf 125358554259588) (lf 125358554259588)) (node (lf 7181262891) (lf 891813885987192880) (lf 7181262891) (lf 7181262891)) (lf 3391829))) (node (node (node (lf 11342520453) (lf 123154966773776) (lf 11342520453) (lf 11342520453)) (node (lf 96218878664843) (lf 1004418175557320724) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410953375891) (lf 945837291111481364) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 882808888305942588) (lf 16577880279) (lf 16577880279))) (node (node (lf 114908697059469) (lf 119858042454056) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 105015306715186) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1098959680724369428) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007727)) (node (node (lf 828750302433935496) (lf 136351656640566) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 94905178124558541550665770) (lf 7748299118475156291592) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942183) (lf 1098999263142838308) (lf 942183) (lf 942183)) (lf 3522857)) (node (node (lf 1564827) (lf 136353804124246) (lf 1564827) (lf 1564827)) (node (lf 180325276237892) (lf 666609713886167052) (lf 180325276237892) (lf 180325276237892)) (node (lf 7584210991) (lf 909834881834975280) (lf 7584210991) (lf 7584210991)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 122604673597448) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300559) (lf 765688905688498188) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541456) (lf 1098999263142838320) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 9887652990688889487364) (lf 117658213859356) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723179) (lf 122608834625572) (lf 59927477723179) (lf 59927477723179)) (node (lf 12544308438262509879316) (lf 990873288056373268) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114361) (lf 936857581392625734) (lf 16712114361) (lf 16712114361))) (node (node (lf 14161207443) (lf 138550008840236) (lf 14161207443) (lf 14161207443)) (node (lf 7852154901) (lf 1099000917242314812) (lf 7852154901) (lf 7852154901)) (node (lf 51133398294557) (lf 108856349163556) (lf 51133398294557) (lf 51133398294557)) (lf 8658067569)) (node (node (lf 51131384569869) (lf 1835104) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124061) (lf 7305658325498614562824) (lf 4094124061) (lf 4094124061)) (node (lf 1892455) (lf 882798990016774186) (lf 1892455) (lf 1892455)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 85771570872336) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531660455) (lf 105012756086796) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5436465169) (lf 7674674273965792755724) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 9002956961756329164850) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 774704907479523460) (lf 9298113862040845713436) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103365704237196) (lf 105014769352746) (lf 103365704237196) (lf 103365704237196)) (node (lf 134704470204565) (lf 8117396136133673811988) (lf 134704470204565) (lf 134704470204565)) (lf 16846250203)) (node (node (lf 1237015) (lf 9298140892434703007788) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 1004423677276291154) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520916) (lf 891813885987192868) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3318163)) (node (node (lf 103914654638221) (lf 138552693194836) (lf 103914654638221) (lf 103914654638221)) (node (lf 138551150084252) (lf 6789203534629336137736) (lf 138551150084252) (lf 138551150084252)) (node (lf 16711983273) (lf 936842188229836842) (lf 16711983273) (lf 16711983273)) (lf 3293515))) (node (node (node (lf 13355901063) (lf 1179664) (lf 13355901063) (lf 13355901063)) (node (lf 10920724719606218129416) (lf 1004400583371014164) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1080987069898670224) (lf 9002956940865608237068) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1135041812513980628) (lf 7674755362948341383224) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9346855575561) (lf 102265856147496) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189365777) (lf 12818677808) (lf 26941189365777) (lf 26941189365777)) (node (lf 16711950551) (lf 9002893894868871446548) (lf 16711950551) (lf 16711950551)) (lf 141304224719037)) (node (node (lf 1237129) (lf 138550143057966) (lf 1237129) (lf 1237129)) (node (lf 3825655849) (lf 9002641686692668473352) (lf 3825655849) (lf 3825655849)) (node (lf 12987084341976450695248) (lf 1098986069003108388) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3490077)) (node (node (lf 221207) (lf 116562057658446) (lf 221207) (lf 221207)) (node (lf 56630687883271) (lf 7748515291257270468616) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250155) (lf 990893079265738800) (lf 16846250155) (lf 16846250155)) (lf 3424599))) (node (node (node (lf 2885787659) (lf 7822347307946563190800) (lf 2885787659) (lf 2885787659)) (node (lf 102816082649227) (lf 122605479493652) (lf 102816082649227) (lf 102816082649227)) (node (lf 981902380739747986) (lf 6936723450620822208532) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16577650871) (lf 9002902924058358759484) (lf 16577650871) (lf 16577650871))) (node (node (lf 114909770817677) (lf 9298113868637915480104) (lf 114909770817677) (lf 114909770817677)) (node (lf 133602945163411) (lf 882810542673657912) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139083) (lf 882796790993436708) (lf 138003542139083) (lf 138003542139083)) (lf 2105591)) (node (node (lf 6107144219) (lf 136351656640566) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648923) (lf 747672307484622856) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925349) (lf 882796790993518630) (lf 1925349) (lf 1925349)) (lf 3326251)) (node (node (lf 1826967) (lf 138553095848026) (lf 1826967) (lf 1826967)) (node (lf 1486246157188972619) (lf 7231790286609372577804) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175194343) (lf 107759387836464) (lf 16175194343) (lf 16175194343)) (lf 3309923)))) (node (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012546469894) (lf 860288693024784392) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 131405532717255) (lf 801717702841729036) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 7674674294856513683506) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720907) (lf 136349911810076) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926672416805) (lf 115461539381284) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916693) (lf 6936777493816350752788) (lf 14295916693) (lf 14295916693)) (node (lf 2039993) (lf 9002956978249003581520) (lf 2039993) (lf 2039993))) (node (node (lf 7748434236364146507923) (lf 119858310889516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825508373) (lf 107764958199876) (lf 3825508373) (lf 3825508373)) (node (lf 68725987057693) (lf 120952453464100) (lf 68725987057693) (lf 68725987057693)) (lf 8657969249)) (node (node (lf 85837127663781805736280076) (lf 116562057658446) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094009373) (lf 765686706665242632) (lf 4094009373) (lf 4094009373)) (node (lf 1892551) (lf 93465736511530) (lf 1892551) (lf 1892551)) (lf 3195205))) (node (node (node (lf 1105927) (lf 92368640737296) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 882810539720867852) (lf 1384489) (lf 1384489)) (node (lf 7584096337) (lf 846753703007846412) (lf 7584096337) (lf 7584096337)) (node (lf 112434676557187077582389332) (lf 8117414170323392626744) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301985295) (lf 94569274638376) (lf 5301985295) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 882810541734133802) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248573974) (lf 7305757411287486660628) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2072701)) (node (node (lf 1237127) (lf 100067235512366) (lf 1237127) (lf 1237127)) (node (lf 135802102669491) (lf 122610311331932) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135028616763703452) (lf 1098979471933243428) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3244301)) (node (node (lf 121506572181645) (lf 136353804124246) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564859) (lf 6936804508817045258248) (lf 1564859) (lf 1564859)) (node (lf 131956832239784) (lf 846774590507466800) (lf 131956832239784) (lf 131956832239784)) (lf 3457359))) (node (node (node (lf 1140924421) (lf 119856431841296) (lf 1140924421) (lf 1140924421)) (node (lf 12416524425) (lf 1004406080929234964) (lf 12416524425) (lf 12416524425)) (node (lf 50033618231379) (lf 747678904554389524) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147495) (lf 936849884811231288) (lf 8121147495) (lf 8121147495))) (node (node (lf 44533509398537) (lf 117659019165736) (lf 44533509398537) (lf 44533509398537)) (node (lf 62125695688721) (lf 860290894866645042) (lf 62125695688721) (lf 62125695688721)) (node (lf 1843413) (lf 909808495837659156) (lf 1843413) (lf 1843413)) (lf 1153060609606975676)) (node (node (lf 1319061) (lf 102266795671606) (lf 1319061) (lf 1319061)) (node (lf 12416639145) (lf 666607514862911496) (lf 12416639145) (lf 12416639145)) (node (lf 12987084341976450596896) (lf 111057922768932) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3178789)) (node (node (lf 86441664369572614215221262) (lf 117661971955796) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 117661570228358) (lf 8117504215927661133832) (lf 117661570228358) (lf 117661570228358)) (node (lf 13429788193594314408036) (lf 891816085010481200) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391835))) (node (node (node (lf 10403029131) (lf 92369446043676) (lf 10403029131) (lf 10403029131)) (node (lf 1053937981860438154) (lf 105014769303588) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1744981) (lf 9002758786880050085908) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 9003002003250161090620) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 936836693155233932) (lf 7822239236948668891180) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 133053122240658) (lf 1004413779926663224) (lf 133053122240658) (lf 133053122240658)) (node (lf 138003407855771) (lf 93461709930532) (lf 138003407855771) (lf 138003407855771)) (lf 2056439)) (node (node (lf 12550643867) (lf 117660227125306) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393243) (lf 828737101985251336) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990891) (lf 9002812839971183280166) (lf 1990891) (lf 1990891)) (lf 3244337)) (node (node (lf 2214830097) (lf 138555109113976) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 9002677717688710758412) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 108858899480624) (lf 16040943791) (lf 16040943791)) (lf 3309933))))) (node (node (node (node (node (lf 155659) (lf 3506545) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 9298239993616737894484) (lf 15100813469) (lf 15100813469)) (node (lf 1053962173398212746) (lf 846753699786424332) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1974385) (lf 990906273405468720) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 9297933718055750565916) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350187) (lf 105015708942372) (lf 33538393350187) (lf 33538393350187)) (node (lf 46734814781461) (lf 828743699055116308) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130805) (lf 7748569367438147846212) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570207763) (lf 113261241024556) (lf 5570207763) (lf 5570207763)) (node (lf 3825623061) (lf 105015709368376) (lf 3825623061) (lf 3825623061)) (node (lf 9224371956933029609626) (lf 936842186350477348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023647)) (node (node (lf 14698111115) (lf 138550948364346) (lf 14698111115) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 936823494652755976) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 7748515307749944885286) (lf 7315693605) (lf 7315693605)) (lf 3424567))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 127005338443943) (lf 1098983321566609416) (lf 127005338443943) (lf 127005338443943)) (node (lf 8191291231262545068174) (lf 990868890009862156) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880275) (lf 7674692309255023198258) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293082253) (lf 119857237147676) (lf 95118293082253) (lf 95118293082253)) (node (lf 59927477723173) (lf 14966161444) (lf 59927477723173) (lf 59927477723173)) (node (lf 16443482325) (lf 801722104780570644) (lf 16443482325) (lf 16443482325)) (lf 8255135803)) (node (node (lf 10537312403) (lf 7822347323339725979692) (lf 10537312403) (lf 10537312403)) (node (lf 7852236821) (lf 1099000917913403462) (lf 7852236821) (lf 7852236821)) (node (lf 139103053766869) (lf 882803388063301668) (lf 139103053766869) (lf 139103053766869)) (lf 17248952545)) (node (node (lf 121506572230805) (lf 136353267253326) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021021) (lf 882780298319101960) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 7674674290458467172394) (lf 16577781927) (lf 16577781927)) (lf 3375433))) (node (node (node (lf 9597689991) (lf 8264916043329066860560) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 105013292859412) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353743) (lf 9002893890470824935436) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104933028053) (lf 7748515317645549535288) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745222795) (lf 6715398561528040243240) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 122607894986800) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430036119) (lf 846758101054357524) (lf 14430036119) (lf 14430036119)) (lf 68726792364093)) (node (node (lf 12282159239) (lf 113261375242286) (lf 12282159239) (lf 12282159239)) (node (lf 135801968320663) (lf 630578717038575624) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 945859281344233508) (lf 778327) (lf 778327)) (lf 3522833)) (node (node (lf 8117414157133615939732) (lf 138553095848026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15302557893) (lf 9002839845076273135624) (lf 15302557893) (lf 15302557893)) (node (lf 8255283307) (lf 1098976173398310960) (lf 8255283307) (lf 8255283307)) (lf 3277139))) (node (node (node (lf 11342520455) (lf 113259361976336) (lf 11342520455) (lf 11342520455)) (node (lf 10994736874783114616842) (lf 1004413777510744084) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 133605361361107) (lf 882786895388770324) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130791) (lf 1098979471933669432) (lf 16712130791) (lf 16712130791))) (node (node (lf 82209907429036952849072136) (lf 113260972589096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11216124826914795126824) (lf 1004418177570586674) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 51133398278219) (lf 8117513229723985657876) (lf 51133398278219) (lf 51133398278219)) (lf 1056887)) (node (node (lf 1319049) (lf 119858981978166) (lf 1319049) (lf 1319049)) (node (lf 33539064487979) (lf 7305577260705321746440) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101206689) (lf 115455969345572) (lf 15101206689) (lf 15101206689)) (lf 3162407)) (node (node (lf 1826977) (lf 138552693194836) (lf 1826977) (lf 1826977)) (node (lf 4765294601) (lf 9003001974662858768392) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314358828) (lf 103361341259824) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 3020234789) (lf 860268901815189512) (lf 3020234789) (lf 3020234789)) (node (lf 100949364644900102929432590) (lf 990868890009763852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132188794928) (lf 115455969345584) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1155085) (lf 1277980) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 107764957872164) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327672045589) (lf 909808493555744788) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018101) (lf 9002956971651933814852) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013707411) (lf 123156845821996) (lf 12013707411) (lf 12013707411)) (node (lf 7852236851) (lf 882810542942093372) (lf 7852236851) (lf 7852236851)) (node (lf 68725987057755) (lf 101158828245028) (lf 68725987057755) (lf 68725987057755)) (lf 9445859000902036996286)) (node (node (lf 33537050976269) (lf 1736788) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227823600260169882) (lf 747672308155727880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2007269) (lf 9002956955159259398182) (lf 2007269) (lf 2007269)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 1004384090159480844) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712209) (lf 9002812825677532119052) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 9002902918560800620594) (lf 16309182643) (lf 16309182643))) (node (node (lf 774698310208405636) (lf 138548935098396) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12617883818) (lf 860288695038050342) (lf 12617883818) (lf 12617883818)) (node (lf 16443416725) (lf 7305739396888977145876) (lf 16443416725) (lf 16443416725)) (lf 16980598971)) (node (node (lf 14295474325) (lf 9150539918246993887276) (lf 14295474325) (lf 14295474325)) (node (lf 31339772796967) (lf 1099000918181838922) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890928797) (lf 1098976173398310948) (lf 123709890928797) (lf 123709890928797)) (lf 3260675)) (node (node (lf 88521223348365) (lf 123159530176596) (lf 88521223348365) (lf 88521223348365)) (node (lf 138551150198940) (lf 990866690986606600) (lf 138551150198940) (lf 138551150198940)) (node (lf 16711999657) (lf 7674728333653995716650) (lf 16711999657) (lf 16711999657)) (lf 3539273))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 105013292957716) (lf 31338833158153) (lf 31338833158153)) (node (lf 131956429430990) (lf 8117504218126684389388) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135043461982863588) (lf 7674737348549831868472) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892968591) (lf 100066832859176) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664227982) (lf 122609103093808) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101255893) (lf 7748515297854340235284) (lf 15101255893) (lf 15101255893)) (lf 139105067245757)) (node (node (lf 12416376981) (lf 123156980039726) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651826838) (lf 7748263089678137262088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 891820483057057828) (lf 1827031) (lf 1827031)) (lf 3391773)) (node (node (lf 270363) (lf 136355548954736) (lf 270363) (lf 270363)) (node (lf 125358554259588) (lf 846751503984590856) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040943819) (lf 909828284765110320) (lf 16040943819) (lf 16040943819)) (lf 3424597))) (node (node (node (lf 11342585993) (lf 131951059927056) (lf 11342585993) (lf 11342585993)) (node (lf 129204361732267) (lf 990896931314827284) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605092909203) (lf 81371108507668) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 9002893916859104002108) (lf 16577880247) (lf 16577880247))) (node (node (lf 114908697059465) (lf 123156577386536) (lf 114908697059465) (lf 114908697059465)) (node (lf 3959873587) (lf 1098983324385181746) (lf 3959873587) (lf 3959873587)) (node (lf 121510733439179) (lf 91262686642212) (lf 121510733439179) (lf 121510733439179)) (lf 974959)) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 8117233999950018412552) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 134148204101668) (lf 942187) (lf 942187)) (lf 3162411)) (node (node (lf 1826971) (lf 123159932829786) (lf 1826971) (lf 1826971)) (node (lf 180325276237832) (lf 6567707499954620760076) (lf 180325276237832) (lf 180325276237832)) (node (lf 7449927759) (lf 936856480001851440) (lf 7449927759) (lf 7449927759)) (lf 3539297)))) (node (node (node (node (lf 80273610948740) (lf 3449251) (lf 80273610948740) (lf 80273610948740)) (node (lf 56628003282983) (lf 860280996443275272) (lf 56628003282983) (lf 56628003282983)) (node (lf 131405666967751) (lf 6936741460621285212172) (lf 131405666967751) (lf 131405666967751)) (node (lf 1990771) (lf 134148204101680) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997286160605194) (lf 119857237147676) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 59926403964941) (lf 111063492804644) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832804051) (lf 81371108605972) (lf 14832804051) (lf 14832804051)) (node (lf 2105593) (lf 9002947965552190685254) (lf 2105593) (lf 2105593))) (node (node (lf 12013756563) (lf 113261241024556) (lf 12013756563) (lf 12013756563)) (node (lf 4094107685) (lf 891820491177246788) (lf 4094107685) (lf 4094107685)) (node (lf 68725718605853) (lf 111055640854564) (lf 68725718605853) (lf 68725718605853)) (lf 8658067553)) (node (node (lf 85835946946058649289785356) (lf 1966192) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 7674593206973476683784) (lf 8389107771) (lf 8389107771)) (node (lf 6912794663) (lf 891806189405732906) (lf 6912794663) (lf 6912794663)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (node (lf 1035923583082487942) (lf 860285394758287372) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 62128917192783) (lf 8117396131735627300876) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389599349) (lf 9003001997752602951730) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171471) (lf 8265123215508996046876) (lf 1171471) (lf 1171471)) (node (lf 12617883788) (lf 860285396771553322) (lf 12617883788) (lf 12617883788)) (node (lf 9003002017000365523092) (lf 828743702544842772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846250171)) (node (node (lf 3691175943) (lf 8855446056262632734764) (lf 3691175943) (lf 3691175943)) (node (lf 93696104730988573316399126) (lf 122609640243282) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1008927827197329564) (lf 936849882931986468) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3211529)) (node (node (lf 121506840682637) (lf 119861129461846) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 6936777487219280986120) (lf 516155) (lf 516155)) (node (lf 16712081577) (lf 9002947950159027896362) (lf 16712081577) (lf 16712081577)) (lf 3359055))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 860288693830090772) (lf 101716168335497) (lf 101716168335497)) (node (lf 1080987069898670224) (lf 990868891083964428) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1135043461982748884) (lf 9002920936257845018680) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 26939175837705) (lf 1376296) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695688749) (lf 134153237332016) (lf 62125695688749) (lf 62125695688749)) (node (lf 1843415) (lf 7674737328758622568468) (lf 1843415) (lf 1843415)) (lf 141304224522429)) (node (node (lf 1515671) (lf 113261375242286) (lf 1515671) (lf 1515671)) (node (lf 8120639543) (lf 666607514057605128) (lf 8120639543) (lf 8120639543)) (node (lf 12986944728738600452128) (lf 936857579513495588) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522845)) (node (node (lf 221199) (lf 119860592590926) (lf 221199) (lf 221199)) (node (lf 118211393151111) (lf 9002893888271801679880) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 101162317971504) (lf 15772246187) (lf 15772246187)) (lf 3490135))) (node (node (node (lf 5033271307) (lf 8855391997673941401616) (lf 5033271307) (lf 5033271307)) (node (lf 129205167055019) (lf 1098983322371915796) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089988771796639890) (lf 7231871355800711905300) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9150697582724241866934) (lf 909830486070214716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114909770817673) (lf 95669054717996) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213598867) (lf 1004410481391730744) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 936839987327189028) (lf 121510733373595) (lf 121510733373595)) (lf 2105583)) (node (node (lf 6107389979) (lf 8855392018564662329398) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 765686706262540296) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 936839987327270950) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 1564815) (lf 131956428636256) (lf 1564815) (lf 1564815)) (node (lf 1486246156383641610) (lf 7748299120674179547148) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16175194319) (lf 1098986069003108400) (lf 16175194319) (lf 16175194319)) (lf 3342691)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794660253702) (lf 1004403881100640264) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 113813078204559) (lf 828739301008605196) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 828760195219259442) (lf 16577896691) (lf 16577896691))) (node (node (lf 95117487743115) (lf 138548935098396) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538393350157) (lf 122609640030244) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510330785989) (lf 7231925398996240449556) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056315) (lf 9003002014245277368400) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (node (lf 7852204069) (lf 1098986074036666436) (lf 7852204069) (lf 7852204069)) (node (lf 68725718556701) (lf 7248150564) (lf 68725718556701) (lf 68725718556701)) (lf 17249050873)) (node (node (lf 85837127663780156267462668) (lf 117661569302606) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 765686710691774472) (lf 8389107757) (lf 8389107757)) (node (lf 1892519) (lf 9002812842170206535722) (lf 1892519) (lf 1892519)) (lf 3227973))) (node (node (node (lf 2617319431) (lf 8855193839290336739344) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663461) (lf 1004417075508805644) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223377) (lf 7305793435686459179020) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028083) (lf 846777892263657528) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 94569274638376) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943849737030778894) (lf 1004423674591936554) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134471) (lf 7453331363877431509012) (lf 14430134471) (lf 14430134471)) (lf 68727732019261)) (node (node (lf 1499287) (lf 7822239238048180518958) (lf 1499287) (lf 1499287)) (node (lf 101717107859607) (lf 1098999268176199772) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232471708) (lf 882808885621522468) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3293453)) (node (node (lf 121508719730837) (lf 138552827412566) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564855) (lf 7231952413996934955016) (lf 1564855) (lf 1564855)) (node (lf 136354878750888) (lf 882803388063301680) (lf 136354878750888) (lf 136354878750888)) (lf 3490127))) (node (node (node (lf 2751602697) (lf 123154966773776) (lf 2751602697) (lf 2751602697)) (node (lf 101166412513416) (lf 882810540257738772) (lf 101166412513416) (lf 101166412513416)) (node (lf 12470512451469814947858) (lf 81367081975828) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 8121147479) (lf 9002947957855609290808) (lf 8121147479) (lf 8121147479))) (node (node (lf 44533509529617) (lf 123156577386536) (lf 44533509529617) (lf 44533509529617)) (node (lf 26941055115281) (lf 882810542271004722) (lf 26941055115281) (lf 26941055115281)) (node (lf 2040021) (lf 9002920916466635718676) (lf 2040021) (lf 2040021)) (lf 9445872513900345000124)) (node (node (lf 12416360585) (lf 1490998) (lf 12416360585) (lf 12416360585)) (node (lf 16711622839) (lf 6567707497755597504520) (lf 16711622839) (lf 16711622839)) (node (lf 15101305041) (lf 1098989367538040868) (lf 15101305041) (lf 15101305041)) (lf 3195173)) (node (node (lf 1319067) (lf 119860995244116) (lf 1319067) (lf 1319067)) (node (lf 126457663250566) (lf 936823496532164616) (lf 126457663250566) (lf 126457663250566)) (node (lf 110016824881924623630630956) (lf 909830483788398640) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293533))) (node (node (node (lf 11476770955) (lf 94568469331996) (lf 11476770955) (lf 11476770955)) (node (lf 1053944578930204810) (lf 122606955348004) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 51132995625029) (lf 6936741465019331723284) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259515448) (lf 1098981670956924988) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 936836693155233928) (lf 102266124582956) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 133053390676114) (lf 1004417078461595704) (lf 133053390676114) (lf 133053390676114)) (node (lf 138003407790235) (lf 828755793682972708) (lf 138003407790235) (lf 138003407790235)) (lf 2056431)) (node (node (lf 14698127515) (lf 119859250413626) (lf 14698127515) (lf 14698127515)) (node (lf 102816351084699) (lf 846751500763168776) (lf 102816351084699) (lf 102816351084699)) (node (lf 133056612319460) (lf 7231952430489609371686) (lf 133056612319460) (lf 133056612319460)) (lf 3309873)) (node (node (lf 6509830173) (lf 8855392031758801862734) (lf 6509830173) (lf 6509830173)) (node (lf 128657491869899) (lf 765688905285795852) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040911055) (lf 1098987168514752560) (lf 16040911055) (lf 16040911055)) (lf 3342701))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3228021) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1319057) (lf 9150593984532266614870) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 882782497342259212) (lf 1695823) (lf 1695823)) (node (lf 62129722499121) (lf 114356457701424) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13624369291) (lf 95667980976156) (lf 13624369291) (lf 13624369291)) (node (lf 26941055131661) (lf 122607894986788) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135158293) (lf 846758097833033748) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130805) (lf 936856481880997956) (lf 16712130805) (lf 16712130805))) (node (node (lf 5570453523) (lf 116559775957036) (lf 5570453523) (lf 5570453523)) (node (lf 7852204083) (lf 122607895412792) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956382669815962) (lf 93465736462372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023615)) (node (node (lf 14698373275) (lf 116560715481146) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 990866690986508296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 9002893904764476096550) (lf 7852564549) (lf 7852564549)) (lf 3506487))) (node (node (node (lf 2483200005) (lf 3506557) (lf 2483200005) (lf 2483200005)) (node (lf 100616656707719) (lf 1098953083654496264) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297806) (lf 76973062094860) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 846774593728774194) (lf 16577880243) (lf 16577880243))) (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 134153237332004) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832803989) (lf 9002812830075578630164) (lf 14832803989) (lf 14832803989)) (lf 16980599027)) (node (node (lf 14295408787) (lf 8265069181109560524844) (lf 14295408787) (lf 14295408787)) (node (lf 7852040213) (lf 1004423676739420234) (lf 7852040213) (lf 7852040213)) (node (lf 121510733455517) (lf 891810587452260388) (lf 121510733455517) (lf 121510733455517)) (lf 1157563659344281824)) (node (node (lf 103914386186381) (lf 138552290541646) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905906333) (lf 891787497708060680) (lf 139100905906333) (lf 139100905906333)) (node (lf 15503777959) (lf 828755797172748330) (lf 15503777959) (lf 15503777959)) (lf 3424585))) (node (node (node (lf 10134560903) (lf 8855211853688846254096) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 122605478903828) (lf 31338833174537) (lf 31338833174537)) (node (lf 123709085573265) (lf 891789699281633292) (lf 123709085573265) (lf 123709085573265)) (node (lf 136905641205973) (lf 8117450199120411656248) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13892706443) (lf 6862972514117985091624) (lf 13892706443) (lf 13892706443)) (node (lf 855780147877691534) (lf 105015977410608) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116164759) (lf 9002857866071852417044) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792889672658288700)) (node (node (lf 14429642887) (lf 116559910174766) (lf 14429642887) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 630578717843881992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 990895278289027108) (lf 778319) (lf 778319)) (lf 3293461)) (node (node (lf 8117414157133615939724) (lf 131956428636256) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14228693124) (lf 7231970428395444469768) (lf 14228693124) (lf 14228693124)) (node (lf 7315742795) (lf 846777889042399280) (lf 7315742795) (lf 7315742795)) (lf 3293523))) (node (node (node (lf 9731907717) (lf 116557896908816) (lf 9731907717) (lf 9731907717)) (node (lf 10994736881380184383498) (lf 1004417076045676564) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 120410819158163) (lf 891794094777729044) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130775) (lf 7305793462074738245692) (lf 16712130775) (lf 16712130775))) (node (node (lf 82209907429036952849055752) (lf 116559507521576) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 91882494582086001678942224) (lf 990896933328093234) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 67626206978131) (lf 9002956945263654748180) (lf 67626206978131) (lf 67626206978131)) (lf 1056879)) (node (node (lf 1515681) (lf 123157516910646) (lf 1515681) (lf 1515681)) (node (lf 67623924949019) (lf 7453151213295266594824) (lf 67623924949019) (lf 67623924949019)) (node (lf 9445746397716005126304) (lf 1098993765584617508) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3227943)) (node (node (lf 1269911) (lf 119861129461846) (lf 1269911) (lf 1269911)) (node (lf 5436399625) (lf 1098953083654602760) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 1098981670956531760) (lf 1957999) (lf 1957999)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 10773348923201055662084) (lf 1004384089891045384) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 114912858300615) (lf 76973061996556) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194321) (lf 1098993765584617520) (lf 16175194321) (lf 16175194321))) (node (node (lf 15944059559941) (lf 113260167282716) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964965) (lf 122608700391460) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327135043605) (lf 936830091722620948) (lf 64327135043605) (lf 64327135043605)) (node (lf 2040053) (lf 9003002007648207601732) (lf 2040053) (lf 2040053))) (node (node (lf 14161191059) (lf 131952938975276) (lf 14161191059) (lf 14161191059)) (node (lf 3422855189) (lf 990896933999181884) (lf 3422855189) (lf 3422855189)) (node (lf 53332555816989) (lf 103358119936036) (lf 53332555816989) (lf 53332555816989)) (lf 2105473)) (node (node (lf 51129237020685) (lf 1753174) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 6789149491433807593480) (lf 1548349) (lf 1548349)) (node (lf 1876165) (lf 828755793683021866) (lf 1876165) (lf 1876165)) (lf 3440955))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 105012755988492) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510223439) (lf 6936804511016068513804) (lf 6510223439) (lf 6510223439)) (node (lf 9224480056519836713138) (lf 9002920932959310135346) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907479523466) (lf 8043735265026314502172) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11611226252) (lf 1004423674323501094) (lf 11611226252) (lf 11611226252)) (node (lf 121510330671253) (lf 7674674278363839266836) (lf 121510330671253) (lf 121510330671253)) (lf 16846315739)) (node (node (lf 14295408773) (lf 9298113870836938735660) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407855654) (lf 1004423677142073424) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218653) (lf 846777889042399268) (lf 139103322218653) (lf 139103322218653)) (lf 3285391)) (node (node (lf 103914654638229) (lf 131955623329876) (lf 103914654638229) (lf 103914654638229)) (node (lf 1135011022429847708) (lf 74774038839304) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16712081637) (lf 882798992701292586) (lf 16712081637) (lf 16712081637)) (lf 3162443))) (node (node (node (lf 13355835527) (lf 7896026197850478526480) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061833) (lf 122605479002132) (lf 31339370061833) (lf 31339370061833)) (node (lf 123159329751184) (lf 936825695555420172) (lf 123159329751184) (lf 123159329751184)) (node (lf 1135043461982863572) (lf 891813888537444408) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7600842263877932630150) (lf 100066832859176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 122609640030256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711868629) (lf 8117450179329202356244) (lf 16711868629) (lf 16711868629)) (lf 139105067049149)) (node (node (lf 1237141) (lf 131953073193006) (lf 1237141) (lf 1237141)) (node (lf 9076653868811560468630) (lf 8117197971152999383048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 936856480001851428) (lf 1827023) (lf 1827023)) (lf 3440925)) (node (node (lf 270359) (lf 138554572243056) (lf 270359) (lf 270359)) (node (lf 1630279) (lf 9002857859474782650376) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 936849882931986480) (lf 16040943787) (lf 16040943787)) (lf 3359063))) (node (node (node (lf 756683911430455428) (lf 136349106503696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 102815948431499) (lf 1004423673115541524) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361344659) (lf 1098959680723779604) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 7674737350748855124028) (lf 16577781975) (lf 16577781975))) (node (node (lf 88520417976457) (lf 131952670539816) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619585683) (lf 1099000916571226162) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139091) (lf 828753594659684388) (lf 138003542139091) (lf 138003542139091)) (lf 115457138689183988937637950)) (node (node (lf 1946378259) (lf 116560447045686) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 666607518889443336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1594336947366314084) (lf 801731996492890150) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3244331)) (node (node (lf 1237135) (lf 131956025983066) (lf 1237135) (lf 1237135)) (node (lf 180325276221448) (lf 6789068428839538032652) (lf 180325276221448) (lf 180325276221448)) (node (lf 7449731119) (lf 945863679390810160) (lf 7449731119) (lf 7449731119)) (lf 3162467)))) (node (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 56627600613383) (lf 105012487651336) (lf 56627600613383) (lf 56627600613383)) (node (lf 114912858267791) (lf 7674611223571009454092) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679251) (lf 6936804531906789441586) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887652997285959254020) (lf 123155772080156) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538393350181) (lf 122609103093796) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916741) (lf 1098959680723877908) (lf 14295916741) (lf 14295916741)) (node (lf 17249018041) (lf 9003002008747719229510) (lf 17249018041) (lf 17249018041))) (node (node (lf 14161240211) (lf 116559775957036) (lf 14161240211) (lf 14161240211)) (node (lf 4094107669) (lf 909834889686761540) (lf 4094107669) (lf 4094107669)) (node (lf 68725987057749) (lf 114354578391076) (lf 68725987057749) (lf 68725987057749)) (lf 8658034801)) (node (node (lf 85837127537679366701088780) (lf 2031736) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860077) (lf 8117315064743311228936) (lf 68723570860077) (lf 68723570860077)) (node (lf 1958119) (lf 936842186350526506) (lf 1958119) (lf 1958119)) (lf 3547567))) (node (node (node (lf 13221666949) (lf 6346436645261274316816) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981128999046) (lf 860288693293219852) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 53331750412305) (lf 828739304498331660) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131093) (lf 1098976173398786098) (lf 8121131093) (lf 8121131093))) (node (node (lf 3154255887) (lf 9298140883638609985564) (lf 3154255887) (lf 3154255887)) (node (lf 1433647) (lf 860288695306485802) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 9002839851673342902292) (lf 1761367) (lf 1761367)) (lf 16846119099)) (node (node (lf 5838921751) (lf 9298167914032467279916) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 1098993770618060882) (lf 101717107957927) (lf 101717107957927)) (node (lf 9298167940976811344028) (lf 990893079265738788) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3293449)) (node (node (lf 121508719763613) (lf 123159664394326) (lf 121508719763613) (lf 121508719763613)) (node (lf 516151) (lf 7231925392399170682888) (lf 516151) (lf 516151)) (node (lf 136355549855972) (lf 1098971775352274986) (lf 136355549855972) (lf 136355549855972)) (lf 3408207))) (node (node (node (lf 7305658333200028598407) (lf 116557896908816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524455) (lf 1004403881905946644) (lf 12416524455) (lf 12416524455)) (node (lf 131956429430928) (lf 9003001976861882023948) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023543) (lf 7748569360841078079544) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 113260972589096) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189333009) (lf 860288695843356722) (lf 26941189333009) (lf 26941189333009)) (node (lf 2040023) (lf 9002902902068126203924) (lf 2040023) (lf 2040023)) (lf 139104664395965)) (node (node (lf 10805747849) (lf 116559910174766) (lf 10805747849) (lf 10805747849)) (node (lf 66524279136297) (lf 6124985639985762959368) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 108858899480612) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359007)) (node (node (lf 188431) (lf 123159127523406) (lf 188431) (lf 188431)) (node (lf 127007486173319) (lf 9002902895471056437256) (lf 127007486173319) (lf 127007486173319)) (node (lf 1126030764498567338) (lf 1098979471933243440) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3539287))) (node (node (node (lf 5033517067) (lf 9298113855443775946768) (lf 5033517067) (lf 5033517067)) (node (lf 837765199746654346) (lf 1099000914557960212) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1089990970819895442) (lf 7674593213570546450452) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2039929) (lf 936852083834486844) (lf 2039929) (lf 2039929))) (node (node (lf 720655664502898824) (lf 100067101294636) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102266796662930) (lf 891817741928415288) (lf 102266796662930) (lf 102266796662930)) (node (lf 138003542139035) (lf 990883183660941348) (lf 138003542139035) (lf 138003542139035)) (lf 2105567)) (node (node (lf 10537361555) (lf 1523770) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 74770012209160) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 990883183661023270) (lf 1925351) (lf 1925351)) (lf 3408175)) (node (node (lf 8191210140627507527822) (lf 136354475212896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1486246157188947978) (lf 8117234002149041668108) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16175194287) (lf 936857579513495600) (lf 16175194287) (lf 16175194287)) (lf 3178861)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192706764806) (lf 882810539452432392) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 131405532717199) (lf 846753699786522636) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 9002839868166017318962) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049483) (lf 113260167282716) (lf 95118293049483) (lf 95118293049483)) (node (lf 59927477755949) (lf 120959097602084) (lf 59927477755949) (lf 59927477755949)) (node (lf 134705007206611) (lf 7305712375291212873748) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615707) (lf 1098992666073202768) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946329107) (lf 131952938975276) (lf 1946329107) (lf 1946329107)) (node (lf 7852204053) (lf 1099000917779185732) (lf 7852204053) (lf 7852204053)) (node (lf 12839492374438441861204) (lf 134148203610148) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 17249050865)) (node (node (lf 85837127663781805736230924) (lf 119860592590926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 9002776794681489833992) (lf 8389107741) (lf 8389107741)) (node (lf 16040911047) (lf 6936804527508742930474) (lf 16040911047) (lf 16040911047)) (lf 3260741))) (node (node (node (lf 4764803079) (lf 94567664025616) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174565) (lf 1004418175020449804) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583965201) (lf 7674728317161321299980) (lf 7583965201) (lf 7583965201)) (node (lf 136905641320661) (lf 9002857885863061717048) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9731956871) (lf 7822194198753371848744) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 1098983323848310826) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650899) (lf 7674692292762348781588) (lf 16577650899) (lf 16577650899)) (lf 68727329366109)) (node (node (lf 1761431) (lf 102266258800686) (lf 1761431) (lf 1761431)) (node (lf 135802102669479) (lf 1099000919389798492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 891816085010481188) (lf 1826911) (lf 1826911)) (lf 3326221)) (node (node (lf 121508719730829) (lf 123159932829786) (lf 121508719730829) (lf 121508719730829)) (node (lf 1564847) (lf 7453313342881852227592) (lf 1564847) (lf 1564847)) (node (lf 136355549855912) (lf 936846584397054000) (lf 136355549855912) (lf 136355549855912)) (lf 3293521))) (node (node (node (lf 9740061023700435124228) (lf 131951059927056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 1004410478975811604) (lf 1400875) (lf 1400875)) (node (lf 12470512453668838203410) (lf 801722100888141844) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8121147447) (lf 8117513249515194957880) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907356971112272592904) (lf 131952670539816) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 62125695672361) (lf 891817741525762098) (lf 62125695672361) (lf 62125695672361)) (node (lf 2040033) (lf 8117504222524730900500) (lf 2040033) (lf 2040033)) (lf 1153060609606779068)) (node (node (lf 1220745) (lf 113261912113206) (lf 1220745) (lf 1220745)) (node (lf 16711622825) (lf 6789068426640514777096) (lf 16711622825) (lf 16711622825)) (node (lf 17248821469) (lf 990906273405468708) (lf 17248821469) (lf 17248821469)) (lf 3227941)) (node (node (lf 1319063) (lf 123159530176596) (lf 1319063) (lf 1319063)) (node (lf 126458200121478) (lf 9002947931467330224136) (lf 126458200121478) (lf 126458200121478)) (node (lf 13429734148749317144620) (lf 936852081955274800) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3318163))) (node (node (node (lf 13624254603) (lf 94568469331996) (lf 13624254603) (lf 13624254603)) (node (lf 1053944579064422538) (lf 12818186276) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327672045651) (lf 765693307761541140) (lf 64327672045651) (lf 64327672045651)) (node (lf 1693419988264583224) (lf 7748524331441874059332) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 936836693155217544) (lf 102266124582956) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1089973376620322962) (lf 1004418177973239864) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675210) (lf 846770192460890148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056415)) (node (node (lf 12550627475) (lf 123157785346106) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 882780298319003656) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 7305739406784581795878) (lf 1876069) (lf 1876069)) (lf 3391797)) (node (node (lf 6509830161) (lf 8265123246295321624660) (lf 6509830161) (lf 6509830161)) (node (lf 119860593516682) (lf 76969035464716) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040911023) (lf 936859778536783920) (lf 16040911023) (lf 16040911023)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p33667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1542d383e09ff3032406280149fef0ef4334813d06953b066498de3031a30926c2c1831d8131e616e82df10bd31d663a8c79091e361263ac487090631d27fac3bf01823c327f9c17103313a2e2438e8a8fa3061405e81f68e9705c42a28ff108b61f643ed882b104a1d2c3e88199039e12e23aac7190a323f640fe87ed03321e5c3aa4ff182ea1a9422d84ea9fdf081c0b54fed9ea6065a2adc5410ab53fae01883ca9fd315342a484e09fcf16742de4fe58be617c42be4fe3877a04f41a34fe182ee00527efc1fd0a32150438c85571fbb19e47edc7e5102720544094fd98a8207f428c85569faf16742dc4ea199d23a3c2428ea09fab1bcc37d86d89f9f18b47e74fd382f2027c0e04d8d8e3e1b6a6c3cc7b1b1a12146c34fd19bea325c2428e0e9f9f046423a4fcd8e3e3d147dd857c9f9717542be438987760e227e4c1dd03ce05aa3b9c7950ee53f1e0f281f302d53f167dc8fc38402079c0e24fc1821e11da7dfc049046d3ef62a5854d08e13eee2d285a10e193ee6100816a9f6f0b6c4a84fb5853e0aa45ff4fb3821e11d27d8c6ad07113d1638f8f448e6f1f7c39b4faf827a0d327d6c59b07b93a0e7408e8308123a227d5c59d04650e2e1dd838a9f530eec356838a9f4f05ec0e34fa58baa022413e4fa38a5e115a7d0c7110c6a1b1a166c3bf05993e7e1498c269f3b0b247cdc5ff0bf615f2133c07304cd1db614a876c9f333e645d080d718393e6606c80db16913e5e38986c69f2b0eec30f862307193e4e0128f8e9f2301dc1334f8f8b060f0a3b6c5830b9201cc01282670eda0f0a3d0c7df0f411d1e3ef87469f1b1b5c7c5c4a50c9d3e263d187498f2a1d227c3c5770af21ae27c2c5730aea1ae276dc5a71db53e0e09081989f031f9c40188010c150aee2f583b905b602dc15d4f7f8a821c6c22085588dc7029404f86e3009a00527becd110c0e353a7bdcf5b0e3a1c327bcc20b1ead3dde34586970e193dd603b826481ff09ac136840281f303fc0f080f89d233dd42c485851d213dd66a885811aa533ce125824519e53dce68882411ae53dc67b88e870b0e3a7a7b8c5810b063a223cdc11908f10cc61db83308e6b1cd43cd4f6f809e03341f04f6d802a3b84179834a9ed701fc1ff4f6982fa05e41ff4f678a9a3b8c7b2c01502ee07da3bac82b0ee93d8e62e824118e13d862a08559032e3d7e3f18f5d904a1d327adc6a90d4e15f27acc87f0a1e246a7abc0c101f902ce68b8d7504822ea2057c0af001602ca7aac07f08013d4e0ea80e29ea31aac29486de884f153c06684269e9f01fc2014f4d8d5e119428147e98fd61fa27a5c033021200527a4c6a502ea0db27a3c3bb0d6a3d162f8870c9e87152c1dd86b70e193d0601b83c89e7f18b408c82fa839718742be86650ca107260e481dd03953c9e2b78f270bc51cd640f87349e7b17dc3094f3b81e202aa79cc6ad0e193cde38f86d89e6b083c799c5691e631fe43af4f2f8d561b62796c6bf0bc53cae00c80d701253ca62b883dc9e4f1fdc40e87ee9e4b171c2ef4f23815206840d681f69e430ddc0fb479d8f3a1fe640687f89e3b06cc07780a88edb3c743b64f1f8ce605241a54f1d903a1e6278dc60508a11ebe3d7881d0eb53c6600583c89e2f055c0a581f69e2b161c014848f07853c4e31586b705f91a360fe81db0aae1d5c41587e08d0b1a14346870c9e2317d43094f0f83c2077c166870306993c362fb82cc9e171e04415880e9e131aac2814f079e0e0a6c14c8b509e0f2d141508b889e0b01f40544f038b6e3c0634486950e193bfe2ce82570bcb0cf42f0c051046d15a62f285690bc13bf62e385e29df7175404484008213042c08481f6884f180421342cb877e0b2a755c54f0c0210aa371c1a1035a027c0fb81091d551b8637086f10dc53aae0558015034206b47554ef98a9e109a77bcedf03ed3bd640e87ae9de720743b647c5827e07da397c72f0f893bc625583c68e671ccc3b84eef8b2212ca776c58f079112ce25983ca858f0efc16347b3803e007400c80171dd60f2460347338e661eca775c58f180d1d9640e87648edf20343b74ee9821e126c0984ee78fce1d0640187409dcb080c05081c29dc7050c0a380149dc305140a080149dbf04ec09c80149dbb1aac0be85029db7015411b4ed9821a0bea32ac06300d20052327c6550aea193a76bced712d60d4c4704ed786aa0d644664ed59832304c1538d9a98330a6c14c828318313b4e5ff8d1d052a33ea768cd6d1a3e0a846084ecf854e0a6c614490b9d9a3b3c1c8890b0a162432767c97f0a1625f2766c907072225e2765c10d1d93188c17d4ec782f205f42014ec583c207a40e34d379cc60c8c69b4ec3891211f47304ebf8af20bc411c4eb79d763afc75b4eb19d623b0c18083151a513b0e71283031a853afe75f8d4b060638a2760c6f90de209bc1c54ebb9d760c6418083151a593ae675c8319062a347a75fc307063a348a75bcebb1d6d3af608680149d773aec18683231a413aee69d83091c3d3ae668683231bad3ade6978e17062238fa759ceb31d6b10ec21889d69d6727d421e886c9d63386c69a83091c713abe37c86f71d5b0134755c05103ed0f3601a83cc9d5300cc0984ea79d4e3aa400c801d17d13aa67538b5500462d0a753c01b0042009c5a24ea585520a7c1498c129d470a4c14f82a519f5) (ReplayFast.packedGroup 6 0x3ec2876c6230ca143ae29782051f4d16fe2df85710b8103fe3008f9d019a0b3407f8223044a0f7c21550e9819208b416650e7824e04bc00a50e583fe417e82f80e4a1c700b40544f6d9eda0652870c12d0389437e22890bd8c0242f286ecf9d08a1436e00680aca1b3174c13e48ab8a3622aa86bc40b0f771eec3f350d585da3d22869c2ed06d9433609b90cca1a3043417b50cfa02a1dce3b986c6a19b15141da866105da0cc43c486ee92b302e405b8958a19711e425a50c99ff20b3285ec0cd05990aee13082bb217a0dba863c17b038943163308330a187109c7d28f9ca0e341c43dc50c1830207da85fc12119c542f63c68776a17700cc054474d8a361d3285cc26b059542de1da878b0e620db409982eb06951da63b48250a16b09a47cec0cd1f3905be39f87a2823f047c0b7472b87ee1ec439550a3a1460972859c7010dbd42c61029076a1130eec84450af805e011c00a50ad83d203f2855c031078d42a602984c50b460f7a853c0bd01f542962b9857b0ca1428e07e80bf0b5608e42be866d1055426e137909aa0671c8481950a18402070284fc71f1e79427609f84caa1370bbc00a509984be1eb60b887aca0f305dc0bc80148f5b0e6483c47458e8a1eb284bc17b1f5142561e7840ca1271bcc37d86dea123178c847c73f0ff90ace13f82b2a11b19ac386508b8bde102a844c6b10712421e313870ca10b3b1c2155083804a025a840c5d304fd41fe35585210dbd41f628d87150ab141ee13486f10dea0e2c0f4903ca0f31a841b750778e4a159a83ac59107951f162a687c48f531ea43f350738256049400a50718fa612ea837c7e90aa541b6060904aa0d700d41e35069858e0b342fd827ca0cf05c4832c19b20c73d743f18554a0c31d8c3d1505f9dce156a82ec06d040e412c82dc1ef02d5416613685d680d301a405180f8a0af3b841a6505581761032829c2090acd414635b850682df05bc0cc502383fa110417080911efe408c3f381d50e82038a827c0a3013a0052826c3d10cc204dc25d504b80da412610380f6a08f04f41a5501d8bd24072822c2af208700cc055503f8d6240fa820c0bf01f940fe0bf82f5071940f613482ca982f0a9c60b503b84fe0aba81cc25f055d40de0248234a06b167411a5033840a14bc2b3503182fa1412817c4871d0940b62d383dea0573cc42f1502383fa408a814c201025a070a373c1870d6e1412306c36f04be0b2a304c60d0dce1822813c7e90ab5409606082caa0473dfc810cf5f0335407e0608faea03b02e4205501b8b1a16f280cc07f0161405e2f483d10819401e0a981f69ffb0f441f64ff1808e01ba7dac0c104d23ebe2fb82ca9f3b18041654f758b3616f27b9c58f07893db607387518e821d423cfc72f0f3d1dce40687e28eb31dcc3ac4f618fe21f82023c045008e07da7a2c0b901c93cb62418c889e4703141634f1d8bee0b223f6c7930fd93c3e08c862d05f933ce0048011026120c60fe90068dc700cc371482f877e3ff23a5c5130e9520b60198f2290570ef47b6468d8a821a32414c3bd1f5d20961df8f9c904707f47b0481f99e63dca2abc7190aad20762c08f2c8fa3152c3e848158a863fc2401c6a91e891fae1528fb48fbf172c7ba47bd83c63c3a3cbc02d1e3915662a0855886670edc1994335876e0cd2197c3b7065d0dae1da836a857b0ee415e440b8a8e102a0edc79703b51e4e3cb87928f131e5c3c4476b8f2e1daa3a2c7970e891d4e3f587528f571fac3de47438fd61d0a3cac7eb0f551d8e3ca87628e7f1e5439f40078fbe001a3eec7df0fb91efe3ef87be8e7b1f7c39e47c78fbe1f1a400c80310011eee40187ba8f53200c3d447cd902a1f323e9c8150fa51e9e40a87a6901b209441147db904a1f6a3e5c8250f951e36412878c8eff20943bf47f190561fc2398c82b0e611f6641587d88f9f20ac3e747b590561ed23c5c82b0f151e0641587808f6320343d8477b901a1dea39dc80d0e751de640f87788fdf20743f74729903a1ca23e0c81d0f811bbe41886ee8feb20b437747f3905e1bba3f8c8290ddd15be3f8856e8fdf1fbc2b747598fea15ba3abc7f30add076e3ac81da8e631d5c0ed40078e62001a396c72d000d1cae39580068e531ca4003474d83fa15042ac87e3104a1d340b8819910461a8436387e110561e2c189836c86d30ed41b4436d876a0db21b7c3b506dd13ae2a184ea8973151425c44bb8a8a12ea206c547081940562a085568aa715042a945558a821552784c54b1e113ec61dd8fb0a027163c6a84f7f83fe3dfa7c8c5cb1f211e6e316879a9e930ed47a44f4d8a963d32786c3bf1e19404601a83c89dbb14a476e4ef1806e3bc2164c3bf05910b3e1df82ce8857153c21544ff8a9613fa212c54f0849108e2a784228853153c2144349877a0d221a6c3bd06990d3e1de834e871b0eec1c6438787760e1a1c2c3bb0709132e2a684ca868f0ef41a3434b877a0d2a283c54b0a0d140e2a585028a03152c28045058a9614122b3c5490acd3fde1ae8ff69e3f0ef478f500f806a3bb2777c0371ddd40362c6864ca01703f4804c04d0469401e2a085570fc620943a683b502e21a340cd80b5011a03da802c1a303ed400e2bc864c8ed320543b450018f0e1f563f587d48f0b20543c24fff840e03f26c3c17b038131d663a8d869ffb1c3416281f69ff7)) (q (ReplayFast.packedGroup 6 0x2a344048a85145e0eec49d83a903722a6c522493b950228bc3ac83bb077e0aac53d8a7f057224ec4a04a9b95362afc3fd83bb229e29e41d58a7b0d762a8c2c185c90bc60a2453f514f8ee21d6414082ab154629ec53f85c90572098c49dc759055629ec53f82b9077a0efc176893a957f00a43d08f8f15452a6e8a78abf15352a9e522848f154d2afe23d83bb157e2a7c0df83ad0dae2a9c2478a45021e3aa28a7c48502c2291255fc48b148a00cc55f4f158ae615ec3254abf83723ba2521c057002920265408809145e29143ac832d07760ef41df8301151206e41d482ab14f629fc15c893890130c1454045dd8b364572080c101148628bc8ab8a9b151a0eec1de83bf05ee434417c8013148a15e430a857b0aea188c13f8aa714f62afc40483ad075606fc2ee8a9f0d7e2a8a404caa715362a34522870107761be435d85dd229e0ea22eec48505022a8c2e48f150ff620242ee863b0c0a19dc2db4f158f423c5255fcaa7148a0c945444a498eca0872521ca430b0e160458d4a4387760ef48d58583155a2d02080c2eb0202162c2c49186820346a48cf91970202290c8cf91a9232e04041938a2a8203292408083270d362afa59bc5c90bbd04068ab8101090a123c8d88b36820304041938abea34b003c0564b09801a004c0554abf87760ef418d8b088e8f0f0c3ce85de82030ef41938361020246c401587590476096c56a8a25007a1d1c1078281050629e455f474787760ef43ad87610e521d1c038812303160bdc00680aa94930eec1de82f91492295434d8a4d0af6469452585750af200ac3ac823d0506083c3af877b0b6e18148d34a4987760ef455683511491465e8d491af06a2465c8d88a49949229d28dac3bb075602941d65197863646ba080c101232d46be8cf91a9235e46d2521d1b1148546d68db91b9064e46c4068802b0eb2289401e8ad5236a2d028dcd1b707760ef40b4832716132ab458451b794aa46dc0b48a0ca36f2934068802b0eb200f453891b5853646ce1079193a3261d828d8c3bb077a2ab28d7c759048208f450b8169158546b601e805ea3570bac8c351a987760ef486851a785720b928d2c3bb077e46128d1c21104b946862bd82f8a33f0bac1dd83bd21a2461c1938a5ca33b103c228519b854e083a40ec5c91039462e27283f6a2df3cc42ef516b85a6253a7c8c2db0bbd2bde310847495e7163425483ca94930c741938a54943316142ef4759949245bc5798f9114321d6256fc02b003e284250cc3bd077e3eac12c916b15ee0ef41df8fab04b245ac181918b15be0f9450c4b1d837202c23acc7591f222bcc1de8a8d163a3b2c1818adca3331a3c2db5197820a0eec1de915705fe188c59b4f9195e63e4418e8a8ca32b1d843d083c29f230ef41df8fab04b245ac7c851938e6e017a7c8c31d15ef2a441f28a1095e70ef41df8fab04ae2bcc1de83bf1f56095c12c8a1b22d60f9457b4759877a0efc7d5825704b22ac22e5c5cb0eb23e428b3c3bb077a0efc13c916704ed464616d8946a31f15ec326518d8f423e3a8c5c3bb077a0efc8c4c2f905ee15e4008823895bf0eec1de8adea30f0eec1de8b1d155a2b72591c27f05592b7e56f8aad1645461603e827ea30706fc156518180e6024a8bfc0f122fb157422b517b86062bca8bcc3bb077e45de2ea808904fd45be2c7916ea2eb0b6c4a151738aee10028b8c7d5097545be52483bd077e0f24004859d04713c6e20380d11e3545b638081eb092e128c281516b877a0efc8b4c5a700aa08e28b3c577001e08e28b2c00f0155458e15680b0a2c301d43b0873d012d457e2078efaa2bb12f48adc04b07bd01de03b85cb07ed45662c883c4a2af0eec1de81190c5a0bfa8aac58f2281454e3fc85dca2a3112407e4a7987760efc8a34a49949229e28a7c1bf0db12ac60f881e302d52ab631182f8955701cc04b473b8e761d7a524cab115560c3c524830315594536001805ea2971634328514983763aa28a3c07d04ed44fe2c781f103c644fa8a2c4bd2287166c1ef4feb8b2212a47f54ab187760ef417c90d10c4629241938ab0a28300c41e4513f879642ac01b816aa27b3b9c88b4aad82c22ab289dd061041d44e62bc83dd08db11b426550878c56421a89bc967087a213289ac65f05da0d541975133995e39741938d34a26318d472e512f8aba113a85cc0151ff242e2896c591202144ae392820b0896159a894c2cb059a09b4112857ca24f197433c508b8176422a86bc1ff0172435c2ad5125830e1adc28150cf8e2a433a891c0bd017e0052890c17902ee447e0338061002944761d18fa8a23719c41a751198e2a14342ac4eaf8dea3abc166511783fe10f42ad43338cc204dc19951158a36066a889c7850f1d444687f80b0a21f1e343fa510d822600527a5c07d1e95280e28a8513140540860fe81730a1e408480a49339266307414d8c0292670a9c1508d0c910b30dc14c8d3891032204499850f11092206286851b1101442e0a484caa213197433e510782ee0702089c117022607da6b4c2a11ad14416215844ca207071c7d3817904f92626350869f13114406004800f016143fe1dd817b03ed43f62918566a1f705ec1c550f98de2184a87bc601019a10a2862c137218943d68688eb6a1e709ec040807d01f5425e1d29096a1e3272421789a4a1df10f44374fb182f6) (ReplayFast.packedGroup 6 0x4392083d13b020e1cb279acf3516653fee5578ffb1641462e2a4854b0a2614644f6513b89ca2a02887c2a7148d40b63118fbd821a0bf27cbc6791f13204c3f9472f81e2113a396c72f0e593ce67ed86809e6b126c3e34f13837e1b6a5f3c4e50d7e27ca5c1c5c709ca0fca5b7c6931fd12d9e2a6854f0e912d662528b5896bb128c1e2481d852a20725acc5490a9614ca5abc54b0a9e101604485d508092b6e36b853695af188c17e41238042041424281231f252afe2a5854f07fe0ff400585730795289e4098680944b15342a5879a944700ac89d83c282473e240914a0d874e1b7a459c65f1fbd2086352910f21a9202e0e7855a900f0f6c1ec80090ae20f223e4c2b904391f1e2a6854b0edd1f0e3108fbc8edf043c239474980960f6a3a3c8b30a1a22ba31dc6b7030e0e2a2e5c5c70b27160c3a3456f80aa40b22abc5410a2e18cc2ab84e99fb619f21e9c71f1e71085e1ad834c800f00c401b801700163dcc23d84e90c2e001c10b8b55020a128c5c3818f0ade2e0c20184e307a6117a2b7c031006e2d542518b87031e041430b847b002e201c1e9c7c90e92048a10bc4e9064e085a133c0430439085e2748031006e18642748031006e085c18e8b5e842f002c01b8031000e099c2b784e90b12185c7b9847b002e00340048217041e1d6c3e0845f09c6100c5b384e507a5085e11d8593157e085a2c9c57905f60cdc10bc21716ad15be2748589000e185c2c78031006e005c006800b020e04145ae82670b961ce43ad87f7041e0c8c18e8b6116be18ec20084031e262dbc3e185790b262b6c17e876f06e215bc2e48b588f8708ec5078a0d0b7616f42fa8f768c77099c2c4820f16ce18ec5b747b18b3a2afa31dc5c72216177c1718b5a8b97002c01b8031000e04140838b5d04ce13a47b9800d1de60c8c5b08b6f15b615e430b847b0b1e00c401b801709462db435f863a8b834494281817d0759099e14082a3051a2d848cb8b58800f13a47b98031006e005c00685c30b82001c083810516ba2d545b382670eb63bd440583d389462db2133c5890af60c8c18e82fd05f62d845af8371066e2d645ab828d041e085e11e8b5a800f3dcc27485c10af6170c30b847b006200dc00b800d00121ec45aa8b670b1201d41e9875b0c320c8c18e82fd05f62d845af836306e20cdc5ac8b57051a099c10785cb0ee2085c00343d38aee170c3e087ef0e52117425b83d3233d1ec67b984e9064e00c42e085c30c2e2e0c40387c30f621f1c405c0752315201e23d803108be13943e345c18012003400b80370062163c23d85c08f8f128c5c345c18b82186630c831106262d5230ccb5d064e2de22e0c5d50af615dc30b82fd05f60d8c1dd85c116aa2e245ba8105063e01cc56b8b7b0ee20cdc3e3800716e6117402184b707be2e022e0c5d50ba217342bb83270b120c745078b6f16b22d7c1538ad71de61d6c107823b0c3113a62c78031006e005c006800b16e22e2c5148a2509d22f645f382a70b0a0c845e788070eb6083c187831b04762ee45e285c1101615dc2e685d10c31202e11d8a251452100420185f51e263ddc7f38b99047a2ec2403c031006e2dc40828b8b1ee611ec5f38321179e13a45ec800d00163bcc3e0830f1772202c20184e308be1854403480b8af6175417e8b9f06c62b5a30ccf770b7913a60188be700ea00c401b8b7117163dcc2c78017054e0c842748097031e128c5f245c18b7617042bc859705fa0dd47bb44e98b8e161415380751446289c39c873f0e7a3bd43fe876107ea0fdc2ef85e3041e139427486050e2617a47cb823b0b7620842c987f10c321d5a403c2fd06c60dc456b8b9e8c77162479a86770c76202c40387630ff2083c2b4823b0c0a16ea79ac5bd0b6e08ec3028f34a33f0f7c5b2519786e209f28cac4e513b9461e2ea8402a2bb0e9c15a514f8aba113278dc5c707ea442c78d85dea21701d404950eb82ce05540fb4aeb86e20bf256dc2fd06c60dc456b8b5887eb01d42e383f495af172414a8266957f0cdc11b4ab58d5a1b6a54dc33705f529a6339910a94bb15cc2b8840f07ba2966007840094ab0e9487547678ef61d9a528c0330262292e00980b08f3f1e7c1e14a2f847a083a515c809020228ac517830914b128be528832115b528ae40481011456202452e8a2f0202292c8a7915c9497455c23d8aeb0b1600ac1e187a30ec629a45288a4b051e2952534c30f156a0a3c56b4a5d9012040452e4a2f901204045178a5d95ba0c3c52e4a35802602b2517ca2f101204045348a2b946a0c3c5154a6d8d263e32534cabf14d22944245848f15ce2a6c5764a69957e29b4245848908fa29d48c38a6894db0c3c53651878b1a1884347865094db29b41888a9b14e92afe8ab8abf1496455c1878ab4a2af0aac53c4abfa2ae2afc8aeca51064e2bb28abcabf229f0c441878a74957f2afc575ca71061e2baa55fc58b00560a3c8a78a51232a2952540c107150129562c5802b077a083c181823b157e29528a7c28f061e2b5e2c5802b077a0f0c3d18763041e0c6c11d8ad7157f1a441b04a9b877606fc36b83ac9503186c22f4a2f901204045178adb14b30c3c52c4a2f901204045174a7b82020c2456e4a2f86120c8452849418b92178a49dc6930c9d20260808a8112762024522830b15112026080880902c22a1249dc1011502))) (q (q (ReplayFast.packedGroup 6 0xa245ba4bfd85420a245fe52978c322e2a942cd611efa0a8416091b918153df66b082891a0915867be916b0c0220f42c6858f04ae4a142b09299250621b6954886ca50b1804759928525060a8494b5283970a4a0c6a752a98866268a7bec58f05be0b5417088391092095c3008855086235841508f7d252f302c94c928f9f5a002493552618dfa1bd493044e98c6a13a42ad4a058c6a28122abc65f0aad15861028561251d49ee0f4927b058d4a5602984c507bd49361b982fca2d745ac42f43e1a52a0f824a7c2d1129d20f69268c7910790f86300870b0e120f847b7800f252d4a9e300844ca52b18043858709098a47f400780c925293de62238f78a54b1c4431a867ca5473bfc0fb4ee58182081c77280fca543081c07e84df089949d693a8910a4c734c49318b7aa53f0dc48ed529d8f56206294dc1a701514a6638587090c023eb400780c9252f014c94ad0691e420b1a949c00925154a463008450a5131c2c384800f008e4a249234ee584ae163437e86f50c0241b477280a1076611342ae86d8a51f47641d9528d882a01541ee528b80f6069c058528986ee41a2943c4d507b14a1675984551ac13df65c28f7d25070f946aa527fa4fe3542940c3d11ffa12ec3e787a4a4ff09745c483e507d2355c6b0841524fb01547d6526387ca34ca3d4c7a90ab53de610585730ae23de4931527b86ee0214834527986ee09f293bc71924b149d61aa88f6a4e71c2c38482fb05f20dcc08881f6a4e307f492c526f83de3b7c936c07d058d49ae0f081b31e0a0b1a934c3d10975499e45d82d911e9494e929926583de03da931c0fd0186180a930c52b0db148d63008452a32f1bf437a925d04420b0491a86d9037e02a41d4801300f6465a91ac2c10dfa1c2437a870307560ecc0bd81b3246a20ba92fc6a51ec13b962b98709248e03048ed807d016206e40df81b31dca43fa91ad2350719497647a82db107d496e0df80aea48b044c23c5227a48a489a92ccf390ab5495e1108216a48b163492252558e7a442a929c5730ae21c2c91b80f723ce030430152518132156a513c65f0d0102663f2865f144d025604c80010129491637e86f50db6240c9228994a2233eb400480532221493e0258faca49b0b7446f4929886e24a2925c83f05c622ea922c5d9133148ce7ed855aa44f35242c692271a720c646b652278dfa1bd436d9241248a35249138d49050a341c2b9829d00fa09ec161860123b6163c6a8825b17120b8491980091f5a0f946ab52458dfa1bd436d92411ada16cc922524990261ffa923c0c1058d49164898635122148ce1ce886307362274101923301f9490e16f88d4a4831a6c2df523f873a254a91ec0c1040603f291dc07d0159041e03a8106a46f07740f480f6a46715d42b986fd0e1248cc03e827b016202b4161817b01e648da91cc923072a23fa91bc38921fe0ce491ac11105f548ce1c590fb030602c2918cb89245f03c4916c02d015948ae2088f54a453012c1ee5227873a273a14ed227053e0a746075227980a0a846a452238ae615c49115225840603da911c2c1046a003c13d5221858209e290fc177023547be00e91eea2533e6c89450f98dfa43e28d6c2472359155e3888556a1af10dc86b511583fa44523a6c3950e9947ae08a91eaa3cb07f48f2519b8046466a1e9c3bb07a53bf62c18efc9407143c5014eaf81923aba80bc431202d485e14a9216a423096490851f7828a47da10bc13d042d11b6335846ca1fb081487e507d83fa41f276ec54b1db948760ee81e901f5486e1d59219876605ec1c6521780e617241325215a0d209da909c109026148462c6868f1fcd483e2cb85990e19481e29392068663197c198520d80fa01e4165520b8ab248263dd840ca40f118c902c17d0a05480e38186fd0c5e3f92900c05307b547fe0f381df038544e60088143227147f62cf83dca3f7013c0fb486590ca47d44354865887a10bc43251f9a3f210f421d886ca3f321ac21f89f4a3ef089c1a651f5886626828f9c203017e07da8f8d1f1061e0c9c71851f199c60c446504c9f993e0c441878cd6993f327c1938e2ca3df09048d951ed8eb2090411e8a16a3d707b40f591e9a10e0bf28f3c54f018607da772c1e71dc947962879014940f15042a28a0686530bb419451e38baa02242948402a3c3337c6af83271d39477e2fc857c9dcb080c0e18ee501363b7a8eec08709ea100a8edc07d04f9476637a86fd0db11f4610387d12182447a8ebc17107261c640fe850f202a1f943f087e310261e2c7ae86831e920c4c0cc50c18a9643028eac20b089603ea8e9c20120ba01b4050809b23a33b7c0b5460d82da07a430651cf83fa066a8e6c71922112a0e19383131505279e2a6854b0a1e279a451c54d1145472e0dc807d055642ea54dc62315354726311864c916315242a7872e8e8f1d1c45851c78f9e203a810c71920414476134911ca38b0e9436e51c3821a04c28e0c591079946fe2a4854f089d46f60dc90ba9e7700b403e8f3aa37719141d951b980fa09ea8dbc1b91d51465623e9194a35f0cdc17c4a4f8536293a8d5c5490a96469e25385348fdf171c3f7519f83720eca8cbc2fb0719439624c87c2893f127c3e14a058c6e281256dc44d14cd05be4c082db127d025e1e1816f012d12c60de85490a9612c456d44a189421f1a396c4370172) (ReplayFast.packedGroup 6 0x4aae32f871924e14aa693f8552908710bc421527f8fca1f8c409880d24fd4a9e040827aa53f0a6c94f5297817641c609b90708d931b2414d9296a54325443198946a53f36cc1418d608d931c443648682a533253416888dca52f3b4414491b91a1141c61e8866120e14a4624a8506a51b23841688950a01746e413d808101ed362e48e842f12291d767448d631b1600ac11e875d05d12e6607c8b9923720ae45cf4c19a06e402a5cec28317390a1e60c8286a513116c74d528587a23a52903c51b0a2e14344198857240e216a939c52920611b266db86c8a4db17d422752678e32156a92ec0130022033a1b5c2b906d52326464925d107e0b44424525d9072232646482dd05ae23d2464c8bb05a62322926c149069d401e1cf9006a48749b4834522788a647ba410c3b7104147c6220843510853d7e7af9014a3df47c46b18c69062634a28cbc619252d45ae38a8517202941c6838840ca2a718d473c5111a2d6497286dc50509fe060423a50cd87a2319a74fc3d10cba12ea6dbc80d102136c638d855a993f1a948664c67993e319a6d7c5210a0931fe31b867c9663075c2064827a2d64974487456191be499c48741f9904e07e40368827166207e42b0906c97bb49ec0fb4561966207e42b08827120636bc923857323b649b42c6829b05062f740608601052e1c2c3848fff01e636c493d81f7029a31fa6d8c58f179a39ac1f291111ce136be14d828304ae2f7612e858d058236dc18e8da696a300ac1e1490992122f72598c5730ae2180c0fc856112060a64141829b0b1e15cc59891b901f22d4462184151d3d2cc65ce8b311b5e0f946d984151b613f861be81f69f1304540fb4ef7807a47ba749c149069907e62b0882703f23a4a74fc3e5188d3a4e749890305320a6c2c6825b18b20c7461b4a4994921d6a749c9030536306414c916b244e3c1c16086010b1e310c1f483e5189e311c22a8565253132960c583b296630fa4921486d874a1b7a1f0d1530ebd07e60fc916b0c0211442b0882703f232941f0916b052e0a6c1418065166218044368e9287c30a0c14d829722d61804228916b0c0221b41f04ca583f245ac300856105060a6c14b882705c221542188ca500ca2cc42288e93805a1c2c3848e771b6601f416187971ded32963008855086211441f0c57117ba39dc6d982c10b1e0f84484ce8707ca3a4a0fcc90f03f2209c381925d24ae2422598c02d00f63f848714909a4ba18049268059011a23dc2d989110e2e197c41f8905017219ec48684d512121af609b92808cf707fc2ad8ee701bd099e2ca826683f3243c92e860108a24974300924d104e15d40fc825d0b1a16cc110891111ee0edc32f9275226619ec019919683f34974300924d104e15842ba857306a20d7c48882570b1a07e41ad88f7076e197c33d8ca523e249cc17d80c521b519ee38b86fd0dea179c36d89130c6a39e45988e9f0cf61af47c441f98e2e0d4492e8601249a1c2c38481f903be078416391db00fa20b494288f70cbe4964104890ca50b1bf437a8703069e0dc436d89130c6a338c1908e78a49b10fc21888428ef30454926475d8ef21d74107473b80461cec8c040958046025439dc73b041d490e2c78dae904f240c2b0820d0f5f240c92188ee8c3318645b8830f17711d3e3d783f6839b04840cec19d039a067a389c6350e261d3c3a98813104e49fe7d086e90cf549be013820ea4d705c4925c1210ea9489e14b901385360a6461d4ca58e161c240dc90bb029a031403d81f698ff31fc193830f1b6e4a7c71b4c7f99d631fc18891db06e23292803c51b20fa3d7c0cf483d907a492c487474d8e2a1d32775c3dd01920b1a5fec9a300aa18048fe456197fa15840368903200e15848b58601249e4aac77583e308a24a3a775ceeb2025488e1aa884ca00f2ff42b0806d244e240c2b08bfd005a1c2c384916b04b249ec935926f25213b9617088569a070a2467e465582fe19525fec5611206489c5fe870b0e1220f446f80c1050e488c93d8d0301ea401a681c83d11be0304680c20701f52ff62b08903244e1c2c384802d107a237c07880e901de2ff4923927b251201f46814bfd8b1e237c300857324464a14680924f17f9340e00a813903ed15862b089031a0615c477292a104ba163c783928d25560f94775927ea5433b9441e925304164a9c46f4ee581f220f48b5825d05820a1a681c561120615cc2b892a104ba163c772928d255246e468152a98ae24a342c782c11a053b962c78573250a4aa4772916aa5530b0495483e91a0145ae8b582e110a54a86481883d11be030430092a10b7d340e9548d0107ca340a5b9c24f04862dca5fec3e31a050a1e5fe82869dd70a847754d2789460f1a633cd5918ce0c4c6934d019a023542681cd030512355a94dc07b25354abe03f80aca55b35441508c06a557302463cc2a11aad20f641e8c7905c220e22b0c1690ac14a460fb80c501594a3e6b082a118151586481856105ab265416a89429dcb163c2b980f923724aa47be928f07d234061448d008ac3489c2b08ee524814a3e8098b8907d2358246fc8df05aa0b7c464494f830e0e3246fc94f11bd268e02a82349097268c21789c68ac3240c2b0922687c3180494783e08ac3212c2b0929122d5212e17082d510964a442b042879a0e0a1c607526d818a49b2954cb8916eb)) (q (ReplayFast.packedGroup 6 0x25b416988888eef179c9048777110e223c97c88888eef1ddc96d896ca21b1c2c384870300ae443426552fb8e3217d437e86f50bce1c0c6c686df0c62194431085090996154c1e787e50fc2204c3da867d0cbe24e482a895e9f2b3e544e44971929a26dc4d080bb12e1494e103900724a64b32418c9c9137625ac4e6889b130604dc38d839310614bc64dd89a520e225aa194c70b0dfa1c2437a8328a597173420052bfa0e2263a95ec0c3089949ce341863712c148264de92db112543ce32e880aa1171bf437a8d8d094a1b7a803c60f01f1202e1e8840d0f721ed43e987e1101649a27cac9511376269497c896a9f1713447f2864123b2179c2848f8b13d225c64d0907112e13e2e38c85530fca204c95d898e9e4312ec4af4edd8e161c24741c07b00f207da5eec70b0e120b041618bdc9b571c2c384930d254e3c8263fc115173b0dcc17b4b31809e0f7225dc65d07a22cc425d426184c24bc25cccb9d171122ce2e7827a8f6f18dc459477f818610547ff47778e3207f49654557810a07da1c8c2d112910ca67dd823884c3098497d42d383fa401a130c9030e0617dc2ab832926221354169821706b607e42f885f30e0604f41a592c105d617dc48185f50dfa1bd42f38261109225144a4857d086602e432e83d105e2188c206893f0f721edc1c887d30f1a49a47a481d312960db435089530a423b741d486dc84c31c0c09e834b120607e41308daa85a713542fb85f50bce0b4c42486c99272251495f894885a70b4c42943298aae0824381806d089644ac07e80f909b607bc9798997065217dc4a143298aae0ca4481844b00da17dc2f9820901fa02fc11c912b0a1217c47c5825d06a226641ce86c88653240c0fc844b00da03e42fb85f3041203f405f82390bea13541ec84db079a02f40f781e90be23d548459313016200cc7f2816b1efa0d444c69315111a1a0c408877f1316240c3bb8f9512ee25741cd812106511dde2f885f717320fa474145578bee240c0fc87030aae43cc9888c7f042e0d6c13092730bee21242fa8945086e02e438c85f10be607e42f393051292445c1e8920884c317c42f98703208e4b0417582110bea1c2c37e87090bce0b4c42a80bb1f9a0bc4428839104c20af43bb878d1e920da442d81711dba20ca63fc903263a17dc93987190bee17d42f3884912724af488b83550cbe13443f28c7f128d4c7648182d310ba21347ecc65f06aa1c642fa88550dfa179c21792f910b2134442b86371fb2206433e523fa63a448a8a9c5f52631155e2fb890321e64c44307855692ab05940fb4557a65217c42f985f70bea240c0fc87030aae411c6d5857d0c460bc41d58953247e25548a94dab8be217cc2fb890303f20b4c431857d073a18d431182f1261a0eac42882611b55155e2fb8903264e155c1aa8938a64f17d448182d310ba218c42a884d073a0d54993532986b60d4448193290aaf17dc93985570bea179c26892bca6530d6c1a885f512060b4c42e886310aa21341ce93278dfa179c21792f92552481c42c52bd9092251449c92bd12ab25544a650f38bee17c410385f51206183c98c90f2a64b0a6c6d452bda57a25222abc84912a624e42ab8946a6470684058474b8cba04843a5532185fa0d3a879d0f31ef942b60ee90aca63f17347aa531da07e3f9298dc4970c5d4c664c9842f13154c5e0879202a62b18dc4c652d38bea1c2c38487031fca3b8c89c92d28d9318d436453138a5e44aa96fc1df25bd4c464a882d310c1497e1e784caa22b150492f91e49ec33d842ad4f5f8a363d7c88a455783fe155a987d2490d054c362e78278a22318148885069801e0324834530b8a2a2642984c29b05322fe2983c28919fd22164998884a58b149c9624f39a4ce197479c53058e0647dc78f814923fa4b042655171866619848b88786a6072e541258cf4a5fb10bc1e892fd0ab54c062cb85baa5ff448c7ff52fd8f764152421c43d108535561e886231aaa0c7474a52f1a5e24bee0fc92cca5f302ec2179070a5ef47bc97ad19707ce319a961c65d258618dc8e3867ea5e70d6c823816b021a4522978c5f303f216f2977c4690c5d4bb64098682a5d707fc21b855aa5d315e42bd8602a5cf141c77d838ca5cb14947a652e386960d240a28234a5c307bc07e52df83de03ea96dc71125b54b7609f84e0a5b707f480a52d982e20e4c7c152d78c821b6296ac5cf237149fe7ed8682a02b0e7c28d863524fe40523edc7db0fe94b4e89181f6a5a339742ae8e62a59f32cc2ae8caea59b165c2db51df8bfa477a965c55b0dca1f92964c7110c6619f2963c43320e121f61cf887ca58b11949024f659dbe3d92961c13724d11b9640986e50c624422960c62d0af91b9633081370dfa1c0c3e987850dc913ae352817509d51af633086bca57f10cc95ec0b920e11b9625c90c508b20bac31746838d061b9433f52bb8cba1a02950d2a112a54a7e4a382d111b13df694f8f7ca5730b4c4a1527390ba0b4c4a641f983f217dc481927303f216c446a52b782fa070a363c6330d8d49ce1688942a11746e413d808120953f663f487ab0aa63f64845850b10660fc4939885aa56b033c0fb52b383fa20ca4aac42f12a931fe4098c7ea2e30f4409b9170a56318e40908492839f197c51382ed24b2203c0e78781066123ce31b863511e54aa638c86352551) (q (ReplayFast.packedGroup 6 0xbac63b80b9086641c431b90be98ef197c4ce89a7218a3c2c95242198bea179c10c8c7703f633844b3895f12721c6497e911712c61f94268881324e533860fd85f50bce1c0c30a91f5134225344b880bb1fca13444d6863702421a0c6718cd9903218843d59095099531de44b888903fe185632f82d38e3210f492c42198bea17c404682610502179c4e490ef1f2a226c4a8896b09a23f944d88615024231a467082d318ee161410c8f551e4e171c66c4fdb8e3210bc9384a058bea0d445028fdb09aa4746430884d10b2215c96188549fb717d4430884d10aa2174419842f255528162fa85e709b61344424884d10b2215497c885c909f02ec96347b792b24bc421989a48e2707742b3467f8e2e217a0cfc3510eaa1c2c38486f5115644340cf89cd0cfe1edc102816102aa0d6c26a84db13721c4c1308a0d040a17e437e8709055a46140bd838921fe07141758f3f0832148c4278a050d06203c3c090c512d1213e16d843f1296251c95092888f6f067c33f88ab0b2e16dc3aa89cd0aea44341a887090e06115c8fc89c70e3207fc0b0816702aa0d6c92c91ef0cba3cfc17c89b921fe1084265467f9156067c3aa86f504c227342fc83510e161bf4384867f040a05541ad84d50f6e1c4e0d381bf0e2607da3dbc859055a46140bd838905d6217c38b884f101e1e04862884c8e2710642b3467f8eaa09840cf88ab0b2e16dc4e68575221a0d44384870308ae47e44e3871902c2059c0aa835b23de3cfc17c83a102f643fc0e284210a12132c2a98fdb109d07361ea8056833f096c88685970b6e15d43db871306a202343aa86fd0dea27340b0835b09aa136c4dc865d033e1b6458491650aba0bec1ef92f6833f07348e88a050cfe20643a989cf113226bc0fd81210a3a067a0e6c2db110e254c0e689468e270d4404687550dfa1bd41ad84d509b6273442f87170e26213c41988570db61b6440c8121071e142498a47139066218c42b81cd8a3a0e7c38981cc8f6f1d543db8351139a271c38c81ff087a445c98992590fca197c409835b09a249ca3dbc755139a271c993835b09a220cc42687b710ad4c9e3aa89c7139a47e4989c35106b64c4a98ec44113294c563a9819c9f6f26e442c49c7938e21724dcc94905b626e24e3d315138d27364308fb713994c5616d894ca6271c6498981ff0ab61f944098681144e19744b153138e32213c40c87e92566156a427c681144e197442748238e06208c7f2516580124592988cb0905f94b5e37e86f525ad1d560368754a5eb1c444e552e18e161c240888f88941b1bf437a852f141919560c1865484ab0d2c12a834e8f5302148a943ed8f520fb2969c50f13214b3684d8f7122a549960618424a4a702fc02b523f8dfa0aac1c49152a413014419451d1939e0e7c44c51538b9e09fa886c58d2599428e2c792cc9f17002c81d4f798406029407b4f7180260bf275ac59f07b127160ef9264906315c4418484b80aa47f2415c26f0759208e8fb882a8eff077c9704777855e0ad41d0827e8ebb3ad442547558eee1d741309253013a028c052808d040e1bd438586fd0e121c0c96688ab0ae615d42c68f791dbe030c8f3877f09c23ffc886816d099610b412b811302d611dc08e818709e209fc36c82ad071e208c4c9888d0eaa26324bfc10d1d511dde3ae82070eee10b407e80c311571c2c37e87090dea483c96688318ae6180a3bbc75d04c2494c04e80a3040e1c2c41885970eee4b342b9858d1dbe180c15691e704fe0df475b47779062165c26884db0eba0984929809d0146029404682070e160e3c12e92cd042215cc8e88edf0c06047425390e723ce4c4c113816d075a061c3bb8823939a27444e4889b0e3622ac411477792fe18d43bb83552622259a4bfc9cb113a40844e248318eba0984929809d0146081c38586fd0e121bd40aa8831241e4b3412b8573055a180c13f80c323ce1dfc0bf8a42906305540b0835b06a2134426d875d04c2494c04e80a3014a023410386f50e161bf438485e7071e483c966900f04ae15cc2c686030186479c3bf816d00ae0054089818102fe12d428488311ee2271c4db8967137e25fc38b85450cba20827b8c7190aa61f943f188131eba289c8e788888eef26543418819101e1fa43c08777241236c40fe833311111dde4db833312cd1d761309253013a029410386fd0bea17cc2f892cb0eee3e2c1a881610eba10b407e81e90b62095c8a9912b1ee20ab491f827e9ee344ac2fa85f3040e10b407e8b3104c2028c1e380a505563e347b8838f04c20e8c4cb85f10be64bd417592c1131a22344bb8943262a31d40b886830572203c3c583689f1702742f880a3040e183c2d890a28ebb1ddc1309253013a17d496585f10be6029410386fd0eba0ab413f8f8b089644ac07e81e90b6248fe1c490ed25823634283853a8ebb0d6c130925301461ddc1e385f5040e03442f38f8b089644ac26a80fd016a095c3ae4f71a47e0eb23aecf8d0c0a0a044cb8f710eba18dc838c9a912c241c44cd4f8b84c2494c0518777013a13847c5860f1ffd3e2e10381e90b624b4a3bbc77709b6454a3bbc26124a6183c2d88207013a17c4051877706b6428a3bbc26124a6183c2d8820701fa02fc052832904ba0d4426884db0bea179c7ca85e70bea136c2688971016a3f947c58776a62719248ec531186aa) (ReplayFast.packedGroup 6 0x385c100816f072a1a84377893d1d3704f43c9c2af0f131c2c38485cf04fe1ea404081f68ddf0ed432f835505da1bbc3c4879303a70cc40e9836c9c2f273c1d682b102de2f1412f8e168cb3098402d8e550cb2396e1d182b49cab1bf43848703040205ec1d090fb03820e24137812b024a41cc76f8e5521fd196610c826100b61c0c72d86591d2b411c732c2af06e20ad232cc755139a271c0ff893d06aa196272dc755139a271c10c81ff06a21962292c5250db1395602680cb042e4ba417d4e5382a60972726c1ff0ea2156270bc9c71132146c0b787ad02e21e443f4875320fa03648e74da58c66145c8674d55872a25da670c52525ad32b61e88cad221130ce61980d5178133662f3870309960f3c33e8cada53a415204cc71901324baa64fcf0f14d1087e021821e97bf061c973493d927a21325e2c393072a2272513c523206128161ca8982935b00b4055497da61626624a5c3550e2e0b6c4a58c9f127d25d6744855d1d1d22ae1908ce290c346444d7485f901e4a923f7c35512d91e9e0ff92668ea310dc4c5467b9952385c1878d2e8cb70e544c046598e32226480a89ce89234b8400a419f886e276206fc75101bd065e38c8f3880b7016c0cf81970e0647dc10b813d208e082412c8edd02d6136c019810d20e604c220dc11908ed0fae29086d8879b2f141f28e4a80b7065c381819f23ee165c046823b079a16c430785f51e160f741f58217208e096402d841b0bea183c32c89a123ea26dc1e884911fca188c74a46598bea183c2f38719087a445c3f287e110261ed42489127133a252405c90551fca19ec1f286231d12358c778831b19c51246318831f063a25a47788c68883717d44dd89a521e235547f2405b8bea098414085e70922016c4d091f5083626da02dc719087a0b4c72d8bc11a6a196432d865d00b616144ce820f21ae1fbc3ad449193762694878841b87a239321f5c197033e0f342fa8f0b01771d542f388611092215442e8859017610bc38c90f2879b065c381819f23ee165c3aa82610dfa1bd44e688ab214644344e38719092210f488b87e50f4e085c09e904704b2115c1e68969079e106c1ef84bd07d6134442f86d909fe273c31a8e991d36465474e485f827a07fc04686fd0dea1c0c28492f303ba080428388990a6e1b6c1c783a32042419c4be43cda21a0f32248c5970eaa271c88690a3139a065c381819f23ee085c09e904704b2124442f843b08ae25a41ef84bd09a2215c31b8e891ac63a6c18d847d19c63a740ad92f292d34a0c18e86159d123a541f28bde8923271c886885f0876115c1e6d1330066056c0868edd0029067e2f3819f092218542fa84d50f6e0f3433fc35512b90f3624886f50412185430784db0b62159c1e685f50bce067c26a87b70b2e0f640cb875504c219fc4b48a0d111a2c244c68121229232ac1f18cac92d3193c42786351c960f8c728467f8bce17d426a86f50412183c26d85b10ace19fc05b90710c6e397432786510c42148472b899108b6263a33fc5b1079a17c42fa8f550c1e18141408e5b1c86394c2c185c70bbe1fdc77987df1b4a0aac7f2867f0c463ac230ac491033e065c2cb8755139a22ac851910d0b6e25a42ba82090dea135426d86150ace19fc21f89948cff34d472e9133062245240868e1a8c2b1bf437a842d0aba104436c90db139e11c431a867e8923067c0cb808d0eaa179c38186150b62183c2fa8975132e0d544af913712ce24e47f280b90e3207fc975867b25fa1f943f089630f9a1ed4268813f081a25841e783e50c6e132c22c84690922142c4b249758bea265c06e85f50bce1c0c4b884d1027e28144d089ad1fca02e431b8e5d19b21a0a30ac9cd0c2a25a61aa893d99c225a230ac9cd138e1c6488b87e510260b4c3418a270cba18dc4dc84d1127a0b6c4ba419f8eaa1a0430a819f0bea135426d91d0833f18543aa8681032e165c4e688ab214644342db857509aa136c0cf885f10ae18dc73286071cb9067e37e86f5085a157420886d921b6067c238867f9caa4b4472591951cc118563aa8681032e19fc30a4681a446218233fc5f50dfa179c437884d1092215442e865f25f23f6438c842f0d0221644318819240e41ba30ac9cd2446273433f89c7221a098437e86f508ae185436d83a71066217c42681fd0876494230ac9c7139a217c431843b226103768fa913701ba18527cacb310995213e4b68953134e213c4de489991320b6c44349cf939e0b6c4a94f2788664a02785c5970b6217c42fa930499c30b6c49c48778e2a482a0cfc6350c6e21da0cbc19f0bea183c1a882610e161c242f38197013e08640b3815506b6338450690b109aa06a40df87b703ee0ab405a923f05d625742f38c7708664afa670c5f506a2179c98c899712e213444c98a0583fe1c6430a855b12c21f9431b92ec85a707fc169497192e207fc38c861512be24e497e89629353197416942198eaa214a0cdc52d2161065e0cf85f50c1e16c412b825b06a2165c3aa82610bce05840b3815506b6281410c84d509b60f643db8197110e2224447884f1125065e2fa819712be258c4b0843307a2048466a419783f61bd42b385091dba17d4046870b0dfa1c2467085211612459406781f702da06241d18d8d0c621a0c40c880f0ea61e040cb819b0616048486289a899c317d42f3864f25ee))))) (q (q (q (ReplayFast.packedGroup 6 0x26474d816f0132010426a8755011e02ec2fa85e70d9202dc4c5898f258e257205dc5f50d02214442a884d10b20bb432f8137218a4004934409980b6098438186030cb605bc02084d50bea179c0478099109e02ec219809902de17d402084d50cb6023c2f3884f017602e431a871101ba0d544b183d1081a1ee4409912681bb05bc2fa804109aa196c04780990bce213c05d86c90c6a263c38884e8817718d438886fd0bce25144af899d0772197c1aa81370a8a31dc33e82eb1032203c3ea87f109721a7c22c8bdf133d0266047865b008205bc3aa868109aa17d44318855109a216432f813724d2471c952408f82de010426a85f50bce1edc3c9404182de098402d80bb0132037410c899713261bd437e835b0e06411c09e85f11f1647dc0ed882300262b5c36c85091b1a0e3c17e85f5042e3c3c0cf82eb04221c6472687e10fc63d743a8878b0eea1c640ff85e705623d2415e81ff0172179c905878b1e9201c437e870321ae0fc4020836b112901063c58f49076a07fc2a0811f20ce05c404790b70e621a8c020872a857b223c4cf92d919c2266a158c93f016e40e415e42198eaa21743c9816f0bea026409e8703042e0d6c82380dd1e1e0cd4130805b0176067c2f88f8b23ee1d5438586fd0e12179c38c884910a220cc42c83b903b63f340b883930cba492c88a885719c2216a0edc575259a0aba0cfc201074e076a04cc993043205bc2fa875102de037410c819f0b621c640ff85f50bce1c0c04c83551272257c4ad8fe50562258c09f84d112c2156c3f087b50fb241541e784cb08b211a44b2850b09d50ac60b789390bea257c38c81ff0bce4bf204cc26102de037410c819f0b6202ec158813f09a217d497d838f074e02644ad896124d6222204cc71903fe156c3f288130cbe19f431b809913350ac638c81ff0ab61f9421083b9016e257438c81ff0ab61f943f085410bea0d9c09b82b10e610d9e04c899c85631e142f3865f06621fc41b382b112f510864a4893905631b947f241db8f120ac20cfc21901ba02ec0b785f50dea09844e4819f134a25642a081ff130625ac1da84210a8e26ec09b81db0fae41322a3c96b12a2260c0b785f5134a098409f85b11fca13444d885470fc2155437e86f50a12146436f83a71135151e37e85e70e061e2c3da9055079e132c2348621138636341c790d4884305c40ba889b13860ede1d38f5081bb196c05dc26100b602ec06e842086d7061428340dd80b609843818603043202ec0b785f501ba0dac4e58967076e197c1aa8661129a47d42fa89a10c6a4bd466c85f51342151c97a85e7254a203c3f8869f137e11a42d88fe48cc30dac10c816f0bea47d41b5894d02de17d44d089b701ba259c1aa89cb0c6a4bd4274c5e719590dae06e8219017605bc2fa805b04c20dac3a881ff0e3217d43e6863509d20d5449c895f016e1984444839f0a3641f43f287e3102620347d086e90cf113a60ff87190fde02e433092db09d222223f7c5f512be13a632f84e88f9b17d44b687ef0132269a330c6fd0bce1c0c10083a11f4e05ec1c485091e7e497c905436b81ba08640b785f50cc21d440ff836b12c61ea632f835509d31c64274436b8c6a07fc38c85f50bce0dac2ad83550fca1f843e987b51e4119862fa85e7109d037610c80bb02de17d413089c9033e27444d2895903fe19843d4845901ba0e8444d851b20fa1f943e684d1256226c23d4c5e70e06132c26883cf1362145c43b4661843205bc2fa89591392067c2f392f088430ad415783ad04021e2219ac7031096132a06ec05b056a098205dc16f0bea179c099813f027a108405d833501ba0d543f7896712b6257c4b187110a8207fc1da86a1086e19747b040dd82de04fc09e84210176179c09980dd06690dae38c9233239903762fa87550bce03744b84335939227445028a070e2a260c4a889bb12d60ed435082ed0cc21fcc3fa87850f1a0dac19a40bb82de04fc2fa80ba8f271d544374421827a098402d815524120abc12e826f00d63b7a0b7c05b04c205bc10484210f2604f490481551ca51086210865b84c2016c72d4421843205bc104826100b6273c2108e550f261d5437a89cd0dfa179c09f813d10423edc49e865b21fa289c1fd84508cb71514388894b0cb6262437789808843016c13084210cb30eb415a442184321d544e689cf0c6a016c13086590f52193c15782190eaa273449e835502de098402d826f1042173c104870b0e120ad41b8837703ee156421084191132397406c8c38913305a40b092f690433b7c904806b02aa09723d4c4db02dd1e3e0f381ef01163b7a32cc7030c070d6c74a45598b2e180a0b7c7550dea273402d82610dfa271c38c821903fe196470b816f04020e9c36d86df05624c7431885090f12156409f813d0fca3edc49e881306aa47320b7c2610eaa016c4e682190cb2385c4e387190e0622640b781710726492c430878f06b6411c8fb82af05d607fc12f85cf06d23e2c3c892cd0fd24b5c284931d0ab11e3e32c8755139a0864130805b1c2e271c49e85e702de22641c985410e32197c4108171249621843d482f905da0d540ff82af04be1e3c1b48c2b0f22036481347a98bce338426889c112963eda3c7c2ed139a0d54385825f0b9e09fc3d4836901021e3c3c290c51372059c3e24e17938e1c642a085e7139e) (ReplayFast.packedGroup 6 0x2b4458c873900462ccc259823b15d21cfc3d185bb0b1a2cfc193831d14de057458147a3955e12ca39fc0d11482181459d8f930b961e8c593873f16ae460455e4ae9a37e2cbc58c4ad187fa45545104aaf8b3a2b4411e8aae89670ff451084b322aa2c62259c3fd144229040118b330b16083c3b087a109661ce62a487050a9e11ec39c8b3f0f86493c34786608e73123c2418f3514dd12ce7c98b3a87fb12cc5938f670a96153c1fe83ff0ae63c62259c4b3167e1624520873904962b4239cc0751946008c599820f16421d6c58c872915d23bc453744b39482008c5998ad1049603542c68f81164e01d45908b190126328c39c872915d229bc01b84b29f032d5c55e80990b0a2cea7b3cb211631328e2a6854f007a00fc7fd4b218a9a153c1f28f2d16412cbe2a78b2f07c60fa4590924f14412c760198b1c96672cec14d8ad095d304140818ae9144a2cca524c105090e185c22f485f90be329c2418ca290bf123c2428e328f03292410741d386aa0bb432f86a110be1e043c581d29ec3169c066927c9ea7146c0fe90ce9ea305f410285230389191e28888148c7f191c31f857c9e730efc2ff870c9e5b166c1ec4ea5830a3a92790c2590b7d3c2e2c685b69dcb1c7c3274ea388463a8c77c4edd9d2615f41fc85049da7061c74a8fcf1da53b560c38ed38d6e0e22758c59b22b536de6db86789d5b16343254ea583020052751c1e9083a141a74dc1e90a0d3a560c390508e271c84290871310ed27ee31b863913f53a4e35786b30af939862fa8ef89cab030c2144e53810e100a726c5990cd615f270bc281015d37de0168f4f083a01fc27a81f701de02aa6f4c07d002936ce23d8f7287ef171c1fb4a2f8b1628ba6d7d30d22ee3be26d1c63d0c86477a6cdc3bd0cd21c326cac089230d359e09f8d258fa23ffa682c449018249f47864ce58b5e16a42be4a35801a28d264ecead04713196632832706223272670c37921b1319663283131a4930ae2fb8f0d18560b2266cc5770ae616f2667d08705f132c69518f0c995b003c06282371e1931de77d8c39080131ae15580ae8c4b18a4312870c989f19ac3868629099531064f2863513c530e606282ca9857031413e4c1793a60f444ed4c159f5a166c59880551e19302e2ce82369813187c30e870c980f095c7f34c058d5a0e32600c7231e791dce38a85170c721a843b985528ccb1c942258f3c8cc71994331857c97fb0d744144be38cd2495a0cacf5303292f4e38d8bd287f70fec2154bdf8e3a1b625e9c1ff0882156a5d3cbe9062630025cdc71f0c252e360dc86de96d7070c5b1c08d1455292e237850690c3218442b4a07809601ac7b34a0587b23ad44e8c5a30e19273e90785b6934b26942df493d86aa24f21e6c3cd1ca1271e1f28df4938715bc16686011d6927060958125077e3fe40fb817920e526ee00a8ff900920b32402d30f100925ee2f5897b224d201638b860a8fff17a438b860b0ffe20143e989ba937f04f40b549bb8f5612ea4dcc62108e1269612e859d0b6d268e2bc85b6933b241c77289ae933715e45984823904637c4709848f192526262458dee930701bc022804b085125ee924860a92e30f7c0278ef892d7012c03749659be2382c2428c9292c700dc1e3495f8ba20ff24adc5af0b523d6a4acc13d069d25462d585b11eb5252e12b92409293092c42a493f8b2e466249cc18f0326321a44cc87911c60e644684895803646b2146c287051921de3558dae90c717bc82a485b8b9e488242cc66b227121562c2919a90a31abc962484f8ce63a4a2d3c5a7134511b62e6922a8287050c2364821874a3ec215ec2bd1b6116862d08bfc8fdf10548fe47ed8416159a0cfc7ed033d0a3676987ef1daa0a3461347f38fe62084627828d1ac11fb675287ec909b17341fe47ed8fda30141478c148fdb0a9c3f6484b822a0622424c04b23f920ce02487848ea3121c62047318e621d4463747318906123c63540bb8e6202ec7e848239046325c2448c88904712342458df490431fcc6d9480d818203da119c5a104651fd62e385c91b451fce3f9828f182d1fce60582951a091fc610380f70182402a16fc2df13291fbe769828f1da91fb614a82a919fd1f5e0fe88788f9b12241e147b99dbe3fba3dbccab196e120c65847ad849a2e323c9c5891c291e162d082348eeb1dd424784851cc11dd672584871c891d563aa8b6316d6120c5b847558eaa123c2428be28eab2f542438bd28ea312146b347318e623f4239dcc8d192632248ca8c908e63121c2478dee8e57003452546e5975e1b265bb828f173515062a08ded0d922e922a0c5410d920f8c5d345418a822ea2364c3e707d237a2351ce07051e365a34fc1fd20c919f63bf90ad01fa479c5984661a13a138232dc5f91e9e4992316c2c11165180e153902a8bcf301c1f28c08883718b420d45478b920a540399091012515162c18e908a830f946fb44eb9be637ec1f28bae89d34a3c14d8c4f05324a3a1b3cd17054e308a19ac367066910866c9828f1a210dae689828f1b290d9e7518d9b0516347219acd911bca0a3c68742bd8e363e02158c1fd20cd086628789dc83b74b740b5419f987636a41468d4882df1c2c384811f822611ca06ecce50906333a05dcf2d19210266146873a811f09a41d182ac80b741f43f687ac8083016c13080410412)) (q (ReplayFast.packedGroup 6 0x23762fa842290730334755470f95ae3c3c08a8f088c1b19a41a4859d25c506660b881fd0e3247943f287e10fc6204c3c58f5d1e9206641828313221113de3148470829341ac4b181c2806300c427b8c6515423f64889804b029203047fa89471db5052601884f702ca052227bc5a321ae48a41f6cedb217905267f083ed11762d9c01883bf18ca2a841f6804b00de00b47f09113249e42f4066814920361f14386870f0e3e237441c88e3222e1f843c584f711a21fac350860c89ef0efc8898edb027e2a847ec8b67125213da879c20121fd3f866328aa1222a3d840188edb21ae0fb48898fd90096251c48182dd85ba214a0a4cedb21ae2a847ec85d315423f6488983bf16ce05227eccf1d1ec20b2a0a4cf611db60524879827d06fe0e0c7ec44f782d20d2a1f6c4f70062319488a8f611f5e3b6c86b91130096251c01891152226319493e84d700b20f3c1f6840f213e26621f6c427085a11144c9885307da1c644cb44f798ca00c488a927d00b20f3c27b842d1a0a11144c9871507da214a27bc6bb09ee00c463291151ec23ebc1368edb21ae444c55090f3207a49f40258ef91fc201bc016802f056a100c1d690f184024ada7f0d1131f5e435c7f049558a3a229a27bc03118ca44547b08faf1db6435c889804b128e00c463291151ec249f4550903d22260efc025806f005a0ad427b8ef902ca1f1427a90f089ef012c037802d056a3d847d7826d22263b6c0a490d7154240f426b83bf16ce2cfc308870d0d9e1ae427b895487db07fc1f651319cba358c18a8e78a22b00c485e924ea22715bc85e874898cb31942df50f38096002c4a3896aa1e3003400581ab03113f8602589469cfb33146a483271cf9359e6b383231c51359e6b38c6f061a317a6b3c30b064a34b24a3c3bf040e019c3e28169010a3f8482344f98e1a13e486c42d792860b5c42940318b36456c0b48c650b7a163425e85a7109e359c46a804b00de00c401784d1128e3b5c3db50ef8b962a5286cc62508ed361e1d08d86a1af168c339915aa19f1c6c1f64d6798ca16fc2cd924f19b22a848ad80c3202e112430986f9217e359c7a750bf8186340285bc5d306f209fa632c59b09ae456a550c5f5109124d66328aa08ac324d42b050a39d064ad27f0c115002924d641e8261204d24a61a08fe0908f211c4948934a12b42f49659094a0cb214c83288d4a13b15cc8c750959df60b22848c62108ed423604080830bad41c631e86430af941be85e8efa85c70b8c46c4985873e26126f4c04b005a37a24a3c94705ae215a833c6f3069d40162bd9004a0cb0b8c4ca5055818602f420050518bee010281cc2b500fa0ab2813c0c10599405e06185f508923be23ddc0b9202e1eec5e950218b3a309a80dc44509aa15bc87b4c27827a17823f5c38f0fd60a5c14e47eb8fd634741518c26a02b19cc926500b9b8a0c3c64b4aa19542354a802c26d104940061ca82ed21aa444c8624ffb894a1a1c2704fd983ee058c1a54fd18ba213cc2014fb7881e49f27d8cd951f3a0ffa7d0c5790aea16da7c5c2371f5601341654f8989c636527c0ca5d081e0f24004800b22e60f727bac40f07b93d9e2c78b5c9e6b0c441918327193538a679a830f064238a279accc70612329a6d7c22105992ff63348bfc8ca7137432943d58bea0f542144c9f993e3c7a6b8c277018e36ba651c5730af6194a620c2b9242d222e5e2888a974315348464b3f8af215d42de4b3ba10e0bfa599c18108ce1402597c1090262053c80240e784060712070c0e103a2039a0e7c71b0876073a593c7591422091453f4b218626347a58dca4715062aa258cc27704f2004c58641d3872a074a2abc2770102155a58bc23f04822e823d6c7ad1ae12c5627784708f6f1dd43db4b0d8aee15ec17e92e293f727ec6204b03883629a256ec70310660d32568c5ad0b6615f216cc8d512860b644ca4ac98552300a55dc1bd05692a866328e2b061e334a546c5770ae616e253dc57107bd29be2bb8a1f8ae616da463c3bf0e4a17dc38648c5877a05047c483f58cd20d2a131c58f1ee9086e5648759118a287c122803d14f6040456e8b1b07ea2aec2e48a6f15420a045468585003a083c3ad8ef30eca098c176821a918b2c3456483f514de0eec1df8ad104b623144634ad1951a29ec080917b15b923161fa8a7b02022b745648a6f077a0efc17688c494f70fd4550808d055d28ee207924e87eb2a345648a7b14762b4406a8a1f161a2c0c1df83bb22ee2c5c58d875910aa1d6c3b28ef504ce0fd458a8407249d2b465688b0d95921d6411e8a8c96071d641de8b0304262572581c3bf077645dc58b8b1b14f628ec2e38aa105022b2456882db151a2ba62c2916f10a92b4653d8a3b077e0eec8bb8b1715420a0458d8a8d10aa008c55ed2550ec129ee5469157161a023453d4aaf803a017a550cac916362a8453c8a3b05420ef447b83bb11fa0efc13c857b04ee004c17f8aae95432c6c5648abb14de0a245504aaf85da2b72550c3bf11e929be3ac82b915752906391861294431a3c80d4939805e484c0d28f16870304f41de870d069e0e048f547a38bde4a5a39fc93917d6064460f47399142279428d89de8e5f423c55543fd87fa2a82259c54d0a9e3cb21fec4b31632403c1fe44b389662c8451044b387fa15242a7872f165d0ff652083fd1442) (q (ReplayFast.packedGroup 6 0x70c3e389f3151e2a745188b5708fa29f448b82951549246e4f7850b1236083447549ef922e083447349d78a121bfc37b854b0a9e3dac5c6854d0a9627c44ea89ef0f36275a4f8c54b0f8627cc4eb830f0d1e452c3118ae513ce2b824f7c54d0a9627543cd89f314a60c9c4f38b2c93d3065c21a880b8b6a3fa20e8c5490a9e01b4432844f04b62bf20cbc4e70a1e15342a788b109ba263c4c589970e3219740cb81d1101522c62a4854f2631228e4c8850d133122862a4854f10ca113c54c489f8a92153c51a8865089e0bdc54c8a67061e2b8a3dac00f00dd143e4f48351086a14240f981e503da04b4814816b11621c2437b861289cf223425dc54b25a510d62a584e70316227c45088a9086a228c28789ef0bd207f42a584dd13e236c43f287e10fa61ed425d4a0b86222a1a4fbc5490a9627d629f89ed13f214444ef44e789ce22324f9c54b153a2a3c8ca8a9689cf139c09688a913d326342a5850b132122a62a489928a7f14fc28b850b13e514fe4f2850d13b9139e28481e503da22a40e1888d0a1207b40f288a90386139c2a5889f086a28b42a4854f031e113451e44e7945a14240f681e51152070c2a488a7031e227c4fa85e914ca228437f86f70db219144fb87170a9a15244f4850903da07940e188a114ca19144fb865d0c62282c2a589ed0a7e12647cb84e7147d29962a4854b149f22944fc89ed0a2a229a452cacd115a14344524a2d8a1207b40f288a90386227c2a4854b0a9e29944548a2d0a9224748878a72915322a45274a65886a2b6a527ca4714e6293c48148a994ca439451288a8959b143c28d89f294cb29942a5854f1ed62ca454b854b0a9e3dac566829b1205299653284e50a962642532cb35153a29944814a839eb22472532c29b159d294e59c83271539279e272848113b9275e2a58a6514d6465452f49d5915229dc523831114a522a65418aef061e2aa221ac4351152143c4f748a18a96279c10cc8a10a320862450c8a50a16228244fc5490a96153c4ea89d70a1e227a8c5c0092349279e2a488a70a92462c4ef48a393ce228a794c3c7078a002479452658b62497e7f28612a4b33e6c864445d818e032c8734105820a121422e4497892e3dca92ac58d0d224722928cf3f1d29493639285f5088a184a924c3271931306e5ff8c1b062230a291fcdd71a1a0c446dc41cf86aa073a071c1ff01c548ce64b8c83062231725b5c36307511abe0f581e316d511be357846f240947ee02991faa45742bc0e15223a0f2070a910c0890baa09ea8bdc17b22f5482e20185d10dbd48266a583131a45481e06580149b4b07fc6d25009871a07dc15f9008a3fb026c0508edea3eb029c04f8ee2957b0a6406a801d157a25228f2c10508bd290e2ce859b14853d962d786b51d260622797c525031107760b081dc9d770dec1d647158b0a3bda0eec03300f6042c0d0806d215a184422581dd22a216ac0f681eb03d2079c00a8f65044e088c38a494d8d561b6a38ac42d034201ec0f681eb03d207740b68033011a484c25384ad09a21c541c79163071e3aec1be90f48e2b221c38a8889934225344b387a3136d221e4438889111e1e8c44947158d3e1c5428789991e5e26427b2c05707b213449094c9f80f64c8a4e8cc9f24fa213a408c57d100616da3e5c3a70391167e2cf89d089271a0c24987cb10213b468f28ed098730efc9068f6521c5213677d8fb1109a30e25d3cba7182147b635f856898870a6414d8c42a3cb0a6414d8c5896432c84685479f83d61e7a38ac1fd0e29067623e819c86af197c1ab4d67871e359a58bc23d162d14963558524945f00ac517493f8b1a24fa5eecbdd1b55477e03e91de9e6b00ac79a4b158c522c52593d1ed164d0f5606583d49b5f17dc6d74a4b89524562463c549118d06060c08a4aa22b01f488a480b885e202a32dc65b1ca936ae2e78daaa3bf48fc96a51d18f5a33b4686824716ed473e3518d168bb7160c2ed51cd81863be27cfc4452065304e7cf8c12a0ff1c8483f51c789b614ea1b2cdbf06ca365a8dfcc05075146b66948d35060a31a2853c69b04b91f3e14193248ddb4c1c6a4452d840e14b4030911f209e429a296c0f91ffe02fc8274205840a14b40e1440d87a21ed43e7840d0dda49a28cdd01b027204ec827905ca32301b43dc518f8c024b2a8c3c59d04b23efa8c0c4bd0add0e161c483850ba646e28a8c0c322a12b762fb8adca2f70e940e251739c1245be6479157864e345a760c4411081282626e85328d6b1ac435a8ce4935f144c28e851914111cfe39f8ec090bb07f40fd885c90af141c28086ab0a790b8e4d782e310ad44e62f792f8a26f0dfc17e511585563382889c4df08ad37e66fc83e51bdd1eb658b87ac98a319a41a64c4b8cbe0d5496448158d5a0e8c6c647db8cba1f6c40a4c3f987e312c2418c5086af0d5c16941998726143c0cc510984060294406497b8e2e25ea6c7cd8f1a1a0a3c6ea50d785fa3ada80dc06d1fdd3f86392844b0c253f662268457018610aa5c9c23d1725218e1e888628f3f07b4386419d8056162c3cf913a81bf06740fd80de9447162c5114f5f803a16148b7820e8e2b1c547af4f358b16083a10fc595043d3aae37d86da9c533cd47144c65867e08da2a9c7190aa5315e6e08e130622346a5b3cc5717ca0354709494783fe03943a087e717a5) (ReplayFast.packedGroup 6 0x7d407d4b399d2613fa59ac6f30e06184a597c5c71f212ca609e8b28965b0c6c18f8d62965331441a685990b6d2c9615783770569210e4218433124d2c7e193900a86d70dac6fd4b1b9a3636641478e10926734cc6bf823d1b9518fe4428932880b10142ea8fcb224a18fc7a691770b6e07a47864b138b0a0252499c9331ba92c2e2c2858919d52c1e08881f6928b008c885474f8b8e1d3a168c2d112892bfe69a8dcf047a360257ec243049233d257dcf7d239d2bd61938cbe95e31ec417d4aef90522ff42cc85bc95d7004400785a91ec92b965fe8a930b7a16641c04ae39d261412570c38304fd2b6e2de8cd90f860eec13f4ad989be16fa35ac3bb0d6a14fa567c3210646325a566c53f0db20eec1d64ac5958a0c6c1818ca0958b32bc1878e1a957f0c541818dba8a3b060c0bf801482af17d4980414b8066052c0ab88a90a3a02ac0d0804695731f1c8804aa9a01e455407c4aa58cfa150254ec4491e212a661008061224207dc05e80e920e6070a25dc203018212ec07b4a9783c2416a549c3bd027a07da547c65724ed2a2e90c8386950f080c3cd4a7d8b364a5253bc3bf027e080448d87c502d601ac83c4a73840e03040fb4a6b9c5248246314a6787f21acc74d842a94cb163c2de4a6186e23c3a28ec8a9006641cc055450f8a3a143a52fc58b16a1296e028804d03ed295e0f48f691d8e17e42144a539016291e0d081f681bb03745238ce709123332523c47d08fe334a06ec0dd19d124a607a80ed027a0d747fb81f70fa223144949121010a062251fc08503ed28f620083ff0ba2140a51cc0f30ed928c61609152945b061c1c583891df64b0474a4a298c96268c30e861f0c1e2896308853e9347268c3254037806e402250ec03723f5167e01b859e942700dc9154811806e2042507c037199d282e01b8c38940b00dc85144f9806e13e24fbc03721b127ce01b90f2925300dc49449f1806e2cba4f7c0371e0127a601b90ea8aaf00dc2ab49e7806e2cea4ebc0371e710e0601b8380927300dc49c48c5806e23124eac0371bed047e01b811e939f00dc62749c1806e47a24dcc037139d246e01b89c0916300dc65848a9806e3a0a312c0370c49228e01b8c08914300dc502489f806e3272417c0371fe120b601b8d9a901700dc9094803806e3c5a3e3c03723e51f0e01b920e87a700dc1e947b1806e421a3cdc03721fd1db601b8f4a822700dc089470d806e42ba384c0372111011e01b80468e0b00dc41746ff806e20b237bc03710051b8e01b8fcc8d8f00dc7dd4685806e1b8a2dcc0371eed153e01b8f7a8a9b00dc342454b806e3d1a2a4c0371e05042601b81088a7f00dc38641f7806e07da287c7110d8d12ee01b80a101363b7c0528201077e03040fb90f320f2088c92144b3806e189492244b1806e47ec1ee44afa4421b9a250c62315d5127e0248259206911667988f2487fb15e42ba85ba861b3bd439e87f91e3507962ba85b8832f15e432841318d36301a01bc03702c200dc34d830d03ca0f3c0988037032e0ff42a487050cc2128c0b48a8f07ca284a186c1e5006e05a424f845907ca0c3224fc19707fa128c2a4854d0d3613820f2c49f0966079224fc4b3152507960f28a61064e2c9222cc1e514520c9c507430d83ca2c7c1938a5e83e7095c3d84131832e0ff422c849f094212ea01bc50f03ca2c2c01b8af106462a1a01bc50f03ca2c2c1868ad9032e0ff4543832714ae04340de81f315ea12bc01b813083e7143c58381f31572065c1fe81e516162a1c1938a57037a152c2a6830d15b21e6c57f8483096228e41578b6b0ed912c62878a87061a2b640f28b0b064e295c086819709620ff20f9c50f03ca2c2c543832714ae0c3456c83711f7a15e438281f321a20d345ab8afb032e0ff40de810d0e122b141d482ab14722c1c55e8a1d005e012412c90b9206d12c62539148861b12c4184850f061a2aa42a78a868963143c25883130a7e2bc4589854f832e0ff42528b6e8a7f12c429f850f06262c2c0cb83fd0dae2d6229fc4b1023a0bac0cb854f07f912c6175850f032e0ff429f84b114ae153e53689d48963065c1fe84b10a1e05845058b0a8a7f296c287816115e1143e0cb83fd0a92152c0f2850f0a7e2aa418c8a8b037a469a29fc1e50a1e0c7418a8b13032e0ff40de91aa83cb065c1fe84a503c9143e2878aa9063e291a287c31b063a29da286c32d043d139e2ce85ba8977152c2a689d50f36294c535443589ba0d820f6d06116a107963478fe8832f079437f81970dee142436f41e5832e22a428481e503da152c45290e113ed0a561758ff6832f22a42a582951152065c2a583a71145065e2a4819713250a56969888c83a321c42868868832f10d42a6854f032e0744458898f1316240c46a85ef041a0f444a18a991142341454941d1852a12ec28481ed0a96153c44690291ed610d414a85090a96143c45181e503da04b40e283a503a23f1c1ad90290e121bfc37b889f0b56095c2d8809b204e09dc36c85d70c8215f214ac4351016152c29f854f1236139c54787c313e62a745ab8f6b08fa2a9453e8a31052a245a3e1c54d0a961f1c51289b91635139e28486ff0dee152c3e141978a121bfc37b854b032e14fc4f4891b09ce1f0e55f8a970db21f0c7778a9d13ce291a273c54b032e07b428484e70a7e27a448d81e513ae)))) (q (q (ReplayFast.packedGroup 6 0x3c45c48d57201e0f946a84a0b846e41e477081f6918b0a7403180f301e209dc06086ed052e0efc5058b7d0b3a403c69e83e5118a34fa505c29d00c603cc078827701821bb414b83bf053e2e242ce900f1aa20f946ab88c592964a5493e805523ce1db47e44063853a1bb403e8281189e00b403180ac8bff00444dd406384ee2314627829d0dda01f414080c11fea490c16681f90bfe018c2dd48c5853a313c01686ed00fa09dc14082bf0582012450586ed04ee0b0414e8c4f005a01f414088c51802167412c8bcb1b37336413e48c5853a313c07782770dda01f401682c113760afc8c38f2106ba23126b0d0a72601313e14e82971b362e246b083e9189d366e14f8b7d1a860fa46cd4c3b83d207840e24b21836a06a40fb46ed852e2c843764bcd87a63d0c2994b0781e637da54dc2571fad1f3e14b8c6d053e318a028c07d00a242ea32acb2d18d10a7614e829784ee0a0414b828305360a6461d8da900fa1f3c0608b071fea0b3490a81f904c24c0485380638dfa00b407780630caa12441c447cf85360a5c1418da9053230ec13b828115361f3c85e8d7f179a0f941f48e711cee166c1ee8c15252a2cc4004906908aa3c142b2879a9b3300b40248a0b9416438a583cd9905360a5c1418da904ee0a6461d8281057e0efc6d880f3160e37de0198df6960f331473e831b061e38f471383370c460be417d837d160d37de51c8c9f14b536c66d882bf1ffd36c615f83bf009203bc3b68cc502d20c6c71e4a0b8402282a6ccc29b052e0a0414c8c3b050636a413b8a9b857e0efc0578a351536014603e86ff035a01443b64a9b998a39f418d830f1c7a2a6c7134d8184021f12683ce3f064e32a267fc10d15e12f2e06080ef1f7e26ec0bf8a9295130efc160859d15110bd617a857c95eb2bd473c4b119cde2f2c1f28e68951316dc1c2c6630a9d0a2613082cc850b2674266845684ef3604588838505020a741448285053e341c551922125aa46e403e82770ba616e45449017189e15dc2b985bd04b62e241f283e91aae36c46b04c9d9f5a32742584a8985120a7c5888385053a0a041428d07237215dc2b992d51546174c2dc85bd04b62e2403e82771b022a24627d00f1aa12a262bb83e507d2355c6278d6085132c4414e8d81070a0a045448d49051233fc91092d5237201f413b85770ae6174c2dc85bd04b62df46cc90171b3615dc1f283e91a7e350c6d8c3d90c22130c2a54d9996220e1414e82811a920a2467f91b90aee15cc96a8a890ba616e42de825b16fa01f413b8d811b32366e8078d3c9b3315dc1f283e91a7e350c627c611189e152a6c0cb11070a0a0414e8d99050a0a7c6838aa31b013666588829d070a0a045448d49051233fc6c0d2d5237215dc2b985d30b7216da6b4c035247532760bd910096430a1414f8d0691af13141ed42d185a2235a0b1c16302a222a2588c38505020a5c141829b053232746d48b111876488496a91b900fa15dc2b985d304ee16e42de85b704b6405c5e68b21201e1844735854b07ca39c426183d896430a5c14d8bcd053230ec5908e76993b0a6414d8283052e0e141408da9162230ec96a91b900fa15dc2b985d304ee16e42de85b704b62f342bb8b211cee403c3088e6b0a960f947388c4f89860f7c004923a96430fa43e7ce6b1de200d45798e7c88131e6c880438585022c843e79221070a32742048b7d1ad2313c12e900f1a7a360480b927d07ca34fa6c0cc9d164235a43e782812372174c2b9857725aa2a242a44c4f8f9e0a046b491b90ba64b5464e8b2115123602204c2810f9e48845908c9d1a820e146278d6925aa46e407891cd0aee350c91484091a7d35a614e8c9d870a0a043e7922116420a6c64e8d6914f24b548dc8bcd0aee15cc2e98d9904ba403c7358549202e49f41f28e709b330a048dc85d325aa29e46c0c9ef19b1327614d838505021f3c9108b21189e35a496a91b901e239d48e685771cee48a47388409881201b446b438585021f3c5908d81193a09746cc829d00fa09dc8dc8b7d104e0e146a1900f0c2234f42a583e51b3634fa1c2c3e907ce34f41c28d3e9b330a6c14c8c3b179a0a0403e82772372209c6cc8e77201e1844735854b07ca39c46cdc4c30add36661f483e71cd639c41c2c03500aa0e126c0c2810f9e35fc14e82810f9e35a46bfc02d247535a659090129a9702146584d33863e352a1c2d1b900fa15dc1c2827699f32a4c44f47cf96421bb43e78b21852e0a1414f8b211a0d33d6363823899e3054c666c8a9015932c60b28caf82a607da590ccaf05021fac03e8277237215dc5908297053e3334036825d19e200cc6584cf18fd60a041c280bf00a2081c3cd80b0870b005411c817f05de0e12666c2810fd601f491682810fd601f413b91b90aee0a7c14b8aa3164209746668ccf01523b7c0bd8fb914b641ca667c009006626fc11c4ccd85021fac03e829f052e2a8c0ef81e10dfe32c618b8c6c995f2c8414b829f11aa090c1278cf9093e2e2264ec28111912c865908297053e34e2628d07903ed313e59082490486093c678849f16f92c86697829b1c791b1635f86c51bcd2c7e58f8b2098731c74604cf5b0db12e3618d831f1a3d2dbe18d8d1696d7019410090790389259e1aa896696b3347c7678e149087210c420436789d20d9c7034b57981a35a468d4b3b83c6) (ReplayFast.packedGroup 6 0x49e473b47d39e023cf2141c051201e1f4c14143918722236a3e9c09b037e06e405086af0f723b7c54c428382e6237c140808d00a20e3c88090351f2210b4307861101e2112c94c87d309ba340c344929f05062dd435a824f10f2146415888d28fa705cc1409101206a3e4407888df0892112c94c82d101d610b4103928d19b21c648dc828316ea093c3eb855b0fca1f4c74f8fef0066327c5498ed69d3f04cc09f8e9f11b53e460b988df05023e4439184df0c262a7494c92d51f2f0b442178f7c9f2305cc46f828104c2336430991b90de60a0c726c8291dad35b688f92fe8a8b161c2c585451ad936662c686cd137131e62c688a30c990b5603f842a82e70b5482580bf02e6030c0368ef11f5a319e2f38f0682e70b5482580c102e60a0482e835f14de267e953828685ab267c12b828106be0984813817305a928e68078a2a936f01ec16f499f80da01444cf825d04221d640dc8033040e0a044dac14f1e71267e0b9806d00a22a5c8e9901b1ffe04fc807899f04ba08944da84df1b3211324dac05105020ea454b89c304c216dc812858d06e22686633893507ca465a4cfd01b03e201b410389bf1f92224e12e888f8b3a227a0b9c20700da014414085b50b5609840b9904b01f2271491b8f03018202f4308840d06b60a1c798827b0aae14fc2bd83710cea22260b086e380da12fc268811b1ee600e4891440d80da03e42258611040e45442d5904b166202f405f8f03138a16c42da905d20e6439c27089cf07660ea412e895118f21b8a0b9c08d050216d4130806d040e45442d885ab00a23f8444483bf0182407c25d8ff51b5e30547ff911504ae088c216900f0c2228e477d8fc903b6406c3e281331ed2228c31287b1096a141c284838f03fa05cc4d090cd136d07f644790cd112505ce0fe869f0aaa07540b987e1133e10344da4889850216d41308fe1011a01b410391510b6216ac028838f1f2210b4807861101d6333c1ad8161145627a40b681a707660ea44a8854b06ee061c7b585d70afa39344518f370a12222467cc69f110d333e12e8211199e1d649458cf89f230a042da826100da081c8a885b10b56014430990f90dda3ffc856877f0cfa1c7c4548f7706b605841d983ab037e02848918f910af646e481f4f91850201441d582610afa193497b8f7b86e23cfc51e85d69eef467c54b4f698afa19d437b83b18a960ec27b2c57d0cea1bdc2a583aa995712246554e4f8066327a681ca791a0518b688a807d0c5a27ba6ccc3bf1f3a180488a89ee9a07445496a89ee921329bc8dc454b877614fc2a58d988537242414d928298f33934339823904ea407a623c6fb1a05179e5e483e518f22f241f285e70536311a5e1ce4917860f947274c6581d203bc0169121013631927acc15319620ddc2ab4c5596ae0a6c14c8c549e97044c23c4f318ba63cc2681c5d71a7d253e35b894e8507340c6d382831a71340e14d8d029e8f39c44164f39915202c2798c37904f13c5e31284749e0b059c0b081c2939318d44e44f0383c607d407b4f018e3e0eca767ca1d07bd3a6e45186510ae219d273cd11506ee39e2741ce771152062263cc29918f139f610181c29cf31b1c44f4b9987521cac17d8c0496eb2e6414d8b749a8b1b3c6a24e7781e603ac0fb4e759a7e14fa738c6fb06ea0d2a737c3bf05920b2c0268dfa9cd7013411b45ff801e17fa734cd3b1a420c4c6304e67943a0f6a71fc53d0a72125474a42dd85ba235265ac1a701421e6a5e3cd39178e32d2714c28107660142713c71d105938762fb83bf0e46198c29f4dfb8d8e08da6fbc33f0a7d36c624580dc9b5303742478ea09b331ac42be45ff801217fa5d0cba10cde15f24b3c967139135a62bd827c9acb189425a4d619d264bba629c485091e314a6abc6251aa3044c23a4bf597e62fec2418bf49a8b1b5429f4d419a82122c2468e4a9a83391c2478e6287bb167c1ee4d3f8ce219b42be4d3d877e09cc1bb8c659dbe07da627c5d10a7d310e26d84569793310c9564bc7861e38725c4c57b0ce90a869848be9054231b2588c1130969231648d81f70f9f0ddc1d447af96221ebc5e483e3178d1ebe1f383e91ccd041e01e81068f370efc76f8a728e13254436f46ed83c607d407e42e18102033a16fc14f02b607da14fc85305c2265214ec5a518c90a5e95c885285130a0416f87ae850b14e429e8e93252109de108875903ee3b8444f40638e3a1b6a028c281052e0a74376807d00c60a1414f8051245e2df2028c28104ee0a5c14e86ed00c623140288285053e35a469e90bd07ca34fc60a859b07b2115459884d305110a16140829d00c61bb403e829724620a0413b8297053a1bb403e8063118a35a40288d51217a0f946ab8c150b363eb422a8b31252a002483485650f3602a2028c281053a018c37688c51ad201f414b8277077e0afc16080510f9e0a146a48d3d005216746cc8b7d07ca34fc8c092951f6e49f46a28d41080e12147c787991dea2e0c6a38b21015d0a161408277077e0a7446286ed057e01443e782c100c635a403e8297053e35442ce8d9917120f946ab91810ade35942618485050a184429f80af0ba6476c0bd870906fe15f42c68d66918b0a74031828104ee030446282cd03f209847fa80f11ac1231614e806301e209dc14b88c51a0a313c14f8b7d1a7e403c1f28d3c989f)) (q (ReplayFast.packedGroup 6 0x3274340479380da16ac2d8825d0caa1e4c4424889a4fa1502442d01104221d6402887eb840e2a923c9c06d0caa403c12e844924fa014414b86818d02014427582a50edb2ddc68983e51a211a066ed8ba307ca376232ac297068915860288ab3051629fa206c39b073a22720cfc051033e1034151829119f510360288c12868b01443f58d0f183e0a9c6f242978b6a01b432a8fff081a1bb4103877f115243e485682970b5616c48a8834505020f7437a8f7706b60ecc1d581bf014215847bd8a8a8cab0a5c2d5820700da10341a2901f050203ac66791b50766069c4f4429780da103438f83dd0e3e16ac2d8806d040e45442068345203e0a04075860f201e333c1ad865503d607740d391010e560ea414b8fad173a253c7b585d70afa228c4d04655850219540df81b90d5e27a232ac3a917320eec3d88c048bcf0f9456543dd85021dfc85686ed15722aa487c8051153a0f742a0442180a21082274c0511b1d10361a2828c872300a462e4345868a3fd412b83451fea103412c9115044608940608daf0bee19941df82810b62081c25d8fff0eda404468286112036076c29f813f10f23da47fd8390881b41b41a2c2812442405c0368207081a29e496a91b9228e15dc2b9857b06ee0dc4258834506b613a4309871f02c2427455489a089d3081c07586110f8a3d921a2c06d06891036103806d05023cc4781904b138a4a9c2ab8bdd0aee15cc2bd8371209601b407c9237138a3c0c140840d0c220d6c29f88891ec9121e2c28792868b451c1b8837714f216ac2d8825d068a1bcc38f861107661dfc101834b111d0d168b392d5228e0ddc309854b01e639dc1a28e78885f1954596831d19c50ec669f834a85bb34fc82342a192ea40bc66542998eaa0fa43aa83e71d0233242438e7e82e7057c14c405182e6014416e4289851205ac81082cc853f07bc77f82cc8537021493c428981922a5c016806e850f34fc1a7405180a205cc14f41439f9226fc447405182e60a04144805104b2455478690bd018a050c3928f3d245e2f24897815f18aa0a84245826189b626320a1c28900a2096485e814302e60a1a0a1c2811e3a05cc6bf405185120efc2da80510502050c3928f3d088a30541d882571e1a49ec78e80c519c20d6c1308c6705363dca130c28104c214fc0b98051201e46f451a84db09aa2bc474d89a08763050c217828902861c9479e8445182a0efc14085b504c216ac0b98051241a403c8de825d0442135454b8faf222a14fc33a88a307231ec44d041f98e323f7488b4143851205cc0a181f904ae42f4143c44f050d0a6e25184a920520ec2143c17310ca13a20fcc14305120a1c54b8daf03f10a1e14483bf00a20a040a7815b050e097411182bf118907e60a182810b6a09847838fc900a207e414d86110722128c2549029052e0ec21c8c1431ee607e214dc88502e613a406d868083f30a2414085b504c22a5c1668f07077e16ac0288bc918ce0fa494a856f09d23ee41c88611052d050e14485b50b6216ac0b981f904ae42f422780511e3a445485e8f0d16620a0413086130de61c7c1d5827506e215f40a185e7006a2bcc98d4143a17a0a0413084e10286432401a85e683f30a24140805102e616d4130920d237a16ac12e8a9704423ebc8078051222a0a040b98261241a46f41df81f9036606fc7dc81db252a0a6c30888790a7d0a6e0b990f7053521e626886750faf228c6b245e782e60a6e432829a885f0a042da82610e4a184c222825d24fa319c1e8c4db1ee50ec679b83b287232f242f383e909862894274429982c2097214bc5b10b561bec4a883b0851305cc14b41f9850202bc0b9c1f902e60a220fcc2991fea167480f80c1077e07e40b98391180241244948fbe87230a647fa859d203e03041df81f902e6014414082072092309c66c806714e634f4168c08504f90a660fc817300a20a043eb8723153a081c26f929905a210bc43c860f050e3cc4458915501da00c426b839107a2057c7ac8a2b05322a42458cf0313dd21e60fc84e88faf07e40b98051050209841038cd9167e1f5c308887901da0a1c798827906ee0eec29f87c30f8a2a4c33a4879840e07e4140899f01ed1f5e0fc8281133e3402345cedf1ced15862be903f224507f6125824519ed07e610381f9050205cc02881fd11be1a6c1df8261151a158481291db0b3a3bfc88a837706e200da0fec20703f205cc028828103fa0efc060901f0bee22c403e87d706ee366a0fec173050207e402881fd0e46137c3458a9d25320b4421788790d6a451c46d83a890f30a0430792d51ef907f610381f906a20a040b9808d00a209849468fe1253221e438f8613153a403c07582d119b22cfc8dc88db220205840aa8fad206a28ac73b83a906c21de41e98ae5202a195c2c68fdb03f921e60b9828104c23f8494c820703f20144714809b034e028476f887911b705cc04d80a11dbe01440d381b9037e081c80786af1cee479c7cb487994f246e48a383711cee15dc1b086131832419a3ebc3bf204a44542dc462d848a31d2141cfe7223507e614180c1077e05cc14080510c5a080c04d81a701421f5c1668ff503f11f5e2ce8a5b141518b614180c1077e05cc14080510fae16fc0fc82cd0c5a40920fcc1f926011f5e1df901f1fea17dc88a807d0b3a440411b87d30c2214fc416834519b2) (q (ReplayFast.packedGroup 6 0xffe0b685b1011a1c7c4a886d90a120ffc67c85d715f9226e5cd888780822a92404c7590436202456f858b041e3bdc3af8a17142a1dec15c82e68dc72e1c142820702d20d7c0b08155101a3c0c91b8a41209602f4103871f056a0abc1d190b70f1209fc507853f0dc62272194d153001e0ca2142c9cf170e226c14280eb085a096c103915102aa05841af8a41014a0d44156838913d226cc7da869f06fa359c32784d111b6221a4d9c9cf170e226c14280eb148205841c489e9055a10b412d820722a205541af80a3014a15441a88257201e18443078b971fea2e6463c91850f46174c268879f097e2e3c4d989b08713023451c428584b6081c8a8815502c20d7c52080a3013a02942a890ad0dda43e42d88d6d0b5629cc1568efb050a2ccc5d082f584e20bd41c44ba18aa2461484e931923c10a162d58284919f1c2c46749cf91360ad452049b391224b6c4d94985978a261246dc39f11b522762bd85d30fe214fa44dcba1170e273c520825b0556407c052838f0aa20d44103815522a246d41d6869f215a2cd487c8b17071a3cfc26593190f451a7e046842d1cee05b40c388a50d3e2274954889a96233a9400a85391621273e5c38a410b5616c412b825b1fea03e47819237138a401c21684490c220abc103904902c212c405e87a3139e42dc2be853f04e2283c3714bc98a2e26625d0c35f170d2e764ad86911b192cce28488a5166622b25cbc8a5172e22b25ccc53d0a722e5e2688ea51e5a494a5cac08504fd07f60fe8bad1aee090468d4b8f9d4236a474580dc915b15444564b878d360d823d1c95d1286263c3d1898a96f73b8c25e8056915b1ce428b851911592dd64a8853e965b08847fa4b1f9fca14fa58bcfad249e4102583c3e71c812bfe07a80ed03ed2bf65d0853e95eb256c2dc4ae5823a2c7a43ec87d122508d6613820714b629cc11a4ad38f5a34345bd824519dd1b261088759040e42b43644acba50608f41258b949587188408d4ab99c9e0b7a3d6c7ad162e092c1248b8e9567494c8734a85958608f45424aa99a6208f46be4a9186ea0be245bcaff15fa22da546ca5b04692a2e8f58e7683fb07f45cb823d170d2a1e57a8d4294cb0dd44e04a4181f6240a519c3b3150e0eaa277c4ef0a65286e451914a9423256c3478d8c94171ab46c649ed8dfa1b7a4dec17f223d269e8df83b292eb1d644ba8247848e08fc508499f87ce3532472c3bb11c925d63ac8a1b04822a124b6d1251f9e253a363c7590d8d24a6900892892a7167c76749298b4e446c1ec48e58a3a32c21d7c6b7075d237e7528e5291b7269c4b689bd2272254a453c21913da277c28988a68c97228c32548d780522fa21d7c5050a0e125423a408b811641e40c183ae906717dc419419d9b9237346e98db91ba2067468648cf8922005408992029197198c35a48b79a2e35d411f8dce910b0eec0fb47d3903e2e92285d0710db50f76019880a86d7142c45b428f9b3e34bc1478e3c852f02143e2422d8ae215e432540fb845a03ec14b872306d61f4c2fa884907b91f4e14b822d14810dae1b582970e4603ec11683dc86d70a5c391828101f608b402891550c26300496a836b15f60f8c21046a380a21a8a364ca7318310ffe03f84f507fd0a2e6d3828b1c790a5e14b822d0fa6221436448c59b5a353c1478e868d93014457d86c907ce0fa41b58263084122160b488848843014421048858fa6221411690f9119623143e148cb8fa60a5c1168afb00a229944628f1124520dac1f18420918b0a5c274901f093e1bcc72647d3852e336414080fb045a01f48dc91db0bee3fd42ce8fe70b1e231491e87d300a2232c46783e91bb234441528df2919f01445bb8baf054a2e8a465c0511a2e377c1528e06918b00b45e548b18ba609e23f5c5d30a7d0a8e1518c3684070a941538c2e81f708b414092df051a0d1407d87231802184c1038daa81f70a041168345051a0a5c3f58f3d01821c7c07d820307651fae66c92a71a0108b611687eb077a112402882810b5222c414680f101e6403c462833491631fac11687230c1e20b42d785a9077a174c2be87b11fed1fae3f5828101e603c4116844900a2403c2d488b1066a2214462c8c509d522c6140822d0fd6183c45848c59f5a4a4c25848b18d121c8c53c86b513de174c8ed47eb851a0a5c11685a905020d1445884fb0fd522c66708cad1e611fae30789ee8dcb233c47688e5119644e44744681943a235c0fb44fb80a228cc56982a714fd102609e83bd0ce629a44e7853f022e079c26884cb09f611da116c7eb0d02112414b822d08111a2e04d80a1034e1a2a204c051066a403c07580f305021024549928b00123eb4275440986c23b5c274422d852e3364307861101d603cc1408a792372476c7fa8b07081208b454989bf053a0e0c3cf44098b3a302c2f08408884310846f946c980a21b92275c05106d613ac21083e50d9122160288ab315a60a3c53f47f18b3219d23f5c29719b20a3434082810fe11a0607a80ed01e20d14146868107760ddc657468181e20a341a280f501da0a5c1408cd9053609e41df8c2b204207da1cbc977072e266232acc87064e379a14bc5b10caa40443408281052e014419a806d0caa16ac53c87ea8f272ddc1f48d108d030a043c982571fea0a5c02883352442405c32a914714f216ac03680f3201e) (ReplayFast.packedGroup 6 0xbcc52080fb0c0a407c7fa826b13763f9c08b81090afe1634534816909c211ec58886bb06b224d45e385690ff61e845a88f93174d0d6646a8359132d19f617992df01de2cd40ee83bd069e167490e823485e703bc1de8a410cfa0bcc3cd80a3013a03ac07880f31dc20d747f784dd14a51e6e179867d01de19a41de879a90130abc732827e8f371c8c2d48a410c1e16bc29f87b10afa174c15742f3948203bc33e87230c2616bc7f282f30a5919f633e81dd01de2904307861119b204f41de879b1cca39dc1b9837d05591e6e09e83bd1516081c157879b20922034468479b81da2bfc3e880852242212a3c4c4811b623a3233ec1dd148214b400680ef00220ef409e8207022a479c00982ef0f361e240528b35206a0d341a8811921f233647aa85070cf91e265208cd920751b968bb82ac8dc72f041258d348cfb264c4bb8997111a475c4c845e194821e2415745479392272a0eec06d040e4544077835b027a05ac52081dd014a151c26e897f1fed151e04e835b00da081c09e816b0a8e089c82790e709c2043478f454786b601b4103813d02d6213c2eb41dd8b6a03bc103806d01ee02f41ad813d02d602fc87380f922a22cb41de84e11e3e213c33989d124fa198475f8fc10d6e401c51241818cfe265a087d1a30eb103be0c080ef050a29042d58547014a0274051820700da45448cd8edf03ba1e6c08780eb1cee09dc3838ee90bae13442658ea900223eb22ebc4e11e5a2aca087ca41050a03bc036919b040e16ac0c0852d0dda19f40878127166a19822a3c0ef050a081c036880d246e3c0c44942479d1e3a5c1f28be4830316d4077c2471dae1b9452080ef0a8e16bc051809d014a1a24347871f153a0a144ad86d909ba1ee437185351d524b2c0c08fe48a8f03bc34485af0b521b948038f030a9d091e0778285148203ec30280d1048e0234052809d0146151c2f08fab201e336444c82071dbe1ee4508860f01d620242de859914860f4c08491850bad20260758a41201e028c04e80a5011a1c7c07d860501a216345698815230a458c40489f11cee04247974a11840e290438f8a9d166a14b458b8ee9024e198244cc547048e03bc2f0900f1f561c7c54e828501e228522f0ca41014a1c7c1df901f213e3ed47fa82ab01e6302c2ce85e11fce00442c6894d1d05151e07785a90b5e151c1df85f714720e122a3ca4101de091c05185a90b5e0274052871f153a0a147d5868f0d12151c26b83d91dbe1ee437192531d7a3ba490146e394822e6c80785af0b52023438f80fb0c0a034456f8a110556175a2a3c0ef0d1e091c2d786e2848f091c91b8f03138a29cc5934297874609fa123ca4101de1c7c54e86bb050a03ec30280d1230e45547fa82470c1e03d4076889919b20a5c1e98547196226ce5ca82ae8a8f2c1410d8a37004a160c2b485470ff62adc39e917922162be244cc71f14222aa4157429799b22cfc38385990cea16f42c682af102a0a5c13f4247a2aa28b2077c0ef1fea302c008859d1366290480f82ab1f6a17dc1df8247050a226430885bd13ce233e2c68eb6913303bc7fa859d0bc2461c364438b9a5e371c1258bba81df03bc1238ed681df03bc46a42f585ea0e2a077cfab048e29044d980a3050a2b4c54280ef01e203a48aa8cd91266493c2cd915b098a012c80b88df03ed0ffe08a81f6848f29044d980a50e4616a42d78247077e17dc7fa8a390c26302c2f083ff1c39091e4d98a410b5e16a439180a5050a233c575860f048e1a245cb854b1132137456f88ed0a7a22b45874b978d12091c4d98aeb0c1e233c3918a41201e16bc2d4808d050a03ec30280d10556202456fc53f01d603cc52080a3013a02945cb424793662bac07580f30c1e233c56f8723148216bc2d480a3013a029414282470d1227bc5cbc54b1d263b7c3dc81091d05091e123875895d7233c3918a410b5e0a14309868f1ffe2a5c296810d262d2b7e4678fab15d5233e3478a411366027439180f10c2603a407785af0146018446749b39366290456f8ed7164e3ed48848658964f3eac5934b33932e18d44cc4b2793662bae1428ad311a92b7e4d989c51e0648dc5398a41056a26cc8038f0301f2184452086890d6a27bc1d68f79017a42dc1574a39948209b480f49b394820ad451c8ed70dcb0a148c38ff50e462a7437289b3230e3fd421684d70f4508fe3ac823f048629fa3c4d2df0f12184a51cd155050a290415791871fea28b422486110c1e03d40768aa911aa336459f82af150a352c51c827f0b3219d459287c495532aa4372c4d70dc92aa63448a39150b2a143ac4a398a7e352c85b4a2d850a461c85f8a15a49e273e46a8933916e23841f1893293674c6445b48e195523722468c0bd04fd233647088cd11a2074c47148db875a0ab2142c285089644ac1058fe11ece1c2c2f9869b02d20d848288aa4913b19f430791511e5a130c512867c86f71844307837b0f3d0a16142899291371b844a685348dc72904051809d040e018407880e9119e2e6a2ebcb2710110ffe5758e76850b29042a88b87050a1c7c54e86e3014a02741af85ab0b62095c7fa83ff055a25446c686df094a14d48a5857b145a09fa1ffc6e314820a145c3816104b6081c1af81550712095c7fa900f0b56029438f8a9d071e0aac44d842d0c1e39dc1ff86cd14da228c29f88792295)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f25a8c8a901552d1e3128470965b228c756487d8bee21f2593cb27063a0c1c5bc4b2797720c0c5c5424f8492093c5c24b1b8bee43224b8c9711e590f861f0820e962f174c35c46658cca2a32263c4c71aa12c460dd80ae961b0ffc17d4ac39586386a582d0a908552bfe077844e8dff00cc03e8a791dbe1bfa57cc59b1d9d2a961a28a1507512a4675c8a91154a379a569cd17175209346e747ada3a22b4c3d68b7295d73e646198dce95d31f0c2be434d9a7e0d3256fc60115bd2b9607780ae95bf03341674ac98b3a3e2a545c53f0b3e19d21a4cd3f06910a8e5d78b77054e2d1a149c293054a33f2145c28b1a71080e1018a8b054634e2101ca8b04062b22565c3231c712b0e72e83111a692ade52d90348c1340d40088b0c8bb301442ec860895670c1c6854aa99a0e34ba552c31d1a1d2a761ff82fc95233ae46e34a8b985e34bc1538e3c950b14e47a584b486d726bc28b836a94e735544cc4a4194820f7a535ce25061e32fa455c32311550dce429843913150ce619c837303ed299e6b38a6a873f26641cf888c94833e1c2cf484983ce212251cc1b7035607da2fcc4251caa17e48ee4a378d9a1f0a517c1b3034e07da4e4c703188d1e262b89002891b272462e43ff82220ffa06ecb8f01ba12343c44a2d991211f464849cb9916272c6fe49f19d92188c442c1150222221417c450793e2141a512c5cd080528461908a10942b0a341b8834494230c3c6dd48ef9a1a32141878db88b9b1734627443b91de10ec4764a07940e208a44cc2811131281e27680ba80430084014802517d527c65c68c5d063a325a4e7c30f1b7d272e1938d1293930c9468f497f96de323a499c74922b617f48e645e593ae179438246558caa343a494c6430a9d246e73282fc91d7323c1938e0891d32b9491948d180562342473c3bd1ce9227684a889c87db0fb487b42a185423a1423f8e8891b735c414648d79f3a3e9441c45bb8aee15cc2dd48d3804a235a468c023004e2fca467c91f1d82247244ecd951daa45da44cd221051907962bc81e4910f3e6c166402198420084644487da1d242e2425cd110e670c9c6fa40778fbe1ccc03b484983be070235ac7230d6920367688b589017014458d47ff827a4c823fdc20112351036206887c8f6f026c65a44bb80da12ea3dac717224d1dce2b990048e9710c43ff433580a20cd2174c05105d10b9e02882e685cb0144172423f847e2a12315c62b15211b262fc8a668d8f0efc539469f8872407233ec051145d199610886c68bc3080450345d78876433a2a3c2a715d10e561ca87728a0f321468683271bad1246028890285af0b5c46a444b86420c8c65b4449819e07da21bcd111be60a9c610442f80a2317464a82a717d50bd60bf82f4871b277c4e9843710cd0dee6448d11061e36f2179cdf51a220c9c644420b885e44ca0eec00b0f6903d63118ac281df0bcc077844b01ea2e6c2cb870b22563d9c332820b03ba16d444341dd81de112c52080f50e4a2a7410582f301fa02fc7d6877f1736165c385912b0a422cd487c8f670a5614bc3328a21183220546c6838f09be135459f847106f605841a681dc86f73064552837b11e2239c474887b11d61d2c469437b95960a644c642f380da2904077844b01ea2e6c38582f30146082c895852f0a5603a44058725153a2124332849f0b2e2cd47b38521144205a441484df09aa2cfc76b847112661edc46c42f381de112c52080f50cca082c3928e5b0bc103d607784df01de112c07a90ad21f20bcc7f090070cca477c1c68a41014a236a179c0ef225629047f080f5200e0294105844b01fa17c482a90f9215a02fc82781190a0e471a142cdcb1b920f8c6e740f581de112c1058725153a2c5c8aa8665093e29047f080f5050a03a4052870b2256054c26d87d10a750a16077844b166a4b7c1a7806d01de112c14281dd9dae273a07ac0ef1fc2082c52080f5013a03a40518061092103d60778fe10be2199452091d5017a2022077c0ef05e63fdc52085470e3e0dec07a80ef027a1b240788449014a0bcc0ee900f01f6163436d86e1129a1bec29a84a7069e49f44d0454786f603d407783bd027a1b2473b80f101d6081c520809d0146029417981dd0c1e403c07d85710b1a175c0b0867d0f362274339833f0a8d19f61568b3f19b20e0c35c867d21d23a922ebc13d119e03ea1bdc0ef03ba0bcc364813d01f6163407a900f14820dec1d182ab203e03c422480a30bae058434f90151252268234fc0f501de0ef409e8e77040e290405281dd206a0cfc008879b0d563a0a2ebc0f101d6081c09e83bd1fde411c52984a71fa90dee07781dd05e61b2409e80fb0b1a03d48078a410556407c1de8e7701e203ac2248207013a028c052837b202a175c494854789c2015c588437b8d92290407a80ef077a04f473b8449014a0bcc0ee927d0a8e0cfc1bd83ac8a8f04f407d858d201e0e3c1de80f1075a0d6434f854707991b26077813d05e6077459a9047069e16740b486c88f37183c308879e8cfb33645ca82ac85073b841a54235a0e6428207ac2f303ba03bc1de80f501f248dc4e2844901f615c42c6858f046a081c7f184b102c2268207dc2830b7903d60ee80ef148219f407680f519b22a4c07d82af164a2e5207dc1dd0cfa03bc07a80ed1526448422483bd00c2019c927860f22aa) (ReplayFast.packedGroup 6 0x450c0778a6f126e100c650804111d135de07785be9ad74ba44974d43958a46b269dc06d172134a66648b9980da2e6256fc56f059e2b7c75a4cc989b6081c440c0ef110203e2602c12d0956128c8ff49bda2aa403c10389bd138a12ae255816a8d6744947d2827d0d6613fa4dec9bd02d2403c07c4b9981de2e4626e85be937b403c26d816913792dfe73291a1101126f610380ef11034af407b45f9a3ce030c2fc8b9908552116440884491171d54694888b1a85060e0c189bc903f09c415647d38a962f0219ecee1067a0d3a12ac7d3103e2dfc11e8b9082833f3c23a814104a92b1e05781b5199915862b08ac697ef0c246414bc9844242f25a2cb5b168a2ec2578cbf709692b4e4c68bc9132528466438a111a1d24be6648af0925b02bc0198c049203122423e8e0e91f73ebc73582c88dc723ec496892f03a62402127cad3049e1b8a4ebc51b10e1198e838866313ad331e68b8ddf0642323a626ce591c8611f472b42f580260bd413f41d183a221aa5d6cc4d1aee2eb2619c1250d092fbe70584831c25112e15f82e08633331c2258319062a35aa21bc051086d232e2d788ca8287127c0a1499f933e4a0a5bdd0f5064922d63478c328bb73bec2ed48838de222d23a3c8830a121d1a532c5cf1a7521e63798878880b1634202408b801e022a529c00916f528a63798e9a806f0eec01b48cb8e46232a49bc6d31b31050e5588142926300cc52949278b1a28a203fc07f241522d637e8a648a171c7428543af830e0eba441c3c11b511d1e1e08db086d71d1c1b588b4908f02440704845926e24c428a8882889311242ba8fb288730c9476c8eb6832701440c98dde8523211c8f888450872249a0c9cc230522365a0c8cc2f032606445f74d7da0f2071a6bcc1c502ee05f423c4c2f995238ec0c78c2e9aef036c06c8b4e9aeb3b0c7254d7196aa3b5446b4d6d946a02bc84b82fe98e331c46bc4d4785f60be408a8fa89a770b0c9534d3386b626fa630ca67064a0d6c17d4b4b9f7a3b6409e89f295530884427436586ca377a342c2110eb21a12225cd47063a39ea192c3251696112c6998c6288970c6418b8c6e864b2aa42258d3b064a3182565cacb22620c6418e8d42959744c45658d349a6f07fc9594cc79a6e38ea5a9c453169b3acc1054b4b86360c5418e8cc684572d2c5a6848316a5015e115805690d313944344d6786e626524bec97d1119109677c84250bfa0f7a5a2c32716ed2d0e5a28b43064e2d4a118cedb107208c243ac779038521ce43a843110e531c6638832719d92eb65d680d7184911263b7817d089135960d781a3008d2a7e2b18726948b2a7c0c78a44942f42f450b4d6386760dd429f4d559a96323c70184851bd9353668d8a231be1352e6f68a231a2d33261dd82f6942f33248c745e78436179c50b49c79bfa271c5d84d3fa3ce399a69ec82522d134be12b84e6979f39b473983e5179d20967ce88249387270c06480cd07b52096412927d0ae23baa5dbcbd506222eda683cd1f1af209045d84d05899a432a681d25105f12e16122823d17093286075910494d741bc8bb475594d60c841848ca08c5b02ec31687549a033fe41634b6d96da324a67ec8250b4d31367028c4d01aa2f6a67cc55d01b90b367b782cc97ef3cfc4744b6d96da03545fb4cf78eaa03543a84cef9bde37d423f8df0999f42f4813845099933bec7914b559f3a365441c498992ca12044c44029803e00a45aa4cb5844a0b041c24caf813e029c00a4ae386162844685489192f20e4c448499b81aa3042224cfb30ede15e4571433d94b60cf422448259f3a49f4412899b058d32b60f481e10381327e7fc82ca98d3448c8244985877608ca445c30b18d108ce4c2888a8463169c1188233009a10aa64ec0c7240d32460268428991722341c9897692b325641b04b99a3ba2e62476cb1511da254c278811e836306c40d281f689ef1aac27b4c758c4a3eca633c20118cd22e60be8500916b22e428888b498cf07247d38fbc950f0be49748a0e910b221417d48ab950e22ac6b1832518d1314e1088759036a06a452d8bf48ba317447aa4c45a0e63ee2602c1ad19992fd60da81a9140927e60d18fc889f713ec45e49b1980a26824aacf1701b91d463a88bf486ab25841aa89b08ea3314c3a88c4491db07a40fa8952907720ec21e88ec915b22b44aa89f898ab01e42154c4f83ee3c5c0418a3c974f09745d34c4789a21fc2619c4ad2295306685e8c149827020416f44b1882e12c251bca37144130168b2914297e746e419a4be59eb61b6a5ebc4c308552f2e0408014978f1c7c3844b819a7e20a251fc081147d1fce3f98902933f2e044cf8b7e97030f8c1f48b80978b22a485d4bc1821a270252cc3d907b615dc52c4baf89121afc1474ba78f5a23525d0c9511e6d13e625f84f896cb0f8c5b24b2d894a2cb25ccc41303ed2e5e366854c962f0dfc58b4b959daa14ca43dc87b012220ea5c7c7230d6a270229bc4a70a6d2e366f38de50d7e378a0e6c5cd1e9d051e0a381cc97170f8c5eb47d7899e1f5c86542d580f20b52147c28f1f1d2de6572828c913b022444e41cd819607323f5ca790fd6476a5b9c0250b252dbe2e4859291c7020c201439d873a238a4afc6ad0751176e87d863b12bd0e5e253853c85270e5c91c428f8f3a176a145c28b05260a3a5acc6410c92)) (q (ReplayFast.packedGroup 6 0x7a47d08a6f229614b482a811b1a060be4282855f0a7615fe1d18ab48a0b0584089806d01de00ec7d0914b01f241ac3bf446b933e15145118674828f03dc089810f0076138403481470a6a141423591228a0b00ec0a38535021e02fc0618fad09c207a4077866110ae19bc50f9054828f043c061811301de1d7401d835b02c2051c79f8fa1229647ba0a3c06d01ee043c06080bf01863eb408980ef0eba00ec270835b017a07d40f4828101a228f433088570de61bec33788a719ea16dc5ed8d5f1b1215fc77b411382c2043c06180c1017a07bc0f480f701d6044c26a855d06b601b401d80ef1ee600e463482b5055e2dfc85b8efb023614147d084708227043c061872a821f03dc03690490146027408991910076081c08783dc822701b482480ef00763ffc835820702c20d7c1ad8fa1229622143db803b01ee01b48248fff20d603bc1af8fa12296081c051809d1dbe02340b08a2b1cee095c270844d028e413c75281130a6a1dfe06e898c886324ac218892481ef03dc0af816900da03bc2df868f0eab1244283472b81de113221ccb031e3d03de10380f70e5610e407e86ed0efe1a6c3aa443988721fac01d80f720d603ac39584d701de1a3c1fe88c514a200ec1038ab11fde26fc6a8813b18161eb424880bb117d231601d80f714a21cac21c80ef0b761fac01d80f720d6137c26b820715623fbc4df8fc90276113457c8c0b217a46e427544398e5616b434a86890fd603dc26f84d7040e097410887590f9e15bc10380ef0872113430080e71e86235a3f5c69b0e551d5654b80331e711cae07785bf01ee00ec103872b0eaa03f45288a968f9f00cc4da475581de1cac12e859d0b6e163410887591f4203dc075803b20d6081c1ee8fef1a664a5444289a08e5703dc0b0835b0eaa081c07e90ad1eae00ec0778fa114de452c953872b05f6269c63047b789aa111c79689a08eab03dc075820706b603bc7d088850076452c0b0890300a223a239acde11bc637648ca8ddc81ef081c07b80c11e0603bc39392a714ca15dc2b985d30a911c9e14689028dc71b8406e86e287071e7c1c187ea8ceb23146a78bd11dee360a2a2c5451d21189e514853e8bf335ac17d45a390624c0227ec9d313c2276c3a589e2887308443ac89bf1f92227a206c6d912be1b821c3c68f0b7d0df627e8402832f15c40cb41279b462e5a08bc08506fa35a454e40e793862d5201dcb99007502c605281bf145e28cc37c87010db100ee01d8cc90136028409687b909ba03bc2df8155137a3324046803b025a28ac26e84db040e134407780b1022e03f485680c301cd045e0778fa1013602840758e77164205dc6bc8a431e1612d2073c0e70eba129445540b180760d6c0aa89bd199202340968a2b09b6081c26881a70f6e479c077875d0f4500ee0778d3b01de2e4401d813d040e34a41de88a906b6406c873822704b900ee0778d3b1a5202c404e803b0146049c3dc84ad09ba03bc08b4127886a03bc4de80b102c2136c2688d29013a00ec0518edf040e049c07e86ed215a030c69f875d0f5e267c1908b69199605fe1f28cd4825f1be4859412789b634a405880ef089a03ac4de816109ba027401d80a31dbe023410382ad145607dc4a58a6f1f4242f48c2817f148616dc2c68c60816302c401d80ef095a058426e81179f4210e2058c4dd1aee26f4694808d1456137426d84d10076081c0588fc915f22a5c10380ef04ba3ffc0a18fa1089a2c346b840b1937a34a426e84db09a200ec1038155011a28ac077894b1f4202c4806840d022e42b469f87ae822f03ac5868a66816303bc7d08a6f011a28ac05880fd1eae42b406191b91a7e351c4cf875d0ea902c60778fa101d62c340589243228e0cd4486890f11ee24440e788fc81631ab407783870f9e113201dc11702be137407785bf022e12b426e8d29025e02c42688127137a03bc11d825d0b3a16dc827856f0afe15d401d8ed903020a040689263079a0c444848e1907ca2eca097c117024e04bc8918d2907520eec55c4117822e02c4694809d01462e643dc4183a2b624cc2bb88de82a32c1c5de41179a520ea41dd811701d232c408b81830751045e0588fef0efe13741d483bb076603bc49b8207016203bc26d84dd0b7e09740a183a9089a045c1b88f9c822f02c47e4820709a20ea41dd89bd15f22682058c16102d210d41af8207137a34a404680b114560aac05180ef09b6045c7ab8fff01861d74537912320aa05441d68e3f0dce40fc527900d23c105463ae83a3126e47bc79f8a870daa12d208bc15509b60d7c10384d1137a34a404680b1145603bc0758e77022e3aec1d68727030e26e42ba858d1509045e0778a6f1a5226f40468a2b1cee31fc155844d1f3a03ac11d820709a2028c04e893711d2010408b86cf1a8a1b542fc85a30cea15d44dc411781de11ec06884b5022e0054521803b0b6e15fc8cb8735126902c60b080b11a52030c06089bd01de13740fa81e907661cac53791b9134e3cfc17d862725d2351449b84b4816334a404689bd040e02c40ae815100ce28ac79c40b1816234a403e807b011a26f44d3810113d102c66948b1d01611cd600f83c30e6a017a484cbb7003a46ca058c4d1016210d23e7d0bd121102c61d483bb040e27a463f87cf030e03f41d483bb0766136c69480b106be03bc004844d1f3a) (q (ReplayFast.packedGroup 6 0x1fb2415c565005a03c46784807805a03c441748058db21aa43538ad08d5f1edc29786ae8fdb0a6c0e147eb8f8e40ca3e8cd41259e32ac65b47c7807611423dcccef12022fba3dbc7b709be0e9c390852f141a04bc3dc86e08f6f058426f87210a5e1edc370852d025e1ee62568a1a8f6f3bc40d1815f09aa1edc5d3856f09d6240a3dbc12502be04ac819856505b22e9a3aec02322c21042395cce114ca14fa37ec69321d91bb6555908f12811b8e51a81c28d8f07bc58246c5833e1cfc43f46c383f602447b646978b1a14fc4a8864a8d171b846708bde8ceb00ec88940b384aa02cc1f483e3133e2e4c2a0466f967e4032076c14d109102ce07680b28cb708443ac89288c6725fc6e7429d84ae0a72226caff089918ae46888d28c070abc41590388bcf37245118d0c8b77443408045a39b9234346e98dd70912288a2cfc58d134515866fa8a231a3d14b637a89ec89fb183c27dc54d143513e677380e0899703bc936406f807601ba260c59b1ee912ee34b86110b7d12be23e8a5e88d718cc93f916a886314fc19d8a0e8823008c10743dd9dbe0f721fdc12b024a005483c8c1287bb09f413d8ff913e50b668b38a5b17960b7a127c1b91bcd091e2ae8aff229d08fe3478926846b45a46488238819f0034008806e808b0114067420797c2001c5a741439db608c427c84ca821f296c14e40fda17a18046fb40f78bd62012061ca7b079102fe79484cd100d02f6257894e81431574411409b89823542036c6c30d8a3852033ce110d82384a030c7b1162e14fa01dc0a102be0284036806700c2049401d80bd12ea026c0528a79236e12442b088ba80db0284077806d116a1a3c7d0406d80da019c1dd83bd16f602f60b080a080db01b403080a100ce06e478140b18d1e01a2050c06100ce07ac05090a1011a00ec8358a2a8143019c01d80a1016202348558a2a8163019c050816900da02c411f84fa8163028403083a700ce07ac73e816900da019c1dd870b03ea0ef41df803b01de2cec11f855d119a135c75885bb046a40ea050c06700c200ec04d808d014202f403381f103ea02c403040bda0ea28aa04dcf0300cf018401d820700ce028407b80bd00c2019c04d80a118ca1ee205ec0ef007601840338f73014a081c0b4869b02c205542df8a6f00d234cc25d91b9017a0cd408780fd017e030c7d688ab14ce10c479f8298821f018403380ef014a00ec0348fa11ee603ac73b89f3164205dc0be84770dc502f6030806701de1a6c537803b00d23e840aa81611ee6081c0d381bf145e1a2c8f39055017a1354337847101ba13f40308067037e058401d8f7301de1a6c03480bd09aa3e840b4868b14de055451790550cde11c406e85bf040e069c8f384bb0f8e3eb405291b90476252c0688051086211aa05ec0ef0d3616fc0b48155040e019c03081a723ce12ec3e38fad0d1606fc0528a6f237200ec7b980690a8a252c0b080d10eba2bec33a8615120e123c2448cde80cf0184077810f048e448401d80670b7e081c0b4815302be32c426b868915321b1c8f38cad028602f489190570b4627bc58a862b0235091e077810f0b7e1a6c0309225138a02f405f8c44846b11341fd8532821f01b40309225017a02fc839806100da489405e80bf246e08d407c89c5021e39f207bc12501ed060e4108b94821f018410380ef0356479c8a741018dea1bf436d40f7a3fa448c49840ed970a4c0a074c5850c062152060c6ad0e421b6a04ec59f07bd01a67d0914a80c3091c04e806103e203b4376815f16c62cea030c09d048e03dc10380ef021e135c26f80610182270c07e852d21ee057c1ff875d1a85018608784df09ae0274077810100c2019c0a9824f01d232c40c180690eba349432d40698202057c04e8247040e01a40a188b680d301a446a424f821e04040a984df013a091c034820701de48748f3875d11aa2adc45b4101821e137c04e824700d2081c07780fd01861d7412788d481db00ec4b190ab1fdd02761238069013a08fc46a409d81de043c26f844d013a03b40a984d702021f44073410181de043c26f844d013a054c10391e701da03c4033806100d203dc2dd88e51365027608784df09ae091c03480f70076081c0778881011a0274051906b0f720f7422683bf03d604041fe868f1f66104429a8857081e0b642f344118e0207ac28188a716022b9c1838b3c87bb03bc08784df089a030c12380f7040e220404e80a300760f743dc437d88220df2282c42b06fb021c1be879e86a70d4c4b042478d36043a0a3c6ad00c5044e042879f0ba62b82087c0691aed04367108bb507ca388a034c06d00d20d7c08781ef040e05ac26f80c103ea07a401d88931fee0434754888080d3043c0f781f5040e07a4077803b01ee01b405e80bf0182044c0b5814709aa34fc4b18fa12296091c0348ebd02a3267c2828151063a2c9c18183e91c5505461e6815106220f8c70c450592d22b0a123c0ef022603dc036810f040e00ec0f481f5017a03040f7816b028e29bc82a84d51f423ecc8a58d3f12c603ac2b1855d056a0abc28090b70db227ec4be8246828f13844498a6f1e3e043475488088227043c0fa814709aa03bc089803b06b6030c06085051f4229bc3f8847120aa19bc2af8b150a7e20c44dc466f8fda1bc486d4505828e03bc07b811300760d6c0b0810f03de) (ReplayFast.packedGroup 6 0x5746e2805115da387c78f91691a7a180488a82ab1e3e27bc93a415d82ba299a3dbc3e50d151cee5dc86e384b20124357c02d00dd057671b815d0d17403c715415d8b3a057424f8bb902c20f94716805522d23c7c1ef415d82ba095c75b415d8d162ee40ae8eb68d171a2c15b8d2d005616146e280510496083c3af85bf0ef61814172468b8d363ada336cff7230d19560ad87ce8b5b035444a852f9de2329a27dc087196112c60d984b1145d12360dc8159029a2f121dbc71f10790e261b08a691e1e40521c3c655159e12321c0c58d0d1e12940938eac839714fc2a690a503950d4e03a8efd211e420a097c6a920b102967cd9152808b45740528045006a47e41d3812f0dc245740dd88ab074e04bc370915d014a01147d1433d8e3a16b42d98be48567049490f412f8d1e01147d0812f056622d43e5412f808a04bc159c53100d104be022809f014e16342db8fa1025e0e9c159825b040222d47e1811303890ace1d3804505663f141d38045025e0acc0538b6a85673e8445a412f808a0e1c09741458de63aaa097d15d074e1b840dd80a5008a00d422b91f9115504a61a988d8824f1b4436588a315d101fe05383ca808b1c7c07783a7050200d4094807f089e2194022823b0b6a1c244a885b124ca2e6c2988d8d078a18848288d54808b03bc01a807f089e427c0228531025d011609380ef006a01fc227909f008a0cf2093c0ef006a01fc227909f074e16747d59035028a003c09386e11416363462986a90565049e2c685bd1eb6049c713433d874e2e9c5ce8b3f229601fc1d380ef006a113c0dad0f91b1901fe1d382b5025201fc2988f730bea1c7c1d3808d145606d427d8d8c836b04a403f85311ee6023451581b50352027c2fa83a70d5a1aa47e8833d03ee10ac8fa8af8867b033459142cf90ce10f44ef407f8bea1c7c1db83a70dc21b7c3e5858d1eb601fc2cd8c3b085504a638f83b7074e0cf42c682cf0a5a1b7c384895b1eb6166c1c082b5014e01fc2158447025232721c0c2cf01de00d4227909f025d0cf61d386e103760ad2167c1bb22b904be10083a70e3e1b7c370858d1eb6256c3848fe7008a2e9c0b081551fa61f2c0e280a7022707a40bb8a42808b127c38f80ef074e044c5ce825b06c2049c1de8201027a05747e9804503ee0e0437d90930cda3634298914a824f044c38f83b701de0e9c01a87030e1617dc29681010bea17c42f9853120e20d8409e820122ba06a4053809f17ea0cf450e841b0cc1044e08983a7020217c42f990710a5a14c42fb82ad207209fc41086232295044e38f83a702262e6c15a870912a206ec1c4853109fa3632089c71f01de0e9c10081130aea16345058d8d0df61c045bd9047027a2f0417e80cf02d5044e08985310e3e0edc1d38035024e04bc38f83a7006a0edc0898531024e2f9434790a4825f1c7c5f290710b79049e07785790b5216642ce859b174e033c23b866082271c7c07783a7006a1b8409790930dbe163445183d30dee256c7ad8fe70ca2166c5d380cf040204b45c08ad7038a3b5c0f48505089e21945628d34806b044c34780350a5e1c8436c895b02270b3c819803501de1edc2b287210a5e049c08986e10db20e9c35382bb0d162324474468b806a14bc089872112a21b62269d1ff1f71044e08984db088f065c5104113822640cc52587b70aca134c699844689a740cc3db85650a5e01ac03292230d5e20aa223c0351f3e049c26a9033085a1e8a089d033024e1edc2b287210a5e0e9c50681c52126044c1564127806a40cc3db85650e4214bc09383a70f96029c0e286e10e1216345108b3f0b3a05dc92c4127806a17dc39083bf024e228c26d914a87c316141f04383801a004451a922285770aec51a82fc859f1c8429786ad10d90aee43a81c8824f00d42fb80ef0f6e40cc2b287210a5e1b8436c83a50d4e049c17e91eb0dc5049e29786e1074a00d41df8fd50dee215c39086d912a217dc81987b70aca049c167895903d22e9c41581c2824f049c29786e1074a00d41df8fd50dee215c81987b71f3e49f42fb83bf0aca0b2c0f481c310562682093c52f0dc20e9401a83bf1faa1bdc42b87210db225442fb82c90b1e3f9a01ac7b720661594390852f0fd6111c01a81c9038629543e58179024e292c8ec86d923d633847ce816d904e23a2093c7b70a5e40cc2b28035038605dc0be817903d607a40b681c9071e1f2c52a87eb088e1c841c184d909a6049c2398fd50d16037451280c30576245a1c1c4db0f6e14bc01a81c90f96295439088311206215c14642bb8db2037434e89e1130e255c15d886681872b7c41c4035a0661fac3db85650e4214bc01a80c30d5e0e0c1db83a7141a029c0e286df00fe07a483c842b07ae16347ad438389b614bc440852d0fd61edc81987210aca071484983831f3a40cc3f58447146a1edc4408f510a5e1c8436f86a708ee01fc01a87b72066159429781c502f63d443f58447104e1cec39a89891d9922063f580c3024e24da061c7eb006a40cc22387b70e4214bc37091d90db20e9c1d286af0d561a9c51a8d05138227dc06e899d11d100d681984470e4214bc4408a4b20d600d41d391d91faa1b642668525015a462c38080c3039a3152273c58f09cd22063db852f039244b437048578f6e40cc2b2852f074e1fb2418c5770ae6429460447eda3b6)))) (q (q (ReplayFast.packedGroup 6 0x924032806b18de325c12c8c7b0cfa1d843d0875b0eca096c65b823b047a29d42048bfb22fe22a46748015095e339c8a2811919ae14340024409847a00ec1248c6f04b231ec12d8cb7192e19f43ad867514de05940a987610f423bcc53a808d1f2631046408a3f0812135422a90bd04f6202431d440988f609246378c9704b231ec33e875b0eca096c65b823b07823ac42708cd719f2087c7e7832d0009092611e86750b7d08f601d86050c22183c64b8ceb22aa334c395823d04b2127c3719187019e2fec637877b19a6014453a82491446151c23d85c30b92171c6408cdd057e32c48ee840912a908f6675915519a6325c3028c7b047a33740ae8c6e847b18443078c9719d64554669872b19ae31ec39d858318de00ec0ee85950086325c028823d00563cd43c0875b056e0ae43b28c81043e175413f832b11963b5c3bdc169196d1cee2ca804300a2181453a823b04b616ac2d88c6f196e3cd40ae875b19ba1d9410f87c9065a320400287b11f951cae6758c970c0a00c451d8c6f04b233740ae8c7a8e2b00ec16b46e7805a4aba36ec30300091b160288c968d1707a476384248d0f072436246858cd63582336c1e903c2070a241c1c910fd01b60f7834b1cd5019e5c6806d00cd11fe23f8d751cc511fe23f8e5f0906391a23fcec308fe39120ddc1bb0dc104be2fd812e8c7b1a3c327414b8a86052a31dcfe304c917e64e490468bc7214c8ba89948bc3150c8218079136d072e37986fb0e06072a2edc4a7161245222d6c03b015d169e58786f90e021b744c245438eb208440af8161174d14be37390812061113e0288b57184a0a9c70842298afa08a45c04097804a025a1fdd10d0b1a18847f242d1a3b60b440e042d993ca27744c3896f2002276a161c2c3055d09c6040872a830705ec1dd84df09ae1374138812502560b7c7fc8c9d05b206f40c185db1f9e3a54299871d212e150c1fd804d17fa17e216cc4df007609c4092817b07760b7c0958c9d10ca113c7fc814f09ae0804297892d0b4e2ff416c87f28b4f21943d1452f84e204940b0815f04020e847d38685174d09c634d8201077605ec26e827109be00ec22b844d0e4617d42d38cb1018e14bc91781c30d122f32297c4df04e200ec22b83a10a5d169e5d38fb90276137c138803b08ae08044df85a90b6a08da20fc9c321ed09c626e84d709be05ec10086950d12169c1d080451b0e3f4c0e28183014e14cc7e78edf0c763a547a189f304e2107c7aa45a78d2a1a3c26f8491007645cc4328f1123f115ae8ab8e088a871c8c1dd8a0b0d9618f43218687163d14be100817b03820eec01d8fd3014e3b7c2da882f1f7111866018b490496307222ccad7064910462e992950a9e3a4c03083b0861b1bcc19d892e85cf10f417342e98d4a150c3ed42e78e32017482f42db89aa263a11ac56f21ee08d2132c93d139903f62c6919881b7126c7d940499fce2e9a002c049000a2ee2024c15f1a5a329c0028bb902d20c6c70f4005809211ec0028f731c55001600283e91c6101266e280491af634b4028823d01b6288c71540dba2aa01246bd8bb9000a38c406d8d2d00a21c5471b40059b8a01246bd8d2d00a208f471b8585000a1d6c33e926f0a5e38aa002c2db1c5e03f46968e370b0a01246bd823d00a23bcc3b287c104ce38b47c0915f081e38ac6ce802b0b92485c1328c2d000600147b5878109c629642b584b708c212f471942db85b630b469680491af60b9c33e868a85cf0b6c61680fd009235ec696823d00a22bb43ad87611de61d943d087df04ce3674716807d0b36403c71582e705d23eb412383d91c6a12bc7198b3114a50ba616d8c2d1c6e34b43af87f9201e38ac02880491af608f43ad8a230b0a3c9430285c70bc63bd420383f30a2200ec8be8e3485cf01f479d8eb1249e00c420b85e085b738dc6968585009235ec11e8051004621543ad8761061a1d7a07ecd2d1c6e16140248d7b047a014407e8c2d10aa1d843af873d0ff20b6c7178b2f12890b6e71b80491af603f461682b91b3a2bb48af8efb1b2a29ac7168413030e0b6c71583e519622ee216dc0491af634b411e88550ec21cdc5769155177216b44f48e1e82bb161402884590cf903f60248d7b0572367403e8d2d1c6e1614028900f1c5619f43af87f901fa2ee4078922f055622747178f2505b6214a07ed00f1c5603f41f28e2c81fb34b40248d7b201e38ac33e875f0ff20ae46ce8e370b0a01448af8e2f1e4a0b6c77b404980922ee407e8c2d1b8a34b412582e90efa0574715858f01aa3bb47a08009194e0c6c70f82571a5e40d430282b705cd0ba66e280fd185a01245dc80d51a5a092c39b82e91c5a00fc55742e99b8a03f4616804917720354696824b082238c471b89490c0e1d7c3bd82e8882305747158dc501fa30b40248bb91a5a3e047178abd1c6d05766e280fd185a01245dc80d51a5a092c0288f350ec21cf40ae83e91c620f947db8e2c82bb30b469689451c5d012607e8c2d1b8a01446968aed04b2455424f80490076461c018866d1c5638b42c5815d08221d843d083e300de033c7908e31005e17dc3088e3702d23e4c78f847b1e2e217a0aecdc51a5a09240b48e1e81fb1cec0ae8aed0f6e38b493e87cb1dfe095c2d38edb1ec216841658a2f222a0aac2dc80fd1e0216fa3e5c7b71c5a01542ce83df24fa) (ReplayFast.packedGroup 6 0x181422b855102ba006435f881d0a3e3e2463e415d8062292c65c40438ebe1fe46628031197247b4525801880630efc5b0803102d248441924031877e2d840b48c8718e60efc5b0803b1952090c631867d0eb61d9413380311976087c195832d1936010c0ae857504ca033c17d4043804a321c631867d0eb632ec02185951952090c1f18cbf0eca1f2463e821f065a326c01d857705720ad48c2837f0f8618442b1845682bb321c631867d0eb6010c2ca8ca904861d943e48c7d02ba0ad415c415d990e32a41218c630cfa1d6c3b2821f065a326c195805102ba3cfc3e5415d990e32a4121867d0eb61d9410f832d1936010c2ca87c918fa00941df8b61198a0f8c65f917f048e18142fa861102ba1ec47e58cbc857300ec2558cc480630efc5b08c73190e32a41218c630cfa1d6c3b282670076331475880310b36213c25182b918fa099417a84aba22248840ae8cbc8947321c1df8b61006232a425182658b6216cc13244a38b36321c02888f505eb321c63183bf16c200ec66282ad056a40e46f482f50baa32f40ae86050bc50bd62be827f0d620bd2133cc73056e42f4133924f19750efe1df8c62886b282c6cd43bf990e12441408c87055a0fa41258cbf077e0f9465d43bf804a3cd43af87f9007633148af8a23197a11ec3a78efd0c0a1aec8be823f19860ef62448018862b00942574301862a0c0418b8c5e877710cc21f89fc85af17d42e288dc8437008c2c286ec81830e8c06041f18d2244320f5c5f72469078e2658456804b00947b981eb03c60ef421a41eb804a078c8aa858f00760eec1de835f1de2128c254916d09b607ac7d085b705f2166c22b92f683d7078c012858f0fe60144380870b0df207ac3838f3720223c1456685a7056a21120f1c02503e2078c10d91550955086e89f8025804a1fcc24882b5011a1faa012c5430fe600ec1df85e3077e00ec16b8605077e0eec2488a2b011a0abc8bb821b004a014411d85b5103e1f3c23d864f0eb11f3e51190ef15451d663ac8aa70f9e0574531848f1655207e11d870b0df2184c30283bf07761244515808d055e45dc10d802500a21d6435d8045103e1b5c4468a450cfa162c511875b0ec21d7c0908ef50e7a1fe45388f1b14c5207e028881f15462a5455385ca903f01443ac867d1e661f3a3f9c543149a1fcc8d88ad5064e29fa3f9cac1061e29fa132c03b04c91fae2a18a2a8fb712f479647cf96820c9c53844b383d205f425947cb998633043dfc47d1445025e25286fc80e701cc04b47b78c22183c63c417f8f6e0fa40bf47b796ca2da23d1d2210aae22c498686c70a7d1e066e38a911a1e2afc18d902d190d1df6311858d0d1e2044326477b81063274200441b8a6214a420d475d8a8624c2138d1a919fd01d62c2807483eb07d413846558a861952246c54309191d3e2c18f2481870334061410f8e0e043a39dc5431259131e0ef84c68dff00ec37f43eb8e420faa186c70306190ace09c82b28d8f1c0c363462b878218aa194c2c10651112e026844a8e571c0444140a9806602a40d68543148d1c2601d8d368dc7137443c428980760a22045c00b01151b161408aa48c1318247d54685877e32d231dc6d3146d181e3478b2c854333e415045fd871e2b8a2e8c5790d0917162cd8970898f07bc26343eb8d560faa093c5b107760e8c40a8709103e049a2b4c3a320fd1436053891a895f28fc13d449f840235f213ec313064e342a13cc27904fa0a7c51f446d815e0a32109c21305da35ba221c4db08990fce01981b916a10a5e43d88bc8323382468b831d1b9d06360c88c2f186a0634659424d8402488a071c43d227a038a08cc2b5052e0aba06cc5fd0b36108a04cc2011809006600c8ce3047a334c06c83e916e1024e2078246803331bc06c8b71047a334c00c8a7501262fec1f28cd70b36026466e840f08da174452e8548813333ac06c8b71047a334c221809317f6325c126805107ca335c2cd92951e6a1d7c3fc8a2308f603ac00f8a751dfa1aec04c855d164214f204ccceb047a334c1f98ce88127110c06880d916e2093411e8cd319d6160c04c83e51902335c0498118849b006412644438886337411e8cd301b22dc400f8ceb00320f9466b859b22fa33a436283f3049b08ec12685bf0d3632da1f9c5c70b06083c511875b0ebe3bd43fc8efd01ba144425e83f3080e0f62049cceb01b2024a221c0d916e208f4669801907ca467466b44098aba092601d8456847b163c00c83c5007608f467184db23f108f601d858f078a006462140e99e9a3b72049cb71157a325a03ac07510aa1d3c2e382a70eba1454074401981b22dc464b823d17f6035400c805119d631bc12589490ec21cdc39e914d012508f6637823d201e334a11ec0d916e2325c125805116160074107875f0ff233ac077860514ea0fa47928ce319ba0f9466b859b0982457c94a804f2316459451782ac8233457c66e406f8bfe01ba06ccc6f192e03648aa8cd30232338c018823c81b34554669811919c60364927823d87c6335a06ccceb04b242f4203915519a6325c63d867d0ebe1fe43b087bf0f42014411d858b005604646718a750c0e3e3c1f1815d166e15a42ef8cd719ba32042e185c50bba3ac49108747098a08f45fd82b501b20e3c04a8f53088508f620e8b2113a9046608c915519a50466675816502a6)) (q (ReplayFast.packedGroup 6 0x136c4ca88531326115c0bac4d1021b049c4c789c30f7643dc4c54109892200bc09381091f92447412e8045044204344c6895d12ee2234176812118be326418e81810d1e0062086c03b1e1e0be431182f70aea003458483cb131a33dc429410980762654037845106e602c4105406f805e01ac0328491024e3e74300826b04da26ec76f8165004a0334300803b03ee430446f80e71df2135422b404989aa264a01bc20b155a350a017c199009200bc0938037089a3cf201bc02501de049c2488f9d04d225dc017899302ea012438c85f71e7a10b4037810913320114384855b151e1f8c29f8037111a3d74355898d04324b62084c9770d761a845398853006e36944c6404980de00bc024817480df0ae40ba404981de264c01b80ef1326214c0ff871f133211ac4c6403790a607fc26889a9131d00be92680ef024e124439285f702ea19dc46a803706c6042476b8f3d19b22cfc1e88049019e01bc2ff86af005e461c15a8169004a049c78681e90bee31dc39288e109aa091c26d87f108ea263429f85010e8e1b3435c4049804a049c0ba867711aa042439285f707a2305479e8ed701de00dc1b180490ae2163447d810d24c60a741e6824b13ce0c445d9410d82ea19dc0848360809305d433b810906c20122084c025021a049c0778491045e1c942fb8c1502ea19dc59f8f3d11aa00dc1b18359056a0a2400680cf1dda0a7410484db14360424786838903d2263412381611e0a18b41d683eb08e10426012844b235e04244d0429d804a033c3d6804924c6112c2c6824b079a1594193810916bd0a26012812702ea19dc01b83630e4a17dc1ac810d19b231dc60a8f3d11aa1244302887d13820a244e8829d0b1e3f9c1a4429d885a05d433b8cd9053a00bc82382dd09b61bec2c682470db21f444fd8c171ca10a7659f805108c200e40248bc324c616341258bbf177a091c06d85c708fe2dca144c025024e17dc392803706c62704248887d021a05d433b829f01f6163c0b0816900710436012812701de1244117826b0bee05d433b872519b2305459f90e9006e0d8c46a86af201e0aac1448359053a0b6c6458b0916fa2d844e0830f02190b6e01281270e4a3cf42fb80451ea229cc3db86b907162df42188618853b410c0b0804514e62eea144c1270e4a17dc60a8f3d0496136c012900f14360a244fd82470dc10a266ac83e51aa508be09385f702ea19dc66c8c7721d200dc1b188d509220adc0288faf05923f9c2c682af055a1abc11784e305b60eb429188b9014e3fe423389fb051201dc5ec824b1ab90a265cf824b1a1108be09385f721d2009407781271f5e07840f784910e4a17dc0ba867705923f9c15682af07e61abc2c7858d03d2336459f8f3d006e0d8c1448127053a179426a84db0d7213dc17a4037804a03bc09384910e4a17dc4bb8269207a0b2417481e903c207bc177822f006e1bec87c86b10a9616342c782af055a0fcc1d08b0909aa136c23c82f599f22632177c1270bee12444bb826915920b2201bc22f118e0d0c01b42e985921adc4a78f43068639ba16dc72507d61aac2c688e6857319dc1ac417591aa00ec42982db132e00ec83285a90b5e1c8c09385f700ba05d4334882d21d21ad4749897713220ae4174898b1f5a1a6c177898f099e10e2177cffd0f4a1f6432384dd13190ba601285af0b521c8c2fb882d1d2619a47ce8b550d36104215cc127085a30020bac12702ea10b421983ed131505d6093803b092241942fb89970b5223ec13485af04da387474989910d3a097c16d82b9065a25dc0ba81ff22321f843c58a7306dd0b6e4cc82b98076265c093849120ca17dc2d785a912b63874713826d11f507e6073844c833300ec832412785720b6c26d8993077e1c5417a8041024e0dfc268898f0cba03bc0cc8852824f0bd4077885305b6049c44684db13260efc2488657008a066659981f8824f0b6c177812709a2263a093c2db05d21c5407783bf05ea0104379865710a60b6c24881f90c6218d44cc81270a4a25dc0cc899085df03bc42982db077e1c5417a804106fe266438884db1326445c3f2881309a2263c599912685d3136c4c942db804a26341df84910e2a0bd402085ab0b620f8c4cc871105b60bbc4c98725249a14fc2a58e931286262c4bb8991077217bc0e9851105d225744c7835b13a10bbe31b80ef10a607fc21e81f90f5211ac1ca86e912ba0d444bb8da5208e20a48fb82ef1d7e152c1c7839f0a1a361400a42db877e0f8c4cc8711131a18dc32b8b350cf210b440c87e905b6264c28b855285b726341df863707c6266438886570cf220643d58b35085a49344a1898b10c60b6a1f1c0250e2a0efc4c6863709220bd4020871f17360dfc02289511436195c44686d91fbe15744c943bf85ea265a1bfc0250e3e2dd2196c4df13250a0e00682ef05050bd638a85b5057300ec2f14267868a1cfc2414265a08e0d52121c40f14b10576016802500760594417405f804a3332021cf8923c900c663391c280470ab419a8842800700c465c900f006232e45f8800322aa2d82001cc63198a000c4a48c8680071d8439e8cc5008632fc63182a71e56000c01180d70e6e017c0ae8c628087318c021815d8496321a021c0311972163c0218b5d1985010e0188cb90ebe1fe43b087dd198a318c153803b00ea32f47b9847b0086) (q (ReplayFast.packedGroup 6 0x9434043d1804a35121e6c025126d0efe0128ece877b009437143b9804a223a1cfc0251ced0b7e01282de872b0094658438b804a37ea1c4c0251b010e16012838486ff009452d437d804a28721b9c02514250dbe012881086db0094507436b804a28121b4c02513ed0d3601289e8866700942ab4331804a279a197c0251271047e012811e85eb00944e042ef804a26e2176c02511510ba6012862485cb009445142dd804a228216dc025113d0b4e012882e858f00943e242b9804a200a15bc0250f850a7601287b0852700943864047804a011a144c0250ded097e012854e846b00942a6422f804a152210ec0250a7d07de01281f6841700946ab41f9804a1c7c35587c283b705a42c6921106990766077885283a7009479b86f716b1073e02586ae83030dac50189af1402146c4ff417589160ef20b1c31d003104d65118c5c824f07bc7ca40d1804a28fc13f40b9866a22ea011c025004603445fe86690b3a02e44ad86f70a1502e65fe802309ba03447fb80b9026a049c766868f004a3c3c38e833d0202139c5e080ba826b1c74356882d0d1e0402093c0d1024d008e3478022824f0d7405c8780804703441ae80230b6a04d2011c0d106ba04d4012803b1fee2ff4093869502c6034414984df06ba19a42d780231f7a33947f28a970c1227bc2e982ca804700943d8849110b617d430780231bbd058e0128259019e0bf44e0883307f904d605c8a90824f049c068835d09222a42093cff705e2163432940d18d1e2ff426b856f09ba137c09e8ff706ba00ec34a8f7301a2057c09380251e8e2f02093c49103c61502068c35d0ea902e601d883d17c6209a03bc4df141101be5f9834480b700944f74059804a058c4d640498d2219ba017c051120601bc02d895d005e01144cc8997024e01240e9897680930e8413482ac805f00ec446802f0d760122017c0b9111a0164017899900b625741af899703a601dc4bb40c58f123c2a05cc05901721c7c1cf802f024e16c412b825b0c223c7460c8269075a0ad480887ae817300940938059005e095c78e8269217a16ac2d887730bee15f4309826b0f62228c05c8951048e3cda05cc219075a299a03bc0b9127e012406881270d7609a47ce80b9026a031422886bb024e0adc028807709c6145474e91c70a7103160248059024e3e7435d8eb302c2136c06240779b6a01dc74c41358bf6463c7aa860281a31aec59940c593f626340908018817301640938269005e095c16440a7804a16e2024c1271332023c4bb89990092016c4ae4049865601bc0c08048813307ec0cc404983320bb40b88393014e431404c81d9026a02e43c887ab018a00bc11d8127056e265c4c79135042242f44c580d10dde1c6402440d18bd217b417287670439031601282ed218a00bc09386e90d3a1a9419789971322263c1088773018a17dc38f85b115f903160938211217a262c06889950d3e0fc40e784510e26264a05cc2ed218a0e4c0b8812706d243541b6825f0dd20cbc4cb8991131e084416482c7142e07a42688877131a492c4c940a785da049c15b80510f0e1e0c3d5878d06d243541b6825f00ee1bac7ce898b0076214c34f80b9132a102c2fb842d17350266198899680df01641af802e80b700bc1ad8059805e049c037805904ba16d41118175041603147d7826b00b60804622907303b63b7c05380990071016e037802f00b2049c12e822302ea031411789c31f5e097c2d891290bee40f410585b5191608d47e484e103f20a24155900f0f5e10b402d4289824e01bc017805902ea082c2d8825d04460314894822f046a3f242da84e103f217dc81e865883f317dc5cd92e503f108d6037802f00b2049c12e822302ea03141178faf04d6082c2da90e709c1031601d80c5152e0afc8399044845f05d4017812700b20974110822300de16c42da85f7207a44a453b866b09a20dfc1d6864f16f5086601d90430cb1082e037802f0b6a082c4cb802f024e016412e82210cfd082e093802f00b20974110895d00de00bc02c84d5249a0974108898f06661e1c3ea904d131505d6017812700b20974110821100de16d401d8051108223e449092750cbe0b4c48e84d5249a24648b8891480b300bc12c805880b725dc446899300b6266209bc0250402314202cc12700de00bc2da806b217a2c6c2d585b109221dcc2be8b8110b2016401d8853026e27644f5897308661af209bc98f1316257432e81371e4d042626f844c80df00ec037815b029e057c0848491005e049c228825d1de2088c110927d0ff605d487390430162054473290d082eb009413588a9055d04366199042821301bc0af802500de049c01d84911f3a09ac01790bd044641cc8218bc921ce089413680cd0c02258c084845723f243dc213823505be135c8c0818123ba2bac6268866821342f47ce822504da03345e4860109aa270c11a8839004a0b7c33a856306fa3e843f8406f807612440938109021a082426a89c302ea11447ce826b04d229cc26d867513f6193c037816b1dbe3dcc01c82ab179d01be01d817500de11420bac10d024e13544e1803b0212137c26d812721ee27ec327898f1ace4a144c5410d8076115c0848999005e049c0ba8199132a263456989931efe04343f28aa91026257462584d7132d066601d885282eb00ec4ca885302ea264a084c03b0212) (ReplayFast.packedGroup 6 0x2ea16ec41703ed098e378871f243505be24d84fe803b142c8b2400182de0b741318001005e37c2000c16f05ba098c01785c70b364a5468882e10fee1ff477a876300020dac21b40019a2216142cd801d1bde13945c183f7080e0004914927d04aa083a00ed1810bba35cc00e8ba485c334442c2860505c2177c1b5c281054a2b941218dd885c310dc50c8d1084c7098c11d91550b1e404477885c70b3618443028a4b1dda125c6048b3905c2081c227802f1ebe346a170c02f05c201d45f5832718510b860178d1917ce347a16ec16f05b63bc4525802f191a38041938d1485b700bc6f542878b1a0b942be4243834e12c20b7c6110982103c0078f2d098605ba120c065015508fe03d80ac845b01ec078c0f1005a3b7c4d680650c8e113200ec01d0482083a03dc07900f60e52114c2b510fd073601d81e282df102c2004031a05a188c8e18031074a060c32741598b1a184411a814d856e16f20a4c0ab029a056417641418f36140a041c08309f5047e0be806504023a8c33083df083a0b1a06dc12b024a208484b8b4b01020f7205fc201007604941c1409b9e9e15dc7a78b890399019601d84d500ca158c10084db013602fc06d8035047e047c130413b805e305c6e5411f9ee633e206cc02f11d102fe08f853f083211442fb80be813701942ae809b09be136c01a820102fa052406c81690c9e00bc4fd89c681b3136c01a84df0c9e036c061c02f0a0d019604d80db09aa137c26d80350402030c0a990ab02d20194291817d21fa43c402386f30de200b417686af002a289c281846f0282193c0178285140e0d52032c0c302d2136c855806501b6135426f80350076167c7d08471005e02ec4f08867087e0642061c4db1ee6026c17840bf82de4974239406580ca42c404d8f6705e1019639290b10136137c26d803b02a642ac0b480bf0c4a019432582591e7a3c4459a82e10a1a085c329828d24ea0a1205fd0ab0e4a184c56e802f1dae0a1204dc20109aa120c06d82010136157c26a80350a4605ec26580091a4e136c2ab802f09be136c130864f0175026e26a8201013602fc0f484170c4d02fe26a809b0486158c06d84df09b600d4100803b017e07dc0e183e3077e0df40e283e50272111420a822d222a12ac061850109960e841ba816c817f026c2b184d5006a05ec0be80bf07b23e1c16e40bf81b6080404d856309aa00d40bd817d0996136c00483c7023e137c09d809b0ac6135401a817b02fa132c1eb841501b6079c100804b02d60d4426d8009078e047c2b784df017e15f41f6829d01ba0a1c16c40bf8136105422280db03ce08042b184d5006a05ec0be84cb009605ac26f85751f0a12bc1ad92408137135426d8201013608a405f8149078e0f140f4817902fa00242b984030849026e26a82010136054c025915b0e9215dc34581f7083a0362114c2010ace1bd426a80db09be136c01a822906fa013c0be811f05b63be4763813b9e2a04ea16dc4db0452013c26a820106fa05f408f80db09be00d41ec822d027508a626a83db07be15dc34584df09b600d426a83df045a15e41ed81550402159c37880db03ee1074513847102770374130409b8402159c37880db09aa136c0b58a971f9204ec94a91ff240215dc2bc84250136140c7a740db89aa057c0b080db0ade2e9a06dc0db034605ec31d815f09be136c01a822881b704ac09284d504020b7c64e862701b508a632789fb14e62f3a06dc15f0c76036c2ae82f081b7080426a80db0aee15cc095812505be3fe401d8c9d02c2057c0a784db045211442b18ba70be20dfc22582db0a2241cc1b581c7211a17e473882f48453036c26f90b114dd036e01d84db09aa049409582df01b6327401a84df0c7608a4858864f005e27ec3dc83bb1c110bc60178540845300ec092812b05be0bc47fc8c9d02c2057c1008451174e0dfc1dc90350b6208a2178c03b02be0584092812b05be08042bc85751ff232740a7862d08a2158c5d382db07620bc430782f48c5b137c8588fa081b7036c224857b0ef509ae7fc826b0c59194e8c182ae8c9701ac03281368c8f105c02581368c7704b44b1462d9dbe07da313c37d07b50b8e01d82e28c4b4144309438b86fe0e2a30cc71f0a35041e6768d1917fe3454685810716ed18262c2902b041d181e734860700320c3c0024607862249221ddc3bb10e512ce43f81fb107d009601284b284f3009413c4603804a1e8a2ffc0250f6d17be012877c8823009420841cb804a072a2f6c0251ac912c601284b089f7009427d45e9804a28fa2f2c025100d0e0601283808bc7009434b423f804a08fa218c02508610276012809c8673009419c4143804a050a27ec02509f917360128626822f009408b409b804a026a030c02500c1171601288928b7300946b145a7804a2b1a2b8c0251519156e01287d28aaf0094476454f804a31d20d8c025036115360128b8e8a9300945e04543804a2e5a29fc025168d147e01287d6839b00940e6451b804a286a28bc0250c75145601286068a230094627450d804a2fd2285c0251641131e01284c689ef009433244cf804a2ada265c025148112be0128a8a8957009478b44a3804a2a72241c02515f111fe0128a2487ff00941ff446b804a28e2230c025145d102e01285cc87e7009457a43f1804a2bf21f6c0250c950f96012895287c7))))) (q (q (q (ReplayFast.packedGroup 6 0xc246e041279f8a3f0c61d864a81b7370c68e830f192901ae36986cd043901a614681b90669015e42486d723fd00e60358069006e07c401b803900ae069c034835f00d6049c2cb87030d9a036c01a81d309c1049e2cb8703071207c41fd85f5024d01ae034835f06b6015c01b86cd0da60b9410e8c47037501a601c8057034e06e401b8045040200ec034806b15260b1c36686d3043a0b942a187f0822718245118cd106363922076cd1d051e3442013c02707223442013c02b004e3222034c03900ae06e4022803b00d201ae03c8a9700d602b2034c045092200e402b81a7006e0e94100803b006a2a4c03492430bee089430085fb03d6216c75990711b9e2bec93a406995260e542e24057808a036c01c82010a5a424c02b81a100d203b437f8a9305720b2c2e240ed834204ac092820100f23fe4839829304e501a60b0805781b600dc61d8fc30c963f1402b835f00d1015e06d8201038a05dc01b817b15ae424c01d803500ae0a248fc84571115015e10080db18763f0c32584d1038a05dc01b817b15ae14b4022803b006a0b445ac82cb066a015c004914301da1c7c41380c881db424c29685051b161134445405782f2044a01cc0db0402011401b80ed06ea07241af83a5007242940d487ed051900e606d80ed06ea05a410081c303d200dc0e486cd0da60d7c1ad91ff0c8213442548039049a06bc3cf84af00ae0ef20d7c6410c923f9449f41a981b603b41ba8169006e06a48ac80388353036c0768045040200dc87881c302ee42442488af306ca241a076c16101d9064e10085e907b903b607680370d9a1b4c0968193034b1c0c0dd419381da068c01b86cd0da604ac06d812d00620804823821d02be17142c685f70bf63e6c3318fa081db036c01b812d0d1e01a65e3806881b700dc29886d70da21b2c0d48345035e03b40dd8531008a00dc38181930046411c852862301b640b20c9c045092206940958037024a1b5c2988201007600d47658821036e0cbc0f18c9d14ca362c0c941b78e0600dc36586d10402011412e85c510b60a443c7870481db06bc0d2812b006e3bbc09281a90dae00d402285310da20d1436582010d76062c1af80ed214a07dc3bd8ff9193a362c154851b09fa15620d7c1a9006e1b5c0228201109232b4883864b1a6606ba0d4c03b008a2c4410081b7038200dc36886cb056e16340d48a35037a188c6b682ff0afa48ec13a802d0b8906f601b86d702db01140b641bb846a146a0dbc03b008a2c4451a80370dae0d6c0d7cec902db1244064ca110bfa2fdc62e4037808a00dc064803b035e06dc0de816d03ea209a0b6c1af036e06f40b68a90836f05b406141af835e05b401d8037019247643708fd50576209c28341af835e06ec01d81b7006a114c7598367120506be37081af0bda068c1a982b8835f1b840d781a3019205b401b82e1018e2a4c2e242e1819205b401b86e11faa0b848394353818e41ca170c1af034617b4139d1f70b8906de5d080c8806f05b406481b7008a00dc1398375024a04ac58d822305c2127a139c045076e00de1398353036e05b4064803b006a47641dc8f9d05920b2c11181ef0ff611547598036877303240db8273045e1b8410082e114de1fb2170c1a3024a04ac7fc82de84e708040db817b212e0e9413982e1038a3abc83943758402070c8ff81e90c963f221a9c1b701923f5492b42e18d5a4712117c71d100906de117909f045e0a4421381b702da00ec01a8eb315950aa60178dff1bbe37b47038c2305520d4a148c52923c63e74426422f836e032401d8fa303eb25446c641b7807600d40db81eb07a21b3c36a8529006a11347ce90bd16aa039c26483b8836f1b540de83a5074e05b401d80351e7a430c5a6416d807600d414883a7074a06dc0b6822f21863acc248837482db06dc14883a703ea0584064803b06b60b847d18201038631fc0b642e1807606dc14883a7104e0e940fa803505c20dd60b0917285c3233c46d8eb2845f00ec1ba81b78e3e0a441d283a703ea032401a822f1faa2cd40db8257089a42f43018726845f0a441d283a703ea058406482bb092247642fb8531261a0a3448388e91ee608ba15dc3d117410a460b0836a845f0b8441141f583ea0e9414881bf23b20e9c1db8161007606fc0d98a3505761cac2bc8575045d0f1e26891428523058447483c703ea0e9c1db8161007600d40288827019a0a4491343c783ea055423041f582c2299c064835b076e07d401d8045146a3e8417d43b78e3e03245d089511e2507d61af80c8826f04ac09b4145907a3ebc46441178e0a13da064c11702c2045c022803b019204040a281f5043a1a9c3568fbd1d6d07d61db8a9081930df408b81bd1faa068c0d783a503760114146863f01921c740fa82de81933b5c09e8a93163203243fd411786fa0144283869b0076045c1d28201008a0df402883610b7e2cfc09e871f11d20cec25182fd03ea003402f828c877f3f9c4ac43bb89d2411c76b43b9857e11ac36c433791d20cdc28343b192b6016a1c1cf0f11d10df60228902838326fc09e802d0b4d045e100810106fa0e0c65682cb008a070408b8a668707011401d8a3507061b6c1db838687071a9c35682fd14cd0df6022803b11920e1a1bac03508ad0dae017838686cb262451689648327064c1b288fe837706e40dd42e18836) (ReplayFast.packedGroup 6 0x4bc16f837f08ba031c0669073047213840aa84391e3e2e8425e86c5030200bc3dc8d4c825f4934026815b029e16d42d88c0704b2042c0868137025e05545d0814d068a0ddc146414d876605320aad24d234d05360fa8537108a0c6209bc1e9034604dc1a2822724e904be0c48085051a23fa086c2b5055e2c944fc85e9031101360ad814f01de0bb4086804c824f3a4c59c81870b821b92054c5e70ac20c743b6404d829e056c176865501520134839411781ea10dc227880d07d21ecc1b3831d1a3a1db45d78fb70b8e345207ac0510545020e22686c90a69011e013837b051e036a010c5ab166a345c64785ef139d00560108015022e12b425280ef008e01f60178266808f00b411f402180fa05a400a8117094a12b407782b52072049c4d6401580fa045c24c80ef0d1e1634010807b135a00b40d981a70072011c8e482b30029008607a828100fa08ec08b847b02d23fac01785e700fa045c25280f5050211ec7f582af0476484424c85ab005e35340b480ef0b1a020c59c812f0c22183c14385d3043a110c92686c7095a12941ba83bd149e00841a3412f822e3fac03e802f050208ec23d80ef1a9604bc26d8864825f134416b408380fa045c25280f5050211ec3478feb055e08ec90884990b5600bc6a681690b1a020c7e585d5080a188c32090bd249a0d2413f8777224a22944b340f58b1a1a3c0778117095a01f407a921102d205347f18023025d05362c6868f022e12b403e85ab094a3fac0a68b590c820dbc2f883bc829b163434780ef022e12b403e80f502d204be25684a506ea0eca07ac02d00f64a6c8718797008e00e400a815301ea193203ec68f0b1a2cfc32681690b1a1a3c0b2921115de28842cc85f3022e12b4252851703f20f4c76b802501de033c0ee818900fa0b4c016818d0451045e3478447022e04bc2c681cb0e4a1a3c2f1860f20a5045e09787250d1e16342ae86130c4a3f9408b86230dae057c064412f8c7a06942d5868f0b1a1c7c1b785e30c422a8433041178b6a193a089c7931a2d04464448ba6821f16ac347810f0e06414408885ef1a1a36e436b83091b8d043e38f810e822308ec347858d20a23f942fa85f707f6188c6e88dd31a1a3dcc0ce8dc9263e22643df410f8d1e146a05fc6190c9d02e62c387cc80fb0a04101828b00fa438a052c24b048a316a02fc33b0686097201bcf4f2399008e01d8021814a015c02f86cd0da6188c3bc83a301720bf401083ff00460e5400982af0232454c2b9882d00d60d0c12e8ada8047188c1d182fd00261ef41a182af146201aa010c6cd0da6188c3bc80a500ae017c1d180b905fa044400986d70e1e40b454b80211f6204bc0ed402180be0e8c81686cd0da6188c3bc805701722a5c0f082fd001a0b4c052805700be0e8c31182fd00261b343698779017202fc0358343105a008c11d862307460bf4009902d05021b5c36986bb006e046430285c3106200bc23d8021022603b205fd153055d02e631182fd002610c41a682af0586454a02fc02507520dc402f40a580762ab41b883a300bf015c39340238c46008c17e800d15e5008e3118023001a0e8c2c8802500be46ec83a40238746188c17d80230c46164402fc4a90ca1015e0128057074602ba02bc623004a4c4201bc58d165100c61a185a5046e00441984025806e08040128531025a1904018917b00ae1b3461d84a30191015e02b8037004a191401c871f0b7d015e01b80250c8a192401c814c806301142484025808a124402b8045006e00ec0128031212e28d456b403180ae00c41008045006e00ec03e805f214a476c356817b074a07143688a351d922a4c0e08a650676087202fc0370c46011438e86430046060c052836c804b015c02280371042009402f91db0aee15cc2e7825f2149017e01280570062080401c8045006e032436986cd034e02e402f88ee81730d44481868f0775017e3488155022d009601880c900ae00dc05c91c100ae06fc01b861d004a00c4100804500760d94263805f02d502e602b81a7037e00dc30e80250062080401c80450d22043c1b08651202a16441b280bf15ed009601b80b90c420094348914a822f045c4ac41458cce097a012c0310072009409488ee804b02e402b8031040200e48238f1f137e1bcc381802502b902e6022882100ae00c41008039006e0acc05c88ef0252008c82389bf1fc619c48528703005a40dc8ed8c9e817300dc349804510423b3402b8031040200e401b8361027a02e40d281e9032e25642b882c500d6284205cc4610191015e0188201008a00dc02b80b913e607dc0bb81b715ae05b40358bdd051a241c01b803100ae080405c81f702ee27cc56b804502da124436b817d212236cc1b240b983d232b436b81c2806300dc09280310dae45241a2837c8063011401c814f025604941008037007600d40c580b9006220840db81bb0a5a3b140e3817d02f2051488192150aee196c8524145868a1aec0a281a9121637946878c1f043636420ddc8210072011401b86d30d9a01ac0d1811709222f74680834f051a22ec47a88fd042623da0dbc037034b1bcc37d81a48173053c0dc9093034206e40958125040200e4022803705da1d7483982931ff20dfc05c9097030642940c940b9a28e2b5c05c87ad0d2225620d7cc5d192a0a94001405f805a017a0d4cd1b1bc6)) (q (ReplayFast.packedGroup 6 0x42c4007817514be0b3c3cc850715e212d43b2825706564514638821f1395007e03a80510502001c01f8001022216c42d5860516ee347468f801f175e170c2e385c90afa345467d8113244217dc044861105d21acc7d840758c0a044401f8075012a00bc5bb8d1d1a3e007c8f6879d0171025603a8007005e346a03ac03f0476288c0008007001e01360178822807f001c00081110b6216ac11d8605007e0134063810b005e37c46888ba51842212c2c28f5f031e01d42e185c9012a0b6c2be8d9301ae187430f86211b2a05046f6410b800200bc6f940c7805e031a076c6050d762d642e183e081d3001c92a8023178d03562da80be818f00fc0008d1110960354063831b1b910356000803f023a009c6f98d11009a001c11d80ef0c0a1aec0128bc707c231ac2e48d92818f047492a837a809b00fc00080ef0502014421b8421146a34446f982a51bb2047417984a106f500fe017803e801f001c007403f800e0004644800f809a05ca003c001000e129c01f800f005e3222007c00f0002001c252803f005e1cca01fc00708f608ec00780ef094e00fc511828100a210bc92d81ae807f003c00384a5094e11ec000823b01de00fc041c051144500fe2a281ed1e6a0c9c140838724b62032007c00f0002001c2528495094e11ec08880ef0c0a00bc0138d111a3a317468f8d19007e34542e385cb01da0a0435d86c11a1e496c5ff8ca5024500fe049876c80733a2474083e717a9003e01780010222003c2a0401d8a562192007c5ab000e4a5487c8b35094a125425385b101de00e42fa84d105ae450c2b782cd083a0024007803f003a045c157403f81de488401f828d22e6043441f403f8a16406201cc5ab000e13441ec4007800e157400087250b6a189492681110b564a1c2a0400781de001c2268126800f00fc2da84e10b6216ac2fa80070c22031c10e83f10986020c36480390a6500fe2d885ab1d26254429940078bea138459a90f91e220f5438f853d0a66047c25e84ed11b9000677881110b6216ac11d80ef1dda403c24b8f6714962e8409a800701aa000401f802f10e2383c35f8e0c807f03bc08580e9167200fc43481371ab60c9c66d410b855e0a34420403f847a20340c7803f005e3852074c0ef1df636549268e93025d00fe0178b131a3d000611d81111de23bb48078497149604d400380d501d2183c3088f6717423a9c1e085b10b6a16ac0858c59000200fa085c10b029a303a01fcba1201e08ec0a6823d101a30446248585007e464c937414d81de04de35f887082170c9c217810a800f2d0c003802f1755035609a80e90c1e18448078ef102223a9c52585b10b5608ec09b823d085e053462e80d517d105363028589041e1d7c3fc810b01aa47b464a410b8c0a2fe435f83e10622170c0858bec826f03a4307861114963bb4006900f1de216c42d5823b026e05340aa802f1851055630280d51c2a151c2e1810b11d105364cd8d1e826f0c9c09b802f17fd04ee49785b905e904de06a850711d2095c497830d042d04d624b8f6714963bb48078111040e03bc5d08ef10b6a04d4017886f10e218d4709413596ce2db41938c0d01aa346a074cef1201e3dcc24b8f6714963bb4004800b01d243e459a8ba10b6216d409a8725118e066c31286130be2480c40488b307661a1a09ac0ef024f219401040e9974204442d885ab0bea493409380e909a20f1c8148a5705ad03a652780e903d20f1c214412f83a2481441a89d710d5049e5d681d8822f48847e585d5101218ba088c15f002a096c061410d886610f4482924d1219042e14e857c818f138425f82e906de13bc10e40a98636058a045c1351911021e0918d19060a29846854021805e021c010825b1b9e25fc12c8172810f00bc7038d170b6216ac11d8605201e3d047b98c23191e11ec2a388550ada170c2e385c90eb615f46ff8d970f823654271846523ca380a010c02f1a2e03bc04382810d460d9c91d8033004245ca043c02f1752381c68b85b5047618146a58f5f0a8211ec2e385c91bfe365c77d924d09c212f46aa808702e5013611d82590b6a16c46038ef1009a021c063860f0c22181422684d509b6153c045802f24fa1ee409d81170151031e0178110810f16d42fa8087095a022c7728612811716d4308851a810f013477885b50b62301c11d80870116031c0ae814c818f022c0a780c703d206c40aa408b8c7e022a063c63f02b60b7c1bf80c720e60554045c02f0b45021e926815b025e0d8c093808705be0dfc22e80c720e605545d0818104660eb40178de2810f049c0978363009a056c0a785b50b62301c12c81e90216043409b815503122e840438085011600bc5484127825e0d8c92685f5009a16d42d885ab029a07a40c2817d02ba2e8409384e102ca0fe42be85d10d8a08644814127830a3a4c24d90e7024e05ba097d24d0bea01342d885b50b5604bc0a681e9030a05745d0816b0ade1384215849b21ce049e1118227024e226493a416b8b6a05340ae8ba103d2061c0be81850b5616c42fa804d02ca0fe42be85d10d8a086447f4165885612f459c415d83d205f492685f5094e0e5c27a84e103ea2f5c1e8414d8b5616c4749924d0bea056c2da82df06fe117406380cd20e608e42708673043a1c7c1cb8e930a0611a476e412fa49a01340ad8ef10b6a16c460385ab0476) (q (ReplayFast.packedGroup 6 0x382401180010d1e16344d24023812e040c70484991a2e03f46478693198e0c3c32780231b7d040e8b780fd81e203b400080fd1c121a3c2c68161134903f67788ded1c0a12240b080fc81e303b404b80f108f603d47b9854081eb166c25e914507b2004423a85750c522cfc0ab805a81e303d40788c8f01fb373c04b849b1a2e041c18e8e0881eb03f4078c11d1a2e23ac2c680970932040a04bc09701ea382425680439a2e010c0788c8e81eb18c48b98d17063a03d204bc0971a2e23ac04b81610321025e04b8dcf1a2e1a3c2c690ed060636fa04bc1051c0605846478485090237b4702859114da025c2fe8dde820b041464781078d1e05846e788b50c3a188c13241058b1a040e08e8d1712fe0c3c6e786fd1b7d03b60af80ec81fb058464740f582c2373a078c56b1a2e0474663830f1b7e008c92a40ed82d218ca074c47b10463f043dc40e38aba073206dc70910ba225a06bc64f0c72006206ac5851c91031e2ce8061018e3bfc0a78606818f04f40f781df13e2408412c8eff0b3a031c0a78754818f04f409c82f703ce077c2e2800104d23e7409e813905f615d40f781df13e200ec2db814f09be2d4a05fc5770ae6021a01cc0390c2900862c78f41004202e652580c2814f0adc043409d8e3a1492010c58f0792002c807869b010e301c2cb809d199e00ec22b80a700420abc85b856305dd008634d858f010e165c603809d199e00ec413900f0b1e3d041e280210d36021c2bc809d149600ec22b80a711d21de410283b2814f027434d858f201e021c2cb8c07199e292c01d8f41056a209c1c3409d8d3600842ff809c80fb0ad403e409d8b1e3d041b5858f0d36021c30882b70792003439580010b1e021c2cc83be8043163c1e480090042166c3f79143028a021a010ca4b0172163c1e283c900160274043803b180e029c26d858f0792002c0438577080600948a0900f08ae113400088390856046413d80b5005e0a3454180bf11860a5c41b8021118102fe5ae81fc814f07e41f58456813b1c74053809d0a4a1aa420140b98b1e0f1401d926103c502761f984d91fb1026e02d8086812b0ce42514089863a1b72043c5bd000216da041ca15085e09f4406407589ba135c23a40718e5e2cda030c0fd0002288202fc02f1909015e14381590b3a1ab4615405389a2039a01cc03907d22e2a025d2a70699011e806858d0e3e497a021cdcf0636323a01fc2bd121900f627c87a6803f000400f402b805e29cc39a401f8d36042400f860f05aa16bc2d4872300b61a24749800f16aa10ac0f481e10bca133c5d3402981ba04a2010c71901c5007e077801f029600840d681a10d362e9c2b7927d098a0b72010c01f01de178200fc4dd01de00840098011161203c43f785b50e46004400f821d001a41e42d48025252a16bc34d91451d262e9c08d806119f9008601087230fde007c10e822d000216a42d78fad0d36450c94a8ba70286104467e402181de1c8c029804f009601548b284610a162ff426f8fb9030641ac34984d7069a0d440f186e1095605f406e82d8803f1bec333809c801f0874749847e800f00cc0a4400184760004003803f001e0084014802b003e16d4017803d144611ec1b283fb017d00f60078029003e16c42da803c80570144217844f068a0a3431f831b1a3a2ffc0c78086805300fc000800f0042007c00381110b6a16ac30280e900520144217844f091600ac308860f0bfe0a1c35d85c3008d00ae07a83e906cd00a6015801f01d2095c010800f007e001c00081110b6a08ec30280bf20a20fec1b280288057007c0748257007e003c0108007022208ec302847b093200a6511862b005e346c68e8c5d1a1634647c7810716de186c3cc8cfb0f82010a010c01f007e08ec014802b00ae24ec23d8a230b6a007c02b909d0bfe00ac0748257001e001c077828100a20324057802121624c6485e8f112372098a02bc0ef004a385c35d803f0052017c11d86051e663cd2015c03f005200ac02f801f000e16ac11d80ef00e20c3c18d8075178e015c0878db900a203b203ac02900e20c6c187800f003e00fc08885b10b6a17fc8e48d4307d22eca038c029001e007c01f85b10b6a08ec03a864f239211ec041807080eb00fc014802b00be003c00f80070b6a16ac11d80ef178e015c038805120a203b405f4071990a0c0c64140298b6a007c2d8800f005200bc01ecd0d18ba0c1418b8d0b00ea343a014c01f00020444017802901aa183c0894029822200bc5bb825719da00f401f800f0052317400f80e91a16040c02f8583000e346c24583c30f321ca403887c10b6a126468c913b0c36041422f8d15096e138c044861106b6026a044c01f000e16d42d58b3521f2074c84e840280bf02e4007801f007e16c42da823b00be025404440b9801e007c00385b501de02fc3279051178e015c06d409588f6288c0288c9506363752044cd3918da0c1418b8d2b1a9201d601191c880bf003c00f80e9005e036a00fc00701de01d4028801f089e202c68d8e111c260a946f191cb064e324a00fc5ab0b62044403a801f01121844307805f00a20a04077800f11d2141c51a830d0a960bd202fc051101a0c9c188842f00be370c1538c1a80bf09c402f855a811301d401f8111004202241f480f481130004003807500a2008400f8281007e08ec07780af2316) (ReplayFast.packedGroup 6 0x3c7c0368c6b129a1b84073824680db0b2c7ce806d048e3f52046c02501de03a40009165206a023402382ab1f3a1134064826081d3183c1d840d78af215ec2ba8385167d032600084db007600d439084d509be2cfc06490531ee61484238844701ae45942ed86af22860a6401c82a1091e05fa06bcc3f0ea2057c0b0822b174e0f9c1f4856f1879032600084df167e136c390860f0aba008428d83eb018b00bc074409f9ffa1d147a2409b80563ee203ec83b01de10ea03dc6bb01ad015e0f49084800b01f456c807d00f608240a980050bd20abc393400584b200ec03d807d09be02fc02b90bd02be054c1048169000a0c543934005817e202408c800480af1144017805680f701f401d802d00f60902002cfa1201a001202bcd670045014e26b85be808f011c029800106c2011c02b813d01f616340329039056a03bc04ad04314cd011e000836100ae0ad419d8001167e02fc02b9039055a0254392924d00ca026c023861320a63cf426d84d522a63d54769853a81371c94077860f043a2c2489b405380a6000459f900d14ce026c02b409580ae40e415a809500a6000459f900d06d5026e15a9039012b03bc0159042806f00dc029c057173a000459f8047089a02fc38f80250092205444d894d056a0ab4029918480d3172c68a4049805e0122023c0470369015e017805700d201240da4069805e058403440498092025438f86df21261a4407786ad00022cfc2c68c07004a0d8458487fe812b1c7c2c686910d96029a024c0370b1a1c7c04a86cb056e026c02481610b1a1a4484590ed0191025602482b5024d012638f858d0d221b3405340378002012200cc03701f100163038005063a0062041ca4b07d501ae34780610f1216642cb806a80ff01944c94069819249541c3402b805601a415681b9055d00ae034812502560804015826b0342068c15a402b812a00ac0d18025010604b4100807f1946031203fc083005e080403f857b018901fe0419177024a04b403282011f7a01fc2248477027e17a4297407f8a0227d462b402b810645dc04a8069025a03b404f91850a5e00942b9857b1f8201fc01540ed856a01a2062c14f01a102560348125025a452455d408382c201a41d082ad00d205ec092820104de41cc149837f174d01a60418125025a04ac100803b005e053c0b08025012a05ec0c189f30c9e327448180690bd2112c14987ad073a23c446c8111049e203204ac14f04020494095809503ee3fe419980691205025648181a3034200940b0814f024a04b4095819f032615ec65190d681070004032807d8076115c037d1f9012d019e04a82fa807f1a6c02b804b00ce00ec4a5807d004a01bc01f855d0ac6103201fc025085a115485e84b3121e209c08f803e80df01f40378025007611b434d80570096019c8ec803b017e115c2b2856304f20de436c407d809600ec8be869b00ae012c033803b153e0414032845680df012c2044067879a0312025c0570d36000402585170bfd012e0b48001009600bc0b0811d1689012e02b869b017e012c033829b00de015c077802f0d3602fc025806718560dc403e8161010501f68e588e880df0afc1a64067800200bc30780ef051a0b24246821101da2b22025c04b00ae0a340b4802116f213ac53e859b0485012e02b869b017e0a6c02540578d3602fc0b480f70002015c033806f005e04745bb8bb106462e8a033c0570d3603dc0008b3f005e183c05f816902c20e0403e91b9066a04745bb8ba306422d6a02bc69b01ee000459f86110c1e03bc05f80670b1a058402b85150262221c03e8c3b015d019e01780fd066a3e74226855d00cd048e0ff82e6823b03bc41f805d117503f607b860f053e0474000802f01de1a6c05f842d06a2113485e80cd0422048c1a280670a122484420891d117a017407e855280cf1b84033412381de476c4f980ae823b03dc30780ef0d3602fc2ae856504f2047439d90c7015d04763708345023903de017803b22fa03dc34d80bf024646e4093c16104cd048e01d894b21bd03de4a5869b01ee124409185bb059103de19a890f09220cd434d8911066a252c34d80f7248e42f41648455221a157403340f7866a10b41a888f5122618d407b4123866a0d4434d842d004a243c48888f5024617ac318803b0dc212cc2ae803e824710b43418717102e2004305811f8bd623d208ec02f00cf019c49140f1872603c2018c6f30061016601d8058813b191404e411b80260a0a028c051012207ec7f6411780a21b0a088c47b11e502960528f6280330c1c18f8c5e800b006400283050c0d043e26d90aa821b22b439c40b99de202e2085c3ab004a0ea2084c995087e214a044c457004500ce0178088801700cc006800b1236399440481e517924342044d23f01122acc68f410784da1a12054c6690b66097a021c6fb1ce215241a5400f80761c8c00080cf02be1a3c26b868909ba1a6c007860f095600042a691551fee24d430380a90e6204a2007c00f02be00bc021400f800216a401d84d70d1207742d78723085a041c2fa800f05ad041e01d84df10c9041620683b28207009444640fd8ed21f92078c17121a503b619b8c70812f00bc011404f8b1a021a001c0030cf60c6c1828d22804703b402180231de21502011c0970086008c24a84bd0ede13c48a2804f05bd008e07880ed0206)))) (q (q (ReplayFast.packedGroup 6 0x540168a6d1a3d00b62d680150c6201640038c5d007233ec002801d006600b48078040805b2ddc018802d092a2632020cd110c622ddc0168ced1a3a16042e48c5d0502346430b80410ee21d5c10a85950fbe344c68a84c107d2008a020cd1116ee006c8c6403383e60c4c6854015800e00145368014805b029412a848f1a0d005600e8059005a07cc4744005a01e001c0088015000a1a6400683ad23b22f7c355851f06d21dfa002c015002216b400683ad06c200247ea81e50ffe001454d40158022001c80780590b5a00e400e83a300660124026810d11b207f481a8f9d00820052024c00d0072403c0038011006613544b684730efd00ee01d8108808b00ec06d40078076001a021c03b059d010601d838c807300ec63540338076403c0038011096a2c2426884dd09b62cfc23c8037002e061c1d784130699005e01d8011002e00ac25a846708c621440be81b30066042c1d786e7083e02f4033841d05e100ce65780cb0699005e01d8011006631ac01c8017129e0d6c79f401780760044019846509362c2400b403980760164008803318d63e748b29145206a136c04b80b300f900ce01d8007096900b66838b45064e029200bc2fd01b1003e09e80030135002e01d91f90111000e0008003001e0d62001c033006e17d4077800f0402000c4b5804105a5000e016803901de033c001803303ba003c100802b005e005c00583731f1a141a005c3a7050200bc05c818b0c0a05f40d58dd313ea11ec0058d951baa37242e58dcc801702e430280431c9234c46188da1001601c2021c0b90c0a010c6d38d39186e002c03940438b26170c20187f4800708040158d8708b2000a01cc2010066003c01b8039039e17942fa8041817e015a016c0ef008200b48c580ad00f241e41ca40418c7e240a01cc02d0bea03bc0008982806f4c6400a403389be00cc05c80ef00022cfc067815f09aa136c008805f08ea1dd44c64033800200cc39284df1dae054c56e86128067057c26d810f005e2634050855d021e136c0af84d5131a00bc0198af706c900ce0778001019d00c624e906a80531a8428740218056134a00cc02b21e1000e001830100be0c841858d20802b113404b40138746051a008c03b00d6004c00884db01610046347801080271a3c00984570023011c008401380de00dc008c0610b3a0052005c58b01a90016004894b006215d4002800b04420062005c0c30016031c01885750ae616740228fbd0022004c7ea834b0472007601d9164802701142b980110076176a008c119055e020404282de800b002401d8ad908ae0012005c005003a004400582210aea15cc08c8013123600ca005c0210022007415780390062163c2ce85af00160b0438e8669043a0f446138ff709ba010c78780dd05c6141a008c01d055e00e4018858f0aea011419480411816004476b868909ba01d41e88cf3005101062c78575000216cc01d917d04920fac26d80c506a9007601d804100920884000858f0aea15cc8be801d1faa411a024c0390556008400f90dd0015008601085be8083008401c82ab0b3a01148b284511f3a08e201cc2b5207200e4022803b012900e60188575008a0ad400682fc806316742bf83a31b0a1b842b9810101822054002907b056a115c07980eb014609dc8ee851d00aa3f6200ec22706820d0c00e83a31cca046c370904f22f9007617e8f0f1f7a004c08a8119073e45f4064400b8aea1c742d990351f561834008857f05f900162ce8009000a163c273808704b20cf480783a3055e041c7a0800b01523c64518400ba2d2462497b40058012001412b801d00160884412826d151215d4047801985f200ca005c01d24fa15bc002825704b200248b4800b09ae0e8c78f8f0f0ce600247d080bf0ef23ef4283804107a2037478484b500322182005c2570ade45a478f805524fa0cf415a82ad017e461484d800b06490076002825905e100360068013007602aa002c009000a002400e80530add007600483fd248200741d18039133e054418e83271f7a017a00ec039133e0c8c3d74009809216740048031009e17c40534009800200bc02480210e3e00247f3858f015e184a004c001005e01242ce802101de16bc4ad8c3900b617dc3c280af004600241e585f5003902be00088330b42150200ac015174d029e4ad8234811b4774471834c8093012434d816900421c7c30985f3010e163c017816100421c7c30980ef0be217cc01891d91e22008c2a0801d0fb601b605d898c8093008438f8049001e2e9a024c61321f20004053858f174e2a840178359050900c6838804e804300c40108001002a145c0248ba6804300c40108ba702be030a010c06d0062008407480bf000200fc40a836102c204f40b382af01a242f4226802f01420982036c031004203a4012860f0e3e00040779165015e2c243578ba700da20541b082f5000e40544d8406d8062000401280ef22ca1abc5d380e90a2e011a018c06d007e1674030802101d2000430780d7011a039c018843514163dc2018c3710061039e000802f0c1e1c7c564834307a61524283408d80da00fc046406d8002167403080210c1e205403682b5006202340b080d880631c7c01885491e1e0f44064c0dd096a2632046c59d00c200ca036c59d00c2205400080250c1e1c7c0779165161208dc81a82f5011a) (ReplayFast.packedGroup 5 0x10f40488903207a00244bb874d1331004e01780010015001e0cc8993087a1e9c3f3874103fe00bc07280b712861c64396898b000e2652008c9950e2e1c6c1968996800f175c1e78006801b137c4c98025008a006c21e8013001a0e8c26e8011003a229a008c4dd12f215543f0878b003a009c3528018801b00bc006843d0026040c012804500221c7420685090aaa1f9c3a084dd11b2241c02e8846801b000400640138206009402280110a3204842aa87e30fce3d743a092d900a200b2006c43d02060094022800d09ba263428c906325b10036014843d020600c45e9800d0fc61f9c0ea8f5d0e8203840488103004a011400d838f00221374117850912ee3e0c00989068063006c1c7801113021374009898d123e14640908091022e075406f4029887a040c0128045002200a426e898d0a3204842aa87e30fce3d7496c898100261d04028890280530044117810300360e3c0088509204600a4016c9770026240a014c35f0a122f4c3f18f5d0fc21e2c38d8103004a011400d838f076a05c496c82b101a61a34099801d004e3d2486a82eb07ea2572013c4dd1355007604e898c8037137c017801100c6256c0054019912225e44d580191e920a544b0401981e243544574017873200a200ac47b00f5001603280370bea1a6c002802b002e14a4293864f000200bc00a809700863dcc0188a070845005e00b80158096000400a83a1000a1a6c0328037037e06ac1008361027a2a4c06680bf01a20aba00bc065006e1a6c00280250a66134405f808d05ad00160028015802a0d7402340158d3600041b04005800200540858005170e00ac10081c302f20064336802500020054032835d017e2cfc35c87771e1a00dc201833f0f36398200ac02b040205ec0e28005038500362208946800f092487b4005805e001400380050056403c0df8011104606cc34d80bf131a12d4006802320ee4c6426882d7002e3d3a006c011007e0e841c1400780ca002a002d00f000e16b40178059000a08ec140801d00220004005800d002a271c2a080a1064e022a00ac0010016450c8a284cd00d9003662e8d110eda347c2479143099a2632002c02f201e006c0088487002a001402c80070b5a0a040068027041e1d6c3e0802d138e150492084bb0aba038c004853d0a7211ec24a84e3168a37e45408a490276320a016c0150b5a0a0400d8007004e0074016403188f603d405d402d8022121c10787610f4200b464491450176297a016c011090e083c3b087a1064e38546fa914501763e3a00dc00500b2001c2d6828118ba403c0088d1f1a22123c5bb801b1a3a1db40898409012618140344015800a)) (q (ReplayFast.packedGroup 4 0xc032888d133227ec3888db7002d00260cc800111aa01740018065111a00bc00584db09be26344cb81210c6e0024341899110361dac1298251041a08444818569133200540af81610f59003600489908017000400184df06b100260018065111a0004003898f09b6137c4c6899706b218dc090851308b6124a000c001033200244cb80030016136c4c68995000e263c0178035111a026400689030076024431b812107361ed440c87530e860652006c0070006002c26d898d04121c84004802f001a000401d80230f8e03343008bc901fe082c29086ab010617343dc400d800e263c00184db131a00244cb802f128600044ca803b0c6e25ea005c00100061544005807f1119002e4ca8999001200ec599802f0012265c003898f0e96262c3da897b101e205c4a1878b1002176448190b51f3a42644bb400989be000a003c4d500050016446809912ee322c7f94003805e002c0cc8005001a26644c9843d03fe00bc01b85f50006223483e87e70e8216d446a805d01c2039405a80b70012250a001c0050b6a00144c98199087a025c00f80370e460034100802b0d36003c0018021174e3f2403b823109e60e2a002c993033210f401789970e32004c46a805d02460d5c01e872d000e02d405b895d131617d44a18009111a001400740098332) (q (ReplayFast.packedGroup 2 0x1944468099005e136c005872120a610b40028011088a027c4c540058006137c4cb84db131a002c3909053085a001440c8001000e263c1ac92ba800b001c4c7865d0012066400088d500ba000c032888d013200bc3a987d50f2a1d0c1f780e503ae12e423e84850009002e4c68007131e265c32e800912ee) (ReplayFast.packedGroup 1 0x6137c000800309b6002c290800c8003001c4c7800309be000446a819900ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33667 : (runProg 6 (evenMask 217) (s33667,get4 s33667 0) p33667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h88 h90 h96 h100 h102 h108 h116 h118
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100) u102 102)
  have good : Claims4 f s33667 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z5846,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6904 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2852 127),(R Z7545 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z5083,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1076,(R Z6182 u82 82),Z1076,Z1076⟩,⟨Z2143,Z7081,Z2143,Z2143⟩,⟨(R (R Z3096 u44 44) u52 52),Z7740,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z406,Z5356,Z406,Z406⟩,⟨(R u26 Z1289 26),Z6478,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2343,(R Z7192 u82 82),Z2343,Z2343⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5660 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1492,(R Z6755 u82 82),Z1492,Z1492⟩,⟨(R u49 Z2546 49),Z7336,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,Z6016,Z948,Z948⟩,⟨Z2022,(R Z6949 u88 88),Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z7578,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z284,(R (R Z5158 u38 38) u102 102),Z284,Z284⟩,⟨Z1092,(R Z6220 u82 82),Z1092,Z1092⟩,⟨Z2169,Z7100,Z2169,Z2169⟩,⟨(R u63 Z3128 63),Z7839,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z5388 u38 38) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1305 26),Z6588,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2377,(R Z7215 u82 82),Z2377,Z2377⟩,(R u127 Z3293 127)⟩,⟨⟨Z702,(R (R Z5728 u32 32) u96 96),Z702,Z702⟩,⟨Z1534,(R Z6794 u88 88),Z1534,Z1534⟩,⟨(R u113 Z2633 113),Z7424,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4790 u38 38) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z973,Z6088,Z973,Z973⟩,⟨Z2050,Z6995,Z2050,Z2050⟩,⟨Z2997,Z7643,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z334 79),Z5204,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1168,(R Z6350 u88 88),Z1168,Z1168⟩,⟨(R u108 Z2219 108),Z7122,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3195⟩,⟨⟨(R u79 Z550 79),(R (R Z5445 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1381,(R Z6710 u118 118),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7240 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3395⟩,⟨⟨Z718,(R (R Z5744 u32 32) u96 96),Z718,Z718⟩,⟨Z1712,Z6822,Z1712,Z1712⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z7497 u88 88),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3697⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4857 u32 32) u96 96),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1025,Z6136,Z1025,Z1025⟩,⟨(R Z2109 u33 33),(R Z7041 u82 82),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z3037 63),Z7677,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z376,(R (R Z5266 u32 32) u96 96),Z376,Z376⟩,⟨Z1198,Z6420,Z1198,Z1198⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z7156 u118 118),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z5601 u32 32) u96 96),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6737,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u108 Z2493 108),(R (R Z7276 u82 82) u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3495⟩,⟨⟨(R u79 Z744 79),(R (R Z5799 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1817 u97 97),Z6870,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2777 u38 38),(R Z7516 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z5865,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1978,(R Z6908 u82 82),Z1978,Z1978⟩,⟨(R Z2882 u52 52),(R Z7551 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5116 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1080,(R Z6190 u82 82),Z1080,Z1080⟩,⟨Z2153,(R Z7085 u88 88),Z2153,Z2153⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7753,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5367 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1293 26),Z6490,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2348,(R Z7201 u82 82),Z2348,Z2348⟩,(R u127 Z3260 127)⟩,⟨⟨Z669,Z5699,Z669,Z669⟩,⟨Z1496,(R (R Z6762 u82 82) u118 118),Z1496,Z1496⟩,⟨(R u49 Z2550 49),Z7379,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z952,Z6028,Z952,Z952⟩,⟨Z2028,(R Z6958 u88 88),Z2028,Z2028⟩,⟨(R u113 Z2955 113),Z7587,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z294,(R (R Z5162 u38 38) u102 102),Z294,Z294⟩,⟨Z1096,(R Z6232 u82 82),Z1096,Z1096⟩,⟨(R u108 Z2176 108),Z7107,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z492,Z5394,Z492,Z492⟩,⟨(R u26 Z1311 26),(R Z6624 u118 118),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2384,(R Z7220 u82 82),Z2384,Z2384⟩,Z3317⟩,⟨⟨Z706,(R (R Z5732 u32 32) u96 96),Z706,Z706⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6799 u88 88),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u116 Z2678 116),(R Z7442 u118 118),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4802 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z981,Z6106,Z981,Z981⟩,⟨Z2066,Z7008,Z2066,Z2066⟩,⟨Z3008,(R Z7650 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5211 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),(R Z6362 u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2235,Z7128,Z2235,Z2235⟩,Z3203⟩,⟨⟨(R u79 Z557 79),(R (R Z5458 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1389,Z6719,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7246 u82 82) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3420⟩,⟨⟨Z722,(R (R Z5748 u32 32) u96 96),Z722,Z722⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),Z6830,(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2707 49),(R Z7502 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3706⟩⟩,⟨⟨⟨Z179,(R (R Z4871 u38 38) u102 102),Z179,Z179⟩,⟨Z1051,Z6146,Z1051,Z1051⟩,⟨Z2121,(R Z7046 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z7690,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z380,(R (R Z5279 u38 38) u102 102),Z380,Z380⟩,⟨(R Z1208 u32 32),Z6436,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2312,Z7169,Z2312,Z2312⟩,(R u63 Z3237 63)⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z5605 u32 32) u96 96),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1468,Z6741,Z1468,Z1468⟩,⟨(R u49 Z2510 49),(R (R Z7288 u82 82) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3510⟩,⟨⟨(R u79 Z748 79),(R (R Z5803 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1831 36),(R Z6884 u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2814 63),(R Z7522 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z5962 u82 82),Z917,Z917⟩,⟨Z2006,(R Z6916 u82 82),Z2006,Z2006⟩,⟨(R u116 Z2902 116),(R (R Z7562 u88 88) u118 118),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z261,(R (R Z5141 u32 32) u96 96),Z261,Z261⟩,⟨Z1084,(R Z6198 u82 82),Z1084,Z1084⟩,⟨(R Z2157 u44 44),(R Z7089 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u116 Z3112 116),(R Z7768 u118 118),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5371 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1297 26),(R Z6526 u118 118),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2354,(R (R Z7205 u82 82) u88 88),Z2354,Z2354⟩,(R u63 Z3265 63)⟩,⟨⟨Z690,(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),Z690,Z690⟩,⟨(R u26 Z1505 26),Z6769,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2575 113),(R Z7400 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z964 u81 81),(R Z6036 u82 82),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u36 Z2036 36),Z6972,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2965,Z7617,Z2965,Z2965⟩⟩,⟨⟨(R Z298 u102 102),Z5174,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1126 u88 88) u118 118),Z6290,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2181,Z7112,Z2181,Z2181⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z510 u90 90),Z5408,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1364,Z6651,Z1364,Z1364⟩,⟨Z2393,(R Z7228 u82 82),Z2393,Z2393⟩,Z3325⟩,⟨⟨Z710,(R (R Z5736 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1551 u90 90),(R Z6805 u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u116 Z2686 116),(R Z7459 u118 118),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4838 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z995 u52 52),Z6118,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R (R Z2079 u100 100) u102 102),Z7021,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z3015 u90 90),Z7659,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z353,(R (R Z5247 u32 32) u96 96),Z353,Z353⟩,⟨Z1183,(R Z6388 u88 88),Z1183,Z1183⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7135 u118 118),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3215⟩,⟨⟨(R u76 Z599 76),(R (R Z5462 u32 32) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1394,(R Z6729 u118 118),Z1394,Z1394⟩,⟨Z2454,(R (R Z7255 u82 82) u118 118),Z2454,Z2454⟩,Z3455⟩,⟨⟨(R u15 Z728 15),(R (R Z5752 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1770 36),Z6841,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2743 113),(R Z7506 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3718⟩⟩,⟨⟨⟨Z194,(R (R Z4875 u38 38) u102 102),Z194,Z194⟩,⟨Z1058,(R Z6162 u118 118),Z1058,Z1058⟩,⟨(R Z2130 u97 97),(R Z7054 u88 88),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u127 Z3062 127),(R Z7703 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z392,(R (R Z5283 u38 38) u102 102),Z392,Z392⟩,⟨Z1274,Z6452,Z1274,Z1274⟩,⟨Z2328,(R Z7177 u82 82),Z2328,Z2328⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5621 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1478,Z6747,Z1478,Z1478⟩,⟨(R u113 Z2525 113),(R Z7308 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3524⟩,⟨⟨(R u79 Z752 79),(R (R Z5809 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1871,Z6890,Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R Z7527 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,Z5978,Z935,Z935⟩,⟨Z2013,(R Z6944 u118 118),Z2013,Z2013⟩,⟨(R u49 Z2926 49),Z7569,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z5145 u32 32) u96 96),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1088,(R Z6208 u82 82),Z1088,Z1088⟩,⟨(R u108 Z2165 108),Z7095,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u108 Z3116 108),Z7802,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5384 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1301 26),Z6556,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2361,(R (R Z7209 u82 82) u88 88),Z2361,Z2361⟩,(R u63 Z3270 63)⟩,⟨⟨Z694,(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),Z694,Z694⟩,⟨Z1510,Z6778,Z1510,Z1510⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7407 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3632⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4773 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z969 u81 81),Z6056,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2040,Z6981,Z2040,Z2040⟩,⟨(R u26 Z2984 26),Z7636,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z309 15),Z5189,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1130,Z6304,Z1130,Z1130⟩,⟨(R Z2212 u44 44),Z7118,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3175⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5432 u32 32) u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1370,Z6672,Z1370,Z1370⟩,⟨(R Z2398 u102 102),(R (R Z7236 u82 82) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3372⟩,⟨⟨Z714,(R (R Z5740 u32 32) u96 96),Z714,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6817,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 Z2695 116),(R Z7489 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3683⟩⟩,⟨⟨⟨Z141,(R (R Z4853 u32 32) u96 96),Z141,Z141⟩,⟨(R u116 Z1006 116),Z6126,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2083,(R Z7036 u118 118),Z2083,Z2083⟩,⟨(R u63 Z3019 63),Z7669,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z369,(R (R Z5261 u32 32) u96 96),Z369,Z369⟩,⟨Z1189,Z6404,Z1189,Z1189⟩,⟨(R u108 Z2280 108),Z7145,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u76 Z603 76),Z5486,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u26 Z1409 26),Z6733,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2478,(R Z7264 u82 82),Z2478,Z2478⟩,Z3467⟩,⟨⟨(R u15 Z737 15),(R (R Z5794 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6862,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2768,(R Z7512 u88 88),Z2768,Z2768⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5062 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1071 u81 81),(R Z6170 u82 82),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2135 u97 97),Z7062,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3092 u44 44) u52 52),Z7717,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z5343 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6462,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2338,(R (R Z7186 u82 82) u118 118),Z2338,Z2338⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5656 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,(R Z6751 u82 82),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z7319 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3546⟩,⟨⟨Z758,(R (R Z5813 u38 38) u102 102),Z758,Z758⟩,⟨Z1911,(R Z6899 u118 118),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z7533 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),Z5849,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6905 u82 82),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2855,(R Z7546 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z5084,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1077,(R Z6184 u82 82),Z1077,Z1077⟩,⟨Z2144,(R Z7082 u88 88),Z2144,Z2144⟩,⟨(R (R Z3097 u44 44) u52 52),Z7747,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5364 u32 32) u38 38) u96 96) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1290 26),Z6480,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2344,(R Z7193 u82 82),Z2344,Z2344⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5661 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1493,(R Z6756 u82 82),Z1493,Z1493⟩,⟨(R u49 Z2547 49),Z7355,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z949,Z6025,Z949,Z949⟩,⟨Z2024,(R Z6952 u88 88),Z2024,Z2024⟩,⟨(R u113 Z2947 113),Z7579,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z285,(R (R Z5159 u38 38) u102 102),Z285,Z285⟩,⟨Z1093,(R (R Z6226 u82 82) u118 118),Z1093,Z1093⟩,⟨(R u108 Z2173 108),Z7101,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u63 Z3139 63)⟩,⟨⟨(R Z481 u12 12),(R (R Z5389 u38 38) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u26 Z1306 26),Z6598,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2378,(R Z7216 u82 82),Z2378,Z2378⟩,(R u127 Z3295 127)⟩,⟨⟨Z703,(R (R Z5729 u32 32) u96 96),Z703,Z703⟩,⟨Z1535,(R Z6795 u88 88),Z1535,Z1535⟩,⟨(R u113 Z2634 113),Z7426,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4791,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z975,Z6098,Z975,Z975⟩,⟨(R Z2054 u38 38),(R Z6999 u118 118),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3002,Z7645,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z335 79),Z5206,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1171,(R Z6354 u88 88),Z1171,Z1171⟩,⟨(R u108 Z2223 108),Z7124,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3196⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1382,Z6713,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7241 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3397⟩,⟨⟨Z719,(R (R Z5745 u32 32) u96 96),Z719,Z719⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6827 u118 118),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨Z2700,(R (R Z7499 u88 88) u118 118),Z2700,Z2700⟩,Z3701⟩⟩,⟨⟨⟨Z173,(R (R Z4858 u32 32) u96 96),Z173,Z173⟩,⟨(R Z1045 u17 17),Z6138,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2110,(R Z7042 u82 82),Z2110,Z2110⟩,⟨(R u127 Z3045 127),Z7684,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z377,(R (R Z5267 u32 32) u96 96),Z377,Z377⟩,⟨Z1201,Z6424,Z1201,Z1201⟩,⟨Z2295,Z7157,Z2295,Z2295⟩,(R Z3229 u118 118)⟩,⟨⟨(R u76 Z608 76),(R (R Z5602 u32 32) u96 96),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1447,Z6738,Z1447,Z1447⟩,⟨(R u108 Z2497 108),(R Z7277 u82 82),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3496⟩,⟨⟨(R u79 Z745 79),(R (R Z5800 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1819 36),Z6873,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2778 u38 38),(R Z7518 u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3849,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z5878,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,(R Z6910 u82 82),Z2001,Z2001⟩,⟨(R Z2884 u52 52),(R Z7553 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z244,(R (R Z5127 u32 32) u96 96),Z244,Z244⟩,⟨Z1081,(R Z6192 u82 82),Z1081,Z1081⟩,⟨Z2154,(R Z7086 u88 88),Z2154,Z2154⟩,⟨(R u116 Z3106 116),Z7755,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5368 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1294 26),Z6492,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2349,(R (R Z7202 u82 82) u88 88),Z2349,Z2349⟩,(R u127 Z3261 127)⟩,⟨⟨Z671,(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),Z671,Z671⟩,⟨Z1497,(R Z6763 u82 82),Z1497,Z1497⟩,⟨(R u49 Z2551 49),Z7382,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z953,Z6030,Z953,Z953⟩,⟨Z2029,Z6959,Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z7596,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5163 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1110,Z6242,Z1110,Z1110⟩,⟨(R u108 Z2177 108),Z7108,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u76 Z496 76),Z5400,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1341,Z6626,Z1341,Z1341⟩,⟨Z2386,(R (R Z7225 u82 82) u118 118),Z2386,Z2386⟩,Z3321⟩,⟨⟨Z707,(R (R Z5733 u32 32) u96 96),Z707,Z707⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6800 u88 88),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u116 Z2680 116),Z7443,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4804 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z982,Z6110,Z982,Z982⟩,⟨Z2076,Z7016,Z2076,Z2076⟩,⟨Z3012,Z7651,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5213 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R Z6366 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,Z7130,Z2241,Z2241⟩,Z3209⟩,⟨⟨(R u76 Z593 76),(R (R Z5459 u32 32) u96 96),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1390,Z6721,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7247 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3451⟩,⟨⟨Z723,(R (R Z5749 u32 32) u96 96),Z723,Z723⟩,⟨(R (R Z1762 u97 97) u100 100),Z6832,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u49 Z2719 49),(R Z7503 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4872 u38 38) u102 102),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1052,Z6148,Z1052,Z1052⟩,⟨Z2122,(R Z7047 u82 82),Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R Z7695 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z383,(R (R Z5280 u38 38) u102 102),Z383,Z383⟩,⟨Z1235,(R Z6442 u118 118),Z1235,Z1235⟩,⟨Z2318,(R Z7172 u118 118),Z2318,Z2318⟩,(R u63 Z3238 63)⟩,⟨⟨(R u76 Z612 76),(R (R Z5606 u32 32) u96 96),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1469,Z6742,Z1469,Z1469⟩,⟨(R u49 Z2515 49),(R Z7289 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3515⟩,⟨⟨(R u79 Z749 79),(R (R Z5805 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z6887 u88 88),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R u63 Z2815 63),(R Z7523 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z5964 u82 82),Z922,Z922⟩,⟨Z2007,(R Z6932 u88 88),Z2007,Z2007⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z7563 u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z5142 u32 32) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1085,(R Z6200 u82 82),Z1085,Z1085⟩,⟨(R Z2159 u44 44),(R Z7091 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u108 Z3113 108),(R Z7780 u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5372 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1298 26),Z6532,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2355,(R (R Z7206 u82 82) u88 88),Z2355,Z2355⟩,(R u63 Z3266 63)⟩,⟨⟨Z691,(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),Z691,Z691⟩,⟨(R u26 Z1506 26),Z6770,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2594,(R Z7401 u88 88),Z2594,Z2594⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4757 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z965 u81 81),(R Z6046 u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u36 Z2037 36),Z6975,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2977,Z7622,Z2977,Z2977⟩⟩,⟨⟨(R Z299 u102 102),Z5177,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z6294 u88 88),(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2182,Z7114,Z2182,Z2182⟩,(R u127 Z3164 127)⟩,⟨⟨Z512,Z5411,Z512,Z512⟩,⟨Z1366,Z6660,Z1366,Z1366⟩,⟨(R Z2395 u102 102),(R Z7229 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3326⟩,⟨⟨Z711,(R (R Z5737 u32 32) u96 96),Z711,Z711⟩,⟨(R (R Z1552 u90 90) u96 96),Z6806,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u116 Z2688 116),(R Z7472 u118 118),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z996 u52 52),Z6120,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R Z2080 u102 102),Z7026,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z3016 u90 90),Z7660,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z354,(R (R Z5249 u38 38) u102 102),Z354,Z354⟩,⟨Z1185,(R (R Z6394 u88 88) u118 118),Z1185,Z1185⟩,⟨(R u108 Z2274 108),Z7136,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3216⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z5463 u32 32) u96 96),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u26 Z1396 26),Z6730,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R Z2475 u44 44),(R Z7256 u82 82),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3456⟩,⟨⟨(R u15 Z731 15),(R (R Z5789 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1785,Z6842,Z1785,Z1785⟩,⟨(R u113 Z2744 113),(R Z7508 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4876,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,(R Z6164 u118 118),Z1063,Z1063⟩,⟨(R Z2131 u97 97),Z7057,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u127 Z3063 127),Z7704,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z394,Z5297,Z394,Z394⟩,⟨Z1277,Z6454,Z1277,Z1277⟩,⟨Z2329,(R Z7178 u82 82),Z2329,Z2329⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5623 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1479,(R Z6748 u82 82),Z1479,Z1479⟩,⟨(R u113 Z2526 113),(R Z7310 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3525⟩,⟨⟨(R u79 Z753 79),(R (R Z5810 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6891,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z7529 u88 88) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u17 17),Z5982,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2015,(R Z6946 u88 88),Z2015,Z2015⟩,⟨(R u49 Z2932 49),Z7571,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z275,(R (R Z5146 u32 32) u96 96),Z275,Z275⟩,⟨Z1089,(R Z6210 u82 82),Z1089,Z1089⟩,⟨(R u108 Z2166 108),Z7096,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7822,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z455,(R (R Z5385 u38 38) u102 102),Z455,Z455⟩,⟨(R u26 Z1302 26),(R Z6562 u118 118),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2364,(R (R Z7211 u82 82) u88 88),Z2364,Z2364⟩,(R u63 Z3272 63)⟩,⟨⟨Z695,(R (R Z5725 u32 32) u96 96),Z695,Z695⟩,⟨(R u26 Z1517 26),(R Z6779 u88 88),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7409 u88 88) u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3633⟩⟩,⟨⟨⟨Z88,(R (R Z4775 u38 38) u102 102),Z88,Z88⟩,⟨Z970,Z6062,Z970,Z970⟩,⟨(R u36 Z2047 36),(R Z6990 u118 118),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2986,Z7639,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5197 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1153,Z6310,Z1153,Z1153⟩,⟨(R Z2214 u44 44),Z7119,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3177⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5434 u38 38) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1371,(R Z6696 u118 118),Z1371,Z1371⟩,⟨(R Z2399 u102 102),(R Z7237 u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3375⟩,⟨⟨Z715,(R (R Z5741 u32 32) u96 96),Z715,Z715⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6818,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z7490 u88 88),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3684⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z4854 u32 32) u96 96),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R u116 Z1016 116),Z6128,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2084,(R Z7037 u82 82),Z2084,Z2084⟩,⟨(R u63 Z3023 63),(R Z7671 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z372,(R (R Z5262 u32 32) u96 96),Z372,Z372⟩,⟨Z1192,Z6406,Z1192,Z1192⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7150 u118 118),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R Z5587 u32 32) u96 96),(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u76 Z1428 76),(R Z6734 u88 88),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2479 u44 44),(R (R Z7270 u82 82) u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3488⟩,⟨⟨(R u15 Z741 15),(R (R Z5796 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6865,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2774 u38 38),(R Z7513 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5064 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1072 u81 81),(R Z6174 u82 82),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2136,Z7067,Z2136,Z2136⟩,⟨(R Z3093 u52 52),Z7729,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z403 u88 88),Z5345,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6464,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2340,(R (R Z7188 u82 82) u88 88),Z2340,Z2340⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z5657 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1483,(R Z6752 u82 82),Z1483,Z1483⟩,⟨(R u113 Z2534 113),Z7331,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3547⟩,⟨⟨(R u15 Z760 15),(R (R Z5816 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,Z6900,Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R (R Z7537 u88 88) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),Z5851,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1923 u97 97),(R Z6906 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2859,(R Z7548 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z5087,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1078,(R Z6186 u82 82),Z1078,Z1078⟩,⟨Z2145,(R Z7083 u88 88),Z2145,Z2145⟩,⟨(R u116 Z3099 116),Z7748,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5365 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1291 26),(R Z6486 u118 118),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2345,(R Z7195 u82 82),Z2345,Z2345⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5662 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1494,(R Z6757 u82 82),Z1494,Z1494⟩,⟨(R u49 Z2548 49),Z7356,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z950,Z6026,Z950,Z950⟩,⟨Z2025,(R Z6955 u88 88),Z2025,Z2025⟩,⟨(R u113 Z2952 113),Z7581,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z287,(R (R Z5160 u38 38) u102 102),Z287,Z287⟩,⟨Z1094,(R (R Z6228 u82 82) u118 118),Z1094,Z1094⟩,⟨(R u108 Z2174 108),(R Z7105 u118 118),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u76 Z486 76),Z5390,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u26 Z1307 26),Z6600,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2380,(R Z7217 u82 82),Z2380,Z2380⟩,(R u127 Z3298 127)⟩,⟨⟨Z704,(R (R Z5730 u32 32) u96 96),Z704,Z704⟩,⟨Z1536,(R Z6796 u88 88),Z1536,Z1536⟩,⟨(R u113 Z2635 113),Z7427,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z976,(R Z6102 u82 82),Z976,Z976⟩,⟨Z2064,Z7000,Z2064,Z2064⟩,⟨Z3003,Z7646,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z340 79),Z5209,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1174,(R Z6356 u88 88),Z1174,Z1174⟩,⟨(R u108 Z2224 108),(R Z7126 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3197⟩,⟨⟨(R u79 Z555 79),(R (R Z5456 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1387,(R Z6714 u82 82),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7242 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3399⟩,⟨⟨Z720,(R (R Z5746 u32 32) u96 96),Z720,Z720⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),Z6828,(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2705 49),(R Z7500 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3703⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4868 u38 38) u102 102),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1046 u17 17),Z6140,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2115,(R Z7043 u82 82),Z2115,Z2115⟩,⟨(R u127 Z3049 127),(R Z7687 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z378,(R (R Z5277 u38 38) u102 102),Z378,Z378⟩,⟨(R Z1204 u32 32),Z6428,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2300,Z7159,Z2300,Z2300⟩,(R u63 Z3233 63)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R (R Z5603 u32 32) u96 96),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1452,Z6739,Z1452,Z1452⟩,⟨(R u108 Z2498 108),(R (R Z7281 u82 82) u118 118),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3498⟩,⟨⟨(R u79 Z746 79),(R (R Z5801 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1822 36),Z6880,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2779 u38 38),(R (R Z7520 u88 88) u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z875 26),Z5958,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2002,(R Z6913 u82 82),Z2002,Z2002⟩,⟨(R Z2885 u52 52),(R (R Z7555 u88 88) u118 118),(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z247,(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102),Z247,Z247⟩,⟨Z1082,(R Z6194 u82 82),Z1082,Z1082⟩,⟨Z2155,(R Z7087 u88 88),Z2155,Z2155⟩,⟨(R u116 Z3108 116),Z7758,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5369 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1295 26),Z6494,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2351,(R (R Z7203 u82 82) u88 88),Z2351,Z2351⟩,(R u127 Z3263 127)⟩,⟨⟨Z688,(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),Z688,Z688⟩,⟨Z1499,(R Z6765 u88 88),Z1499,Z1499⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7387,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z960,Z6032,Z960,Z960⟩,⟨Z2030,Z6970,Z2030,Z2030⟩,⟨(R u113 Z2958 113),Z7604,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5164 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z6246,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u108 Z2178 108),Z7109,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u76 Z498 76),Z5401,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1343,Z6628,Z1343,Z1343⟩,⟨Z2387,(R Z7226 u82 82),Z2387,Z2387⟩,Z3323⟩,⟨⟨Z708,(R (R Z5734 u32 32) u96 96),Z708,Z708⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6802 u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u116 Z2682 116),Z7446,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4827 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z984,(R Z6114 u88 88),Z984,Z984⟩,⟨(R (R Z2077 u100 100) u102 102),Z7018,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z3013 u90 90),Z7653,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5236 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),(R Z6372 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2269 108),Z7131,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3210⟩,⟨⟨(R u76 Z594 76),(R (R Z5460 u32 32) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1392,Z6725,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7248 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3452⟩,⟨⟨(R u15 Z726 15),(R (R Z5750 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6837 u118 118),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2738 113),(R Z7504 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4873 u38 38) u102 102),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1053,Z6154,Z1053,Z1053⟩,⟨Z2125,(R (R Z7051 u82 82) u118 118),Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z7696,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z386,(R (R Z5281 u38 38) u102 102),Z386,Z386⟩,⟨(R u26 Z1236 26),Z6446,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2326,(R (R Z7174 u82 82) u88 88),Z2326,Z2326⟩,(R u63 Z3241 63)⟩,⟨⟨Z618,(R (R Z5607 u32 32) u96 96),Z618,Z618⟩,⟨Z1470,Z6744,Z1470,Z1470⟩,⟨(R u49 Z2518 49),(R (R Z7292 u82 82) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3517⟩,⟨⟨(R u79 Z750 79),(R (R Z5807 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6888,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u63 Z2823 63),(R Z7524 u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3861,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z924,Z5970,Z924,Z924⟩,⟨Z2009,Z6935,Z2009,Z2009⟩,⟨Z2912,(R (R Z7566 u88 88) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z5143 u32 32) u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1086,(R Z6202 u82 82),Z1086,Z1086⟩,⟨(R u108 Z2163 108),(R (R Z7093 u88 88) u118 118),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7781,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5382 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1299 26),Z6534,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2358,(R (R Z7207 u82 82) u88 88),Z2358,Z2358⟩,(R u63 Z3267 63)⟩,⟨⟨Z692,(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),Z692,Z692⟩,⟨(R u26 Z1507 26),Z6772,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2610 49),(R Z7402 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4759 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z966 u81 81),Z6050,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2038,Z6978,Z2038,Z2038⟩,⟨(R u26 Z2978 26),Z7629,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z300,Z5183,Z300,Z300⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z6298,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2187,(R Z7116 u118 118),Z2187,Z2187⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z529 15),Z5412,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1367,(R Z6668 u118 118),Z1367,Z1367⟩,⟨(R Z2396 u102 102),(R Z7231 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3352⟩,⟨⟨Z712,(R (R Z5738 u32 32) u96 96),Z712,Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6807,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 Z2691 116),Z7473,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4851 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1004,Z6122,Z1004,Z1004⟩,⟨(R Z2081 u100 100),(R Z7032 u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3017 u90 90),Z7666,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z365,(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102),Z365,Z365⟩,⟨Z1186,(R Z6398 u88 88),Z1186,Z1186⟩,⟨(R u108 (R u76 Z2275 76) 108),Z7138,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3219⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z5473 u38 38) u102 102),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u26 Z1398 26),(R Z6731 u82 82),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2476 u44 44),(R Z7258 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3458⟩,⟨⟨(R u15 Z732 15),(R (R Z5791 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1809,Z6847,Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R (R Z7510 u88 88) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4886,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1064,Z6166,Z1064,Z1064⟩,⟨(R Z2133 u97 97),Z7058,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3068,(R Z7710 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z397,(R (R Z5316 u32 32) u96 96),Z397,Z397⟩,⟨Z1280,Z6456,Z1280,Z1280⟩,⟨Z2330,(R Z7181 u82 82),Z2330,Z2330⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z634 15),Z5635,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,(R Z6749 u82 82),Z1480,Z1480⟩,⟨(R u113 Z2527 113),(R Z7313 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3536⟩,⟨⟨(R u79 Z754 79),(R (R Z5811 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6895,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u127 Z2840 127),(R Z7530 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u17 17),Z5984,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2016,(R Z6947 u88 88),Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R Z7576 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z276,(R (R Z5147 u32 32) u96 96),Z276,Z276⟩,⟨Z1090,(R Z6212 u82 82),Z1090,Z1090⟩,⟨Z2167,Z7097,Z2167,Z2167⟩,⟨Z3124,Z7829,Z3124,Z3124⟩⟩,⟨⟨Z459,(R (R Z5386 u38 38) u102 102),Z459,Z459⟩,⟨(R u26 Z1303 26),Z6566,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2367,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2367,Z2367⟩,(R u127 Z3291 127)⟩,⟨⟨Z696,(R (R Z5726 u32 32) u96 96),Z696,Z696⟩,⟨(R u26 Z1518 26),(R Z6791 u118 118),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7422,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4781,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z971,Z6076,Z971,Z971⟩,⟨(R u36 Z2048 36),Z6992,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2992,(R Z7641 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5199 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1155,Z6336,Z1155,Z1155⟩,⟨(R u108 Z2217 108),Z7120,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3186⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5436,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1375,Z6698,Z1375,Z1375⟩,⟨(R Z2400 u102 102),(R Z7238 u82 82),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3378⟩,⟨⟨Z716,(R (R Z5742 u32 32) u96 96),Z716,Z716⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6819,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7491 u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3686⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4855 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6130,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2107 u33 33),(R (R Z7039 u82 82) u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z3024 63),Z7672,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z373,(R (R Z5264 u32 32) u96 96),Z373,Z373⟩,⟨Z1194,Z6410,Z1194,Z1194⟩,⟨(R u108 (R u76 Z2284 76) 108),Z7151,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,Z3226⟩,⟨⟨(R u76 Z605 76),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1430 76),Z6735,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2491 108),(R Z7271 u82 82),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3489⟩,⟨⟨(R u79 Z742 79),(R (R Z5797 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6867 u118 118),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2775,(R Z7514 u88 88),Z2775,Z2775⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5077 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1074 u81 81),(R Z6176 u82 82),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2141,Z7071,Z2141,Z2141⟩,⟨(R Z3094 u44 44),(R Z7732 u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z5352 u32 32) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6468,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2341,(R Z7190 u82 82),Z2341,Z2341⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5658 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1490,(R Z6753 u82 82),Z1490,Z1490⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7333,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3550⟩,⟨⟨(R u15 Z762 15),Z5820,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6902 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2849 127),(R Z7538 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3845,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u79 (R u76 Z789 76) 79),Z5858,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1977,(R Z6907 u82 82),Z1977,Z1977⟩,⟨Z2875,(R (R Z7550 u88 88) u118 118),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5091 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1079,(R Z6188 u82 82),Z1079,Z1079⟩,⟨Z2146,(R Z7084 u88 88),Z2146,Z2146⟩,⟨(R u108 Z3100 108),(R Z7752 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5366 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1292 26),(R Z6488 u118 118),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2347,(R (R Z7200 u82 82) u118 118),Z2347,Z2347⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z660 79),(R (R Z5673 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1495,(R Z6760 u82 82),Z1495,Z1495⟩,⟨(R u49 Z2549 49),Z7361,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z951,Z6027,Z951,Z951⟩,⟨Z2027,(R (R Z6957 u88 88) u118 118),Z2027,Z2027⟩,⟨(R u113 Z2953 113),(R Z7586 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z290,(R (R Z5161 u38 38) u102 102),Z290,Z290⟩,⟨Z1095,(R Z6230 u82 82),Z1095,Z1095⟩,⟨(R u108 Z2175 108),Z7106,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u76 Z489 76),Z5393,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u26 Z1308 26),Z6616,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2381,(R Z7218 u82 82),Z2381,Z2381⟩,(R Z3316 u96 96)⟩,⟨⟨Z705,(R (R Z5731 u32 32) u96 96),Z705,Z705⟩,⟨Z1546,(R Z6797 u88 88),Z1546,Z1546⟩,⟨(R u113 Z2636 113),(R Z7432 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4796,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z978,(R Z6104 u82 82),Z978,Z978⟩,⟨Z2065,(R Z7007 u118 118),Z2065,Z2065⟩,⟨Z3005,Z7648,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z341 79),Z5210,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R Z6358 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2231,Z7127,Z2231,Z2231⟩,Z3200⟩,⟨⟨(R u79 Z556 79),(R (R Z5457 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1388,(R Z6717 u88 88),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7244 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3418⟩,⟨⟨Z721,(R (R Z5747 u32 32) u96 96),Z721,Z721⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6829,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R u49 Z2706 49),(R Z7501 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4869 u38 38) u102 102),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1048 u17 17),Z6144,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2116,(R Z7044 u82 82),Z2116,Z2116⟩,⟨(R u127 Z3050 127),Z7688,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z379,(R (R Z5278 u38 38) u102 102),Z379,Z379⟩,⟨Z1205,Z6434,Z1205,Z1205⟩,⟨Z2301,Z7162,Z2301,Z2301⟩,(R u63 Z3234 63)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z5604 u32 32) u96 96),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1466,Z6740,Z1466,Z1466⟩,⟨Z2504,(R Z7282 u82 82),Z2504,Z2504⟩,Z3501⟩,⟨⟨(R u79 Z747 79),(R (R Z5802 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1825 36),(R Z6883 u118 118),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2806,(R Z7521 u88 88),Z2806,Z2806⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u17 17),Z5960,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z2004,(R (R Z6915 u82 82) u118 118),Z2004,Z2004⟩,⟨(R u116 Z2891 116),(R Z7556 u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z258,(R (R Z5140 u32 32) u96 96),Z258,Z258⟩,⟨Z1083,(R Z6196 u82 82),Z1083,Z1083⟩,⟨Z2156,(R Z7088 u88 88),Z2156,Z2156⟩,⟨(R u116 (R u108 Z3111 108) 116),Z7765,(R u116 (R u108 Z3111 108) 116),(R u116 (R u108 Z3111 108) 116)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5370 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1296 26),Z6518,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2352,(R (R Z7204 u82 82) u88 88),Z2352,Z2352⟩,Z3264⟩,⟨⟨Z689,(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),Z689,Z689⟩,⟨Z1500,Z6767,Z1500,Z1500⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7399 u88 88),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z961,(R Z6034 u82 82),Z961,Z961⟩,⟨(R u36 Z2035 36),Z6971,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2961,Z7611,Z2961,Z2961⟩⟩,⟨⟨(R Z297 u102 102),Z5173,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z6280,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2180,Z7111,Z2180,Z2180⟩,(R u127 Z3162 127)⟩,⟨⟨(R u76 Z500 76),Z5402,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1363,Z6640,Z1363,Z1363⟩,⟨Z2390,(R Z7227 u82 82),Z2390,Z2390⟩,Z3324⟩,⟨⟨Z709,(R (R Z5735 u32 32) u96 96),Z709,Z709⟩,⟨(R Z1550 u96 96),(R (R Z6804 u88 88) u118 118),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u116 Z2684 116),(R Z7451 u118 118),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4832,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z987,(R Z6116 u88 88),Z987,Z987⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z7020 u118 118),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z3014 u90 90),(R Z7658 u118 118),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z349,(R (R Z5238 u38 38) u102 102),Z349,Z349⟩,⟨Z1181,(R Z6380 u88 88),Z1181,Z1181⟩,⟨(R u108 Z2271 108),Z7133,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3213⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z5461 u32 32) u96 96),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1393,Z6727,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7250 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3454⟩,⟨⟨(R u15 Z727 15),(R (R Z5751 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1765,Z6838,Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R Z7505 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3716⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4874 u38 38) u102 102),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1057,Z6156,Z1057,Z1057⟩,⟨Z2128,(R Z7052 u82 82),Z2128,Z2128⟩,⟨(R u127 Z3061 127),Z7698,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z390,(R (R Z5282 u38 38) u102 102),Z390,Z390⟩,⟨Z1273,Z6448,Z1273,Z1273⟩,⟨Z2327,(R Z7176 u82 82),Z2327,Z2327⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z619 15),(R (R Z5618 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,(R Z6746 u118 118),Z1471,Z1471⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7307 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3521⟩,⟨⟨(R u79 Z751 79),(R (R Z5808 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6889,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u63 Z2826 63),(R Z7525 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨Z927,(R Z5974 u88 88),Z927,Z927⟩,⟨Z2010,Z6939,Z2010,Z2010⟩,⟨(R u49 Z2920 49),Z7567,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z5144 u32 32) u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1087,(R Z6204 u82 82),Z1087,Z1087⟩,⟨(R u108 Z2164 108),(R Z7094 u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u116 Z3115 116),Z7793,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5383 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1300 26),Z6538,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2360,(R (R Z7208 u82 82) u88 88),Z2360,Z2360⟩,(R u63 Z3269 63)⟩,⟨⟨Z693,(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),Z693,Z693⟩,⟨Z1509,Z6775,Z1509,Z1509⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7404 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4768,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u81 81),Z6054,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2039,(R Z6980 u118 118),Z2039,Z2039⟩,⟨(R u26 Z2981 26),(R Z7632 u118 118),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z308 15),Z5186,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1129,Z6302,Z1129,Z1129⟩,⟨Z2189,Z7117,Z2189,Z2189⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z531 15),Z5414,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,Z6670,Z1369,Z1369⟩,⟨Z2397,(R Z7234 u82 82),Z2397,Z2397⟩,Z3357⟩,⟨⟨Z713,(R (R Z5739 u32 32) u96 96),Z713,Z713⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6808,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R Z7488 u118 118),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3682⟩⟩,⟨⟨⟨Z139,(R (R Z4852 u32 32) u96 96),Z139,Z139⟩,⟨(R u116 Z1005 116),Z6124,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R (R Z2082 u100 100) u102 102),Z7033,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3018,Z7667,Z3018,Z3018⟩⟩,⟨⟨Z366,(R (R Z5260 u32 32) u96 96),Z366,Z366⟩,⟨Z1188,Z6402,Z1188,Z1188⟩,⟨(R u108 (R u76 Z2278 76) 108),Z7144,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,Z3222⟩,⟨⟨(R u76 Z602 76),(R (R Z5474 u38 38) u102 102),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1403,Z6732,Z1403,Z1403⟩,⟨(R Z2477 u44 44),(R (R Z7263 u82 82) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3460⟩,⟨⟨(R u15 Z735 15),(R (R Z5792 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1810,Z6855,Z1810,Z1810⟩,⟨(R Z2750 u118 118),(R Z7511 u88 88),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4888,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1070 u81 81),Z6168,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2134 u97 97),Z7061,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3071,(R Z7716 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5341 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6458,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2331,(R Z7184 u82 82),Z2331,Z2331⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z645 79),(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,(R (R Z6750 u82 82) u88 88),Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R Z7316 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3538⟩,⟨⟨(R u79 Z757 79),(R (R Z5812 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6897,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u127 Z2841 127),(R Z7532 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z941 u17 17),Z5990,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2019,(R Z6948 u88 88),Z2019,Z2019⟩,⟨(R u113 Z2943 113),Z7577,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z281,(R (R Z5157 u38 38) u102 102),Z281,Z281⟩,⟨Z1091,(R Z6218 u82 82),Z1091,Z1091⟩,⟨Z2168,Z7098,Z2168,Z2168⟩,⟨(R u63 Z3127 63),(R Z7832 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z5387 u38 38) u102 102),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1304 26),Z6568,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2369 u38 38),(R (R Z7214 u82 82) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u127 Z3292 127)⟩,⟨⟨Z697,(R (R Z5727 u32 32) u96 96),Z697,Z697⟩,⟨(R u26 Z1519 26),Z6792,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2632 113),Z7423,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4788 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z972,Z6080,Z972,Z972⟩,⟨(R u36 Z2049 36),Z6994,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2994,Z7642,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z331 79),Z5201,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1167,Z6346,Z1167,Z1167⟩,⟨(R u108 Z2218 108),Z7121,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3194⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5443 u32 32) u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1376,Z6700,Z1376,Z1376⟩,⟨Z2401,(R Z7239 u82 82),Z2401,Z2401⟩,Z3380⟩,⟨⟨Z717,(R (R Z5743 u32 32) u96 96),Z717,Z717⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6821,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R Z7494 u88 88),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3694⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4856 u32 32) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1023,Z6132,Z1023,Z1023⟩,⟨(R Z2108 u33 33),(R Z7040 u82 82),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z3025 63),Z7674,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z375,(R (R Z5265 u32 32) u96 96),Z375,Z375⟩,⟨Z1195,Z6414,Z1195,Z1195⟩,⟨(R u108 (R u76 Z2287 76) 108),Z7154,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5600 u32 32) u96 96),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u76 Z1440 76),Z6736,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u108 Z2492 108),(R Z7274 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3491⟩,⟨⟨(R u79 Z743 79),(R (R Z5798 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6868,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2776 u38 38),(R Z7515 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5079 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1075 u81 81),(R (R Z6178 u82 82) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2142,(R Z7080 u118 118),Z2142,Z2142⟩,⟨(R (R Z3095 u44 44) u52 52),Z7735,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z5354 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1287 u81 81),Z6472,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2342,(R Z7191 u82 82),Z2342,Z2342⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5659 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1491,(R Z6754 u82 82),Z1491,Z1491⟩,⟨Z2541,Z7334,Z2541,Z2541⟩,Z3564⟩,⟨⟨(R u15 Z767 15),Z5843,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z6903 u82 82) u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2850 127),(R Z7539 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33667 ok33667)
