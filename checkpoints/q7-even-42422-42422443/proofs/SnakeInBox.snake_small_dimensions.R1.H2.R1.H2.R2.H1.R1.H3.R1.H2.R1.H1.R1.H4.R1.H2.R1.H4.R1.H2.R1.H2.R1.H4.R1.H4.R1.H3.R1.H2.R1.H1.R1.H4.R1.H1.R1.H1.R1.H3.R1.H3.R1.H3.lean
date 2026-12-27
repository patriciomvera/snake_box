import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s10533 : Store4 := (node (node (node (node (node (lf 90117) (lf 128657491845258) (lf 12080021528) (lf 15838576732)) (node (lf 12013756563) (lf 15772246187) (lf 837764092986343468) (lf 12013756563)) (node (lf 127005338443943) (lf 1007735) (lf 1826908) (lf 127005338443943)) (node (lf 1515577) (lf 3342691) (lf 909804097522712588) (lf 1515577))) (node (node (lf 9740061023700435124228) (lf 130856783569038) (lf 92369446043676) (lf 1062950674377703480)) (node (lf 3959660571) (lf 16175194287) (lf 819754096281436212) (lf 3959660571)) (node (lf 90068884532266470469812234) (lf 8657969217) (lf 909804095508938760) (lf 90068884532266470469812234)) (node (lf 35737953443865) (lf 3539325) (lf 950292) (lf 35737953443865))) (node (node (lf 1946296333) (lf 8389369885) (lf 10469507100) (lf 1946296333)) (node (lf 85837127663781805736280076) (lf 7852679219) (lf 102262634971194) (lf 85837127663781805736280076)) (node (lf 11611234445) (lf 3195157) (lf 753672) (lf 11611234445)) (node (lf 35738222026781) (lf 9297996761853464100880) (lf 828755795293700138) (lf 35738222026781))) (node (node (lf 13892706443) (lf 135255904018598) (lf 95668786282536) (lf 13892706443)) (node (lf 2214830105) (lf 16980599003) (lf 14965932040) (lf 2214830105)) (node (lf 133602945163411) (lf 3350935) (lf 765688905285664780) (lf 133602945163411)) (node (lf 68723570745373) (lf 774711497837576216) (lf 13556596796) (lf 68723570745373)))) (node (node (node (lf 77978150488493595035746308) (lf 5436432397) (lf 12214255640) (lf 97861904072754)) (node (lf 10182836931263069331474) (lf 139104127639725) (lf 11543248940) (lf 10182836931263069331474)) (node (lf 127005875364007) (lf 2105535) (lf 105015709139000) (lf 127005875364007)) (node (lf 35737953558569) (lf 3482023) (lf 76972793937932) (lf 35737953558569))) (node (node (lf 2885804043) (lf 62127843434513) (lf 7600842270470639566876) (lf 129749620490300)) (node (lf 14698127515) (lf 16040911023) (lf 12080119860) (lf 14698127515)) (node (lf 102816082649227) (lf 3219847) (lf 76973598670856) (lf 102816082649227)) (node (lf 94300641405253634983526424) (lf 9663873040) (lf 101166210285606) (lf 94300641405253634983526424))) (node (node (lf 95118293049483) (lf 876645) (lf 113260167282716) (lf 95118293049483)) (node (lf 86441664369572614215221262) (lf 68727597867109) (lf 1135009369001230394) (lf 86441664369572614215221262)) (node (lf 129753983303820) (lf 3522845) (lf 97862038208520) (lf 129753983303820)) (node (lf 68723570860085) (lf 113259361976336) (lf 1062942977796407338) (lf 68723570860085))) (node (node (lf 1187857) (lf 13282196226605860044840) (lf 837761893963087912) (lf 1187857)) (node (lf 4362346521) (lf 16846250203) (lf 122604942393356) (lf 4362346521)) (node (lf 64324987412501) (lf 3506497) (lf 93467883945996) (lf 64324987412501)) (node (lf 1564847) (lf 11274616856) (lf 15838576700) (lf 1564847)))) (node (node (node (lf 1409359877) (lf 7315628113) (lf 524312) (lf 1062947375842738226)) (node (lf 3691192343) (lf 131957302050988) (lf 131952938975276) (lf 3691192343)) (node (lf 1035927981128999046) (lf 2023663) (lf 12818464848) (lf 1035927981128999046)) (node (lf 66524279136297) (lf 3309941) (lf 11945787412) (lf 66524279136297))) (node (node (lf 11476770955) (lf 1794139) (lf 9297969746852769595420) (lf 6980075600)) (node (lf 14698111115) (lf 70926084153425) (lf 131953475846196) (lf 14698111115)) (node (lf 1053944578930204810) (lf 3350935) (lf 93463857414152) (lf 1053944578930204810)) (node (lf 12416614568) (lf 702640711002193936) (lf 97867943788586) (lf 12416614568))) (node (node (lf 94568470126730) (lf 1990891) (lf 1080949680529866780) (lf 94568470126730)) (node (lf 1564833) (lf 8121147447) (lf 16912449600) (lf 1564833)) (node (lf 1071961176664260750) (lf 3309867) (lf 129749620326408) (lf 1071961176664260750)) (node (lf 35738221977645) (lf 9664659472) (lf 11946229810) (lf 35738221977645))) (node (node (lf 87970662170764) (lf 7181262891) (lf 1134999473396121640) (lf 87970662170764)) (node (lf 417827) (lf 68727329366109) (lf 12818448404) (lf 417827)) (node (lf 12349513906) (lf 3162451) (lf 9395994636) (lf 12349513906)) (node (lf 581699) (lf 94562295316504) (lf 13556645962) (lf 581699)))) (node (node (node (lf 11208351879) (lf 61028197556295) (lf 16107044888) (lf 909828285167910968)) (node (lf 18143619751945) (lf 7584210991) (lf 810743594733699118) (lf 18143619751945)) (node (lf 57727112241161) (lf 2105473) (lf 129757338239056) (lf 57727112241161)) (node (lf 66524816023605) (lf 3187075) (lf 655380) (lf 66524816023605))) (node (node (lf 13624369291) (lf 137453853434010) (lf 102265050841116) (lf 129749620686940)) (node (lf 33537050976269) (lf 16175186156) (lf 100063611715638) (lf 33537050976269)) (node (lf 59927477723179) (lf 3293453) (lf 11945787400) (lf 59927477723179)) (node (lf 1126004372998078618) (lf 94567664025616) (lf 11409260586) (lf 1126004372998078618))) (node (node (lf 9731956871) (lf 7047274567) (lf 774711499179786280) (lf 9731956871)) (node (lf 1237135) (lf 13872528070710259515448) (lf 13825409102) (lf 1237135)) (node (lf 100617462112403) (lf 3227955) (lf 129749620588552) (lf 100617462112403)) (node (lf 68723839311917) (lf 819740897712504856) (lf 12348702776) (lf 68723839311917))) (node (node (lf 1812111379) (lf 15906726059) (lf 810742495222071340) (lf 1812111379)) (node (lf 1474732) (lf 114852675792889672121417788) (lf 13557555274) (lf 1474732)) (node (lf 135802102669479) (lf 3318163) (lf 76971183144972) (lf 135802102669479)) (node (lf 129207314800843) (lf 810743593928343576) (lf 753744) (lf 129207314800843))))) (node (node (node (node (lf 155653) (lf 1053962173398212746) (lf 1080962874132037656) (lf 950364)) (node (lf 97866870866067) (lf 1941613) (lf 102266124582956) (lf 97866870866067)) (node (lf 100616656707719) (lf 2105595) (lf 1564776) (lf 100616656707719)) (node (lf 35737953558581) (lf 3211625) (lf 76971988615180) (lf 35737953558581))) (node (node (lf 9740061028098481635332) (lf 1071978770998050958) (lf 9297915703657241051164) (lf 6174588988)) (node (lf 10537361555) (lf 16040943823) (lf 837768491032854580) (lf 10537361555)) (node (lf 96218878664843) (lf 17249050865) (lf 76971316969480) (lf 96218878664843)) (node (lf 66524816023593) (lf 702640708586242064) (lf 5369200660) (lf 66524816023593))) (node (node (lf 3020136461) (lf 1827035) (lf 1080949679992602652) (lf 3020136461)) (node (lf 10738704538) (lf 7718199347) (lf 1135009369000771642) (lf 10738704538)) (node (lf 15906218155) (lf 3293461) (lf 851976) (lf 15906218155)) (node (lf 68723839311931) (lf 9664200720) (lf 93464662868010) (lf 68723839311931))) (node (node (lf 11745222791) (lf 66528037642281) (lf 810740296198815784) (lf 11745222791)) (node (lf 2214830097) (lf 16980598971) (lf 7785144328) (lf 2214830097)) (node (lf 133603213598867) (lf 3408193) (lf 9395404812) (lf 133603213598867)) (node (lf 532543) (lf 810740295393411096) (lf 655420) (lf 532543)))) (node (node (node (lf 1138823) (lf 7315628107) (lf 100063611633688) (lf 97862709379122)) (node (lf 10182836929063844724740) (lf 139104396091565) (lf 94566053576748) (lf 10182836929063844724740)) (node (lf 127005875298439) (lf 2056439) (lf 14965932092) (lf 127005875298439)) (node (lf 35737953558553) (lf 3539313) (lf 76972794019852) (lf 35737953558553))) (node (node (lf 5033517067) (lf 7583965201) (lf 6862999529118679597084) (lf 6980075580)) (node (lf 12550627475) (lf 16040714415) (lf 1080962874132135988) (lf 12550627475)) (node (lf 837765199746654346) (lf 3260675) (lf 163848) (lf 837765199746654346)) (node (lf 101717107974313) (lf 79172890460176) (lf 11140562982) (lf 101717107974313))) (node (node (lf 95118293082253) (lf 876611) (lf 119857237147676) (lf 95118293082253)) (node (lf 1319067) (lf 68727597867061) (lf 13825065024) (lf 1319067)) (node (lf 131403384971407) (lf 3440927) (lf 1062947375842476040) (lf 131403384971407)) (node (lf 33539064438813) (lf 1134986279256768528) (lf 11946033202) (lf 33539064438813))) (node (node (lf 44531361882121) (lf 13282196226605860028456) (lf 9297996775047603634216) (lf 44531361882121)) (node (lf 4362346513) (lf 16846250171) (lf 1062972117002059788) (lf 4362346513)) (node (lf 64325255864341) (lf 3522881) (lf 101164465455116) (lf 64325255864341)) (node (lf 96718788228421268288241696) (lf 92367030124568) (lf 950332) (lf 96718788228421268288241696)))) (node (node (node (lf 1409392645) (lf 6241787917) (lf 8053587992) (lf 1062947375842820146)) (node (lf 5838675991) (lf 138554371817644) (lf 11543707692) (lf 5838675991)) (node (lf 1035927981531652230) (lf 1958111) (lf 14965948496) (lf 1035927981531652230)) (node (lf 66524279136281) (lf 3252619) (lf 12348489748) (lf 66524279136281))) (node (node (lf 13624254603) (lf 51133398278219) (lf 819740898383806492) (lf 7785381968)) (node (lf 14698373275) (lf 13577380161132323242064) (lf 12080578612) (lf 14698373275)) (node (lf 1053944579064422538) (lf 3211529) (lf 93464662720520) (lf 1053944579064422538)) (node (lf 33539064487979) (lf 85771570872336) (lf 11408998442) (lf 33539064487979))) (node (node (lf 94568470151309) (lf 16242262246) (lf 9298239962830412316700) (lf 94568470151309)) (node (lf 1269911) (lf 16577880247) (lf 1135039055815114816) (lf 1269911)) (node (lf 1071961176664227982) (lf 3457325) (lf 111058459639816) (lf 1071961176664227982)) (node (lf 35738221977629) (lf 138548129792016) (lf 11946328114) (lf 35738221977629))) (node (node (lf 9731948684) (lf 16040960235) (lf 131952670539816) (lf 9731948684)) (node (lf 12148121769) (lf 68727329366077) (lf 12819152934) (lf 12148121769)) (node (lf 1499191) (lf 3195219) (lf 9396092940) (lf 1499191)) (node (lf 614467) (lf 11543085080) (lf 13556744266) (lf 614467)))) (node (node (node (lf 91269532598407) (lf 130856783569098) (lf 983064) (lf 909828285973217336)) (node (lf 31337759285257) (lf 16175194347) (lf 98967723868206) (lf 31337759285257)) (node (lf 12416524455) (lf 8658067521) (lf 12818743376) (lf 12416524455)) (node (lf 31339638497305) (lf 3219847) (lf 753684) (lf 31339638497305))) (node (node (lf 13624500363) (lf 1126021967331803290) (lf 8855274910680699322396) (lf 7785480284)) (node (lf 51129237020685) (lf 17181843694) (lf 12214796342) (lf 51129237020685)) (node (lf 59926403964941) (lf 3490065) (lf 12348489736) (lf 59926403964941)) (node (lf 1126004372998013082) (lf 810727102059282448) (lf 11409358890) (lf 1126004372998013082))) (node (node (lf 11745239183) (lf 7047274535) (lf 94569274638376) (lf 11745239183)) (node (lf 1564815) (lf 8389615675) (lf 138553095848026) (lf 1564815)) (node (lf 133603213615283) (lf 3309875) (lf 7785381896) (lf 133603213615283)) (node (lf 68723839311901) (lf 85766202163224) (lf 12348784696) (lf 68723839311901))) (node (node (lf 3422724115) (lf 16040943787) (lf 9297969755648862617644) (lf 3422724115)) (node (lf 1368103) (lf 17181942010) (lf 14966931530) (lf 1368103)) (node (lf 9076653869361651925142) (lf 3514795) (lf 76971988451340) (lf 9076653869361651925142)) (node (lf 128657491869899) (lf 95661806960664) (lf 852048) (lf 128657491869899))))) (node (node (node (node (lf 286725) (lf 6241787979) (lf 98964099989528) (lf 950376)) (node (lf 29139004497941) (lf 7584194605) (lf 837764096744439852) (lf 29139004497941)) (node (lf 127005875314855) (lf 2105591) (lf 1826920) (lf 127005875314855)) (node (lf 31339772813337) (lf 3309929) (lf 76972793921548) (lf 31339772813337))) (node (node (lf 1138699) (lf 7583965263) (lf 94568469331996) (lf 111056043720764)) (node (lf 10537361547) (lf 16040943791) (lf 102266661453876) (lf 10537361547)) (node (lf 129204361732267) (lf 17249042672) (lf 76971988058120) (lf 129204361732267)) (node (lf 66524816023577) (lf 810727101253746704) (lf 6174670868) (lf 66524816023577))) (node (node (lf 80999653353768227677749252) (lf 1827023) (lf 85769960554524) (lf 80999653353768227677749252)) (node (lf 10537353356) (lf 16577880243) (lf 138550948364346) (lf 10537353356)) (node (lf 130303739125901) (lf 3424537) (lf 950280) (lf 130303739125901)) (node (lf 33539064504365) (lf 79172890787856) (lf 1062942977796227114) (lf 33539064504365))) (node (node (lf 13892706439) (lf 13282160193960349040680) (lf 819747495453573160) (lf 13892706439)) (node (lf 4362346525) (lf 16846315739) (lf 7785406472) (lf 4362346525)) (node (lf 1482805) (lf 3440961) (lf 801717702841499660) (lf 1482805)) (node (lf 1564859) (lf 819747494782369816) (lf 753724) (lf 1564859)))) (node (node (node (lf 1204363) (lf 6241738765) (lf 102258876825624) (lf 1062947375842558002)) (node (lf 10182836931262867980292) (lf 138554573168874) (lf 1135001672419377196) (lf 10182836931262867980292)) (node (lf 1035927981531660455) (lf 2056431) (lf 12818448454) (lf 1035927981531660455)) (node (lf 66524816023607) (lf 3178869) (lf 1062926485121892364) (lf 66524816023607))) (node (node (lf 9597722763) (lf 12470512451469747699730) (lf 810733699129049116) (lf 129749620588604)) (node (lf 14698111123) (lf 1974385) (lf 98964100087860) (lf 14698111123)) (node (lf 1053944579064430763) (lf 3285391) (lf 11140382728) (lf 1053944579064430763)) (node (lf 12416630964) (lf 1134986279256260624) (lf 11140644902) (lf 12416630964))) (node (node (lf 85771571798154) (lf 106994141370981130044981282) (lf 131951865233436) (lf 85771571798154)) (node (lf 1319063) (lf 13724918087124272316468) (lf 16107044928) (lf 1319063)) (node (lf 855780147877691534) (lf 3162411) (lf 97864319909896) (lf 855780147877691534)) (node (lf 68723570860077) (lf 119856431841296) (lf 11946049586) (lf 68723570860077))) (node (node (lf 10035389081661512728588) (lf 1925227) (lf 11274813480) (lf 10035389081661512728588)) (node (lf 10805813393) (lf 16846119099) (lf 1564692) (lf 10805813393)) (node (lf 64325524299797) (lf 3547567) (lf 9395732492) (lf 64325524299797)) (node (lf 11806492703664705601568) (lf 819749693805658136) (lf 655430) (lf 11806492703664705601568)))) (node (node (node (lf 2617319431) (lf 7315529741) (lf 138546787123224) (lf 1062947375842918450)) (node (lf 12282159251) (lf 138554573168812) (lf 138550008840236) (lf 12282159251)) (node (lf 1384489) (lf 1958079) (lf 12818546768) (lf 1384489)) (node (lf 35737953542185) (lf 3424633) (lf 491540) (lf 35737953542185))) (node (node (lf 11476787339) (lf 137453853434058) (lf 819740902141902876) (lf 6980075602)) (node (lf 1286173) (lf 13577380161132323209296) (lf 138550545711156) (lf 1286173)) (node (lf 1417261) (lf 3293449) (lf 1062942977795899400) (lf 1417261)) (node (lf 855786745484361882) (lf 9297861653864642740240) (lf 111062083518506) (lf 855786745484361882))) (node (node (lf 3154255887) (lf 7852597349) (lf 1134992876326813724) (lf 3154255887)) (node (lf 1269903) (lf 16577781943) (lf 138546787582016) (lf 1269903)) (node (lf 92487031319405306755432466) (lf 3162419) (lf 6174670856) (lf 92487031319405306755432466)) (node (lf 68723839311925) (lf 1134986279257047056) (lf 12348522552) (lf 68723839311925))) (node (node (lf 10738606222) (lf 16846266603) (lf 11275272232) (lf 10738606222)) (node (lf 1409192) (lf 68727329235005) (lf 12819300408) (lf 1409192)) (node (lf 135802102669491) (lf 3277139) (lf 129751768203276) (lf 135802102669491)) (node (lf 680003) (lf 94566053412888) (lf 129755928952906) (lf 680003)))) (node (node (node (lf 13745036271623) (lf 122059683872910) (lf 6862945485923151052828) (lf 101160573337656)) (node (lf 10330428900450345598996) (lf 16175194343) (lf 95665565204526) (lf 10330428900450345598996)) (node (lf 12349415590) (lf 8658034801) (lf 14966227024) (lf 12349415590)) (node (lf 66524279119913) (lf 3391869) (lf 851988) (lf 66524279119913))) (node (node (lf 7453250302387237781643) (lf 8389369947) (lf 837755300651417628) (lf 7453250302387237781643)) (node (lf 51131384569877) (lf 17181843692) (lf 12482773050) (lf 51131384569877)) (node (lf 59927477723149) (lf 3522833) (lf 491528) (lf 59927477723149)) (node (lf 35738222026805) (lf 98965710602256) (lf 129753781469226) (lf 35738222026805))) (node (node (lf 13892722831) (lf 16040911015) (lf 774711502937882664) (lf 13892722831)) (node (lf 8191210140627507527822) (lf 16980599027) (lf 16107110512) (lf 8191210140627507527822)) (node (lf 133602810945683) (lf 3326259) (lf 129749620686856) (lf 133602810945683)) (node (lf 68723570810925) (lf 10469212184) (lf 12348883000) (lf 68723570810925))) (node (node (lf 5570207763) (lf 16846250187) (lf 819749694476828716) (lf 5570207763)) (node (lf 100617059377319) (lf 16980590828) (lf 1564754) (lf 100617059377319)) (node (lf 9076653869361651826838) (lf 3162467) (lf 1062926485121630220) (lf 9076653869361651826838)) (node (lf 119860593516682) (lf 819754091852234776) (lf 15838576720) (lf 119860593516682))))) (node (node (node (node (lf 155659) (lf 7315529803) (lf 100059853537304) (lf 15838642284)) (node (lf 83417800140907063963435012) (lf 132507057873069) (lf 9297996777246626889772) (lf 83417800140907063963435012)) (node (lf 100617059360903) (lf 2105583) (lf 1564788) (lf 100617059360903)) (node (lf 66524279136309) (lf 3342697) (lf 76973599227916) (lf 66524279136309))) (node (node (lf 2885787659) (lf 5436465169) (lf 774704905868115996) (lf 6174670908)) (node (lf 12550643867) (lf 16040911055) (lf 9297996781644673400884) (lf 12550643867)) (node (lf 102815948431499) (lf 3162371) (lf 1062926485121237000) (lf 102815948431499)) (node (lf 66524279021593) (lf 79169132363792) (lf 93469628776486) (lf 66524279021593))) (node (node (lf 86321394720907) (lf 843877) (lf 1134992876326354972) (lf 86321394720907)) (node (lf 10738704524) (lf 137455464243378) (lf 9298239979323086733370) (lf 10738704524)) (node (lf 15906218125) (lf 3490073) (lf 97861903990792) (lf 15906218125)) (node (lf 33539064504349) (lf 1134986279256588304) (lf 1062942977796309034) (lf 33539064504349))) (node (node (lf 13892968591) (lf 13282196222757368004648) (lf 819747499211669544) (lf 13892968591)) (node (lf 2214797329) (lf 16846315707) (lf 105012756348940) (lf 2214797329)) (node (lf 64325524299827) (lf 3473729) (lf 76971182817292) (lf 64325524299827)) (node (lf 1564855) (lf 92363272028184) (lf 852028) (lf 1564855)))) (node (node (node (lf 9799024774) (lf 7315480589) (lf 1135009369000722456) (lf 97862038454322)) (node (lf 10182836931263069331460) (lf 1135039063399415980) (lf 113261241024556) (lf 10182836931263069331460)) (node (lf 1035923583082487942) (lf 2056383) (lf 111063492853834) (lf 1035923583082487942)) (node (lf 31339772715033) (lf 3195253) (lf 11408850964) (lf 31339772715033))) (node (node (lf 10403029131) (lf 12470512453668770955282) (lf 98966515908636) (lf 6174687312)) (node (lf 12550627467) (lf 62129722695761) (lf 1135006070465888308) (lf 12550627467)) (node (lf 1053937981860438154) (lf 3293443) (lf 11408850952) (lf 1053937981860438154)) (node (lf 12416630952) (lf 6862891436130552741904) (lf 11140726822) (lf 12416630952))) (node (node (lf 94567664820362) (lf 1925351) (lf 138548935098396) (lf 94567664820362)) (node (lf 1319055) (lf 13724936101522781798452) (lf 983104) (lf 1319055)) (node (lf 1071961176664260774) (lf 3244331) (lf 101160438923272) (lf 1071961176664260774)) (node (lf 68723570860061) (lf 131951059927056) (lf 11946131506) (lf 68723570860061))) (node (node (lf 10035389081661512728584) (lf 7315742763) (lf 92367030321192) (lf 10035389081661512728584)) (node (lf 352291) (lf 2072701) (lf 1826836) (lf 352291)) (node (lf 12416622771) (lf 3211591) (lf 9395896332) (lf 12416622771)) (node (lf 11806492703664705568800) (lf 837764092583575576) (lf 671814) (lf 11806492703664705568800)))) (node (node (node (lf 4764803079) (lf 7315628045) (lf 13825064984) (lf 101160439038008)) (node (lf 12282159239) (lf 7584211023) (lf 1135001672419835948) (lf 12282159239)) (node (lf 57728185999399) (lf 9445859000902036996286) (lf 12818645072) (lf 57728185999399)) (node (lf 35737953542169) (lf 3449251) (lf 13556596756) (lf 35737953542169))) (node (node (lf 11476885643) (lf 122060489179290) (lf 837755296893321244) (lf 129749620686930)) (node (lf 33537051025429) (lf 140753663541484) (lf 12214337590) (lf 33537051025429)) (node (lf 33538124898317) (lf 3326217) (lf 93466273333256) (lf 33538124898317)) (node (lf 1126004372998078634) (lf 92368640737296) (lf 11409162282) (lf 1126004372998078634))) (node (node (lf 5301739535) (lf 7852630117) (lf 6715389554328785485864) (lf 5301739535)) (node (lf 1564827) (lf 66528306077753) (lf 131955220676686) (lf 1564827)) (node (lf 102816619602099) (lf 3195187) (lf 7785299976) (lf 102816619602099)) (node (lf 35738221912093) (lf 810733698323546136) (lf 12348686392) (lf 35738221912093))) (node (node (lf 10738606220) (lf 15906726091) (lf 6862999537914772619308) (lf 10738606220)) (node (lf 1474728) (lf 114852675792889672658419772) (lf 1564732) (lf 1474728)) (node (lf 101717107859607) (lf 3342675) (lf 828739302619283468) (lf 101717107859607)) (node (lf 12027736546106338197510) (lf 1135001672419213336) (lf 671824) (lf 12027736546106338197510)))) (node (node (node (lf 22541666230281) (lf 1071978770998050958) (lf 756690503600504860) (lf 101161244426296)) (node (lf 10330428900450345598984) (lf 16175194319) (lf 819754092523339828) (lf 10330428900450345598984)) (node (lf 1400875) (lf 8658034753) (lf 765688905285599240) (lf 1400875)) (node (lf 66524279119897) (lf 3416479) (lf 15838576660) (lf 66524279119897))) (node (node (lf 1155085) (lf 6241869853) (lf 9297996768450533867548) (lf 1155085)) (node (lf 51131384569869) (lf 7852679251) (lf 1080966172667019322) (lf 51131384569869)) (node (lf 1351139265865949196) (lf 3178773) (lf 655368) (lf 1351139265865949196)) (node (lf 35738222026797) (lf 837748699823554576) (lf 11409457194) (lf 35738222026797))) (node (node (lf 11745222795) (lf 16577781927) (lf 9297933724652820332584) (lf 11745222795)) (node (lf 1318945) (lf 16980599019) (lf 12818448392) (lf 1318945)) (node (lf 133603213631667) (lf 3326265) (lf 129750157590536) (lf 133603213631667)) (node (lf 68723570810909) (lf 85769960259608) (lf 12348981304) (lf 68723570810909))) (node (node (lf 5570453523) (lf 16846250155) (lf 819749698234925100) (lf 5570453523)) (node (lf 96218610196615) (lf 17181941996) (lf 1564764) (lf 96218610196615)) (node (lf 9076653868811560468630) (lf 3309923) (lf 76973599145996) (lf 9076653868811560468630)) (node (lf 128656686538890) (lf 98960341893144) (lf 950352) (lf 128656686538890))))))
set_option maxRecDepth 524288 in
private def p10533 : Prog := (q (q (ReplayFast.packedGroup 6 0xa3e139828e854f09cc14841eb854e13c2042c0e9010a074c0f54301866e10c217bc035025d002e00580ed00a10b2e0c8837d05960bda152c48105490bde17b830105b112362c282d70b0d121e019804e8903017c24043ed831a0fb2240c03102990dce1b9847788ee07540de848688ef12040e4848c864f0c9c046437388f60dcc23b450f858201ec0aa44ff82de06e203fc0f100fd0e7e09c839e812f025c27f42db828a0b6a286c05d06d91426018802d02a102a6054823889ff040c0be44f981da016406e43a381ca03ac07483a289e706f40e0842e89e30a8c12944e7806204c226fc18d0316106a1bac145009d0d060b680bd05ea0cb2199c33306810cf61288292865700c409741eb813a0cf40f5407f83e60dd403f832a897309e41474375846611e2196c2bf07220dd2195c32d06550e461c882ce8943090c12281fb84ee07ea245c2ed016606ea242c27703fd11f61408200824f049c05781b4801b0034027447980fe0b0c1174007800e05521bcc27705250dce0e18478869705541ae834a864f0c9c19f434f85ae109a19ac00b009d0996006804c8043008419a8264800306cc00043378326069423e4329849e0a4a133c24f0519096613b839a84330b5c259420b865209920fbc281007604ca0f4c34301190266279848503d2079c04c8189035e142204cc50d09be005c06d83150442139c08a84a10a2e144427885150a36190412c807d057e004412a850f0466082c117837706e60cdc1a78329004600840fb826504ce026402b8219063a0de20f4c4f3090a0c5406d84a1044214540f4820d0a1d1216242848b03d2128618780d70471122e27f820509f107a60f381e903f607f4127800b0225121618a80db044111fe005804c849b096412641ed84ee0a32000c001000604840f68154825707940f4812a8863122c0c5847e8857022c1c882cc880b051c07c43a18382129a1cfc1b304de127a1cec42d0856070c218412b806204aa116c2c300fe08b2091c00f08ca048a1ccc0b305da08e219dc33b03dd028612081cf014105ee04a800f02b205ea1c5c03100a10e260058050870301941b642f9814e06ea175c2e705d6094a155c2ab00ce088216dc031020f09e409740c980c6041c0a940c18192027a050c0a105b60be406040c9868a0322197c01504b60cba091c12302a103f607e814f029a0c4406c817c86a30d0c1a842b580ce0ad2162c1e505890dfe06a8074814b00c402740a38146029400742c585ce06e4162831686f709e4148436985d606ea1a4c05505320de2096c27902590a960a68153054a04c217cc2f906920e821b3c05d04410616190818486770cec1b4435380b6054209fc185027e0d4c1b34361806601421a3c36107150cf61a38368856b0aac0a8406f80de0cf415a432f80120cba1bcc06d05660cf619e838a86db0a7c110436b880a043a1aac1e70c89063e0f484a08313063c0c441e383c60d520fbc1f103ed07be0f181ee824303bc090415581e205520f5c1e303d508b60fa822c86c30db41b5433d86da0cf219dc37b06750d1e1bd8346866f0d8419b435d86c20d72004c37900110ce61bc833886a70e241a9437d873e0e72126c39904990c9e1cc832686e30e641b8424d86fa09321a5c38104990cbe1bf824c81930d2c0644009865e0022195c32b00110c9e1938008845f07d4117429d83ca0a7215ec2430579119e0f2864c84e309c432340c78486031a170c1e905c10d7e0f2835e829f07a40a74235848608d210ec2450439086e122821a84430914110417d83ce05f20bfc1e702fd06de0f281b6836b07940da417b83ce05ea11cc243047108de12182368477090c11d439780ea00640874345872e0d121c8c34307211196031805f001d101e2cd85e507cb02e42b8439583d2016c170434986da0d2214ec2e3036d0a6e14e829b04a506461cb8394831f063c0c883e7031a0f920c8c1a5032611920c7c1a70322068c2034189831e0622213c467088a10f40df842688cf193c24581c10909102e0a380f4837307940dc418f831e06840c58466831f11bc0c784b88313102c1f581890825097e12f825d062d193e0e581d70981193617181b88c9703d41c2c28904a50cd61c28379066906ee0f281ba8c93079417181ba82a707a40a944ad8ad215b409c85748943053c154c2a9054a094a24fc0ef004e0482202c11b02f6044a1fec53b00d615aa0c1c18307fa101424f81a5094110160c5819309590ff60c1840507fa06341ff464781de00ac090434386f20d0a1aac31b03d501de1cc835480e701dc06780728c8b003c04a816102f5190e0a080f48c8300cc0fe463f815202940fe42df85be0b74129439b806607fa1c9c0330401031e1728238818b031406580c686670e6c199437580fa0232170c2a102a50af6170823885730ae418382bc86df0a0401d81fe86bf0bac0db42ff86aa0e641c6415183d20542111c2450556088a17ec2fd06060bfa10fc245043d0016002800302ce0dba1a6c39906990cc6198835e865b0cb41ba41f784b207da1c1c26706530ca41c1436f83660b040aa434f86520dba0a6c1e9029907b61ac818787260d3a04ac097012a003a0c2c1e303d9060e0c18185033e061c2034185830612e40c28412830706640c18197081518f605280a904010abe2f482af0bcd04f609e81390ad1) (q (ReplayFast.packedGroup 6 0xbe04f83f28017027415c8153012203ec04c805900160414081833700e60dac01f840502b2055c04b81a3005e037c03a409f89260694244400b8572024403983290015027604882b901f6026419b807306fe0ca416281128123016408e819d026a11641f0845f08ba034c09a8059033a11640d280e902a60ab403485a903de17741b2834503220cdc0be8457034a03a4048818d013e0274164811880b3016408d81c28143066c1f8405985760e54039837f0572087c01f82db00b2037c07681bb00eb0ae41418135067a02c418c8495084a02842414059857201cc1d4833706fe01d40178059080a05bc041800e83c707540f141c3826a067422d41a3808e003a0cec11501e9066e1fb81c307dd034e18f831b092d008612a8020815b02b411b403d81a600f404a40dd8146030a040c1e7012a003c06e808102fd06560cd81a3032a067420941a38966069c0d183fe82330044010c1190041078601c80ad040504be008812e8397072c0f08437039a111a12cc321082104ee1f183e703320faa092c125027612b20f0c1bf03b210fa09ac2b906fe096409a82bb05260ca413c82eb05ca04d41a341cb83ae07840e584c287bf15cc09b85ba84b30ae403985e30a1a09642f082050bc90f6603d807d0b990eee2bb8619041a187a06dc02f00a101c606880db00e10aee19184310575087e181821e85ab12dc1dd84ce85a70b541698252877f09e412943bb832610421d4c0d101b601d21d0c3a10af10e461c8808c8743189c1068624872f12342bb438f86fe0b921c4c03909090e0e26081cd09a90dd606780c286ab00441a04021802a096c01042eb85d606ea1a9c6010bea08342ba434d815a08e2174c1f103ea17ba055c0ab001d0b161628388859b03cc14942a381aa18fc31e827d85460882139c225091d025e0d5809683fb07fc0fe827d0471043e0878272805f043c01742c5821e13e2140c10f0589037608780dc84d300cc1348484848b09541668383071d043e087850084870944148410f821e13ec121820509c1090e2778505021e13ec10280110a3a144c12a83410a15043e2508243048a19040878211042e13a2087c4eb04261462005c3970016043a003c2c104ae0bcc13782cf071a0d3403b8006825f05ac04d82e8807700ec140812e830b0a5c0c2406580ca003a135c03106e909a6019804f04ee1434148424784d6091c134434b80f60b041a5421f861a0aea042c31f010907261ec8366810b069404241bd85a60d52060c1bd0391017602e821e8127024c060432b8b9606cc2db427f837206d413f832a85b3033c06a80c285870f7c2a682c30aad08ee11d840685a3073c25742858af2189c05d85a2830b0a140c2418d85a2063416c431786160bea13ac4310289066e0cd81a709650106115804084530c5c13a406f88620d4a02bc31d00ae08a414b826300dd053e188814e8467149429182330a41033606980cd0185088e14f821a80cf019c111431783b60bb213ac2ed0a220e82139c27304ea0c5a1cec19f08c50d8e154825304f205421a4c27304f20d4a19dc443067610ec0ed84c6867707041df430183be130a071c227099502de12880e280f302dc03c808c82a70c1418882ba800f06cc0038120828b016c0a9413d84f205142734125827a12b2071c125031d0106071804106910bb61ce8511039210da174c2bf00fa10aa172c0ed01850b2e20c8225082d080613b8200856f0eec180429b81d203ac1d4423b87ea158c05e856c83c70c6c0cc81e306ca0b2c1b1422f80fa0afc11740b185360aea056c0b1015907e615b825303f208ea059c0b305da06e2056c0ad001d0ade17282e904a5093e0a38292809b00cc0264131849e0a42083c143020d04460fb821e81fb00ec23e405f85420b8402f814e80c7018c088405f80be04c2047c14301f901b619d806c81130c3418182b68007023c00180888813070c20e43f5817602fc2ca43ed883e11c40e78468877f070c22943af875e145a054c2e501510d2e078834a8643068c20d42b385660c821bec53b0bba04642d4434786fa0efa0c2c18505670d1c15943df857e0b042a443d985460e4c28a43c5802e00542d643bf877e110209dc5b3027617a209ec137027a16f2072c0e509990c0618083f0877f12f40e5848887770c041f683f48317062c0d283d8862b137c18a81a508110c8619081ee85670c84159434f8bc617fc2fd834f0bad0ec6079829086fb0df421c81bf08490df60eb81c109050a7614e837d08cd039607480e507b90ebe1d781c303b610e21d7c4c50382113a0c5c43503160f7a18ac4df09750c4e18981c303b610f2189c45503821322099c3ab078d00d618a831304f604cc25f803501b90eae1d583b1039e0efa0e4c1c70392111a1d5c1c303b60eba1d3c22709ad0e961d283ab078a067c1d343ab832e06641d543a589660eec0d283a487b30f6c0c683d88a37055c09344bf806e12fa28bc441097a073c268451580ba0872269c2250891025e04b817a897f09ec099444389a6110c0e784be86d70dac08e4355812e0d52288c1bd03a6075421f4337819a0cda266c41101c21102042c09301090c1e26682250995097e18a830d06260c1c12f402f805e00b406e425f84be044a1bfc0cb06fd13c615082a68903065c2594431861a0c1c17d437d815e04ba19bc0d900e9) (ReplayFast.packedGroup 6 0x46c039803f00960a0c0a3840502de034c0a2837f066e09fc172836100ba036c06f8347001601a42f185ab0a7a17ac2f3859500ea0c1c0088021056204fa025c0730236012c079816f06fe016c13f82e500d20d1c067405b81e6046c02d8145054a0c3427f404b81f20dfc039811b00d2012c0a082fd01ba0164067c0cf0bc503760dd830b06060c3413081b4819f0abc2f385950b5614f42f580110041032e06a84bf0221032608d81410299030631a8589042e18da05fc4d3089901fe1af807e803f007c25c409782d6086204ac295026205fa03fc09704a501d61398490807b0a6c01e80e70785018e2fe85e30b6e04e40c8403d8536104201cc07f089e08f4225402b80560a2c001402b80060a1c01e82cd0056050c01c848b081606240d785db0386018a015c03d0286000c14382d30072055c0158094807300f40018287059a102c060821f00ea00e403f80be807308e41a6823500720e040ff40bf875e071c1d940758bca02fc03a40c1807a000c14382cd08160312031c3cd047a0f4a01ec283007a018c0a380c1038d018e07283bd07a2018c0f183c280c7018c1e540bf83a617e2033c2c5066900660338018800f04e40034043808611da047c27b011d02de07680dc8157056c05540af825208740ae8060813b178c2b781370b6d010e0e881c503ba130a020c1ef0309007e13c829d0259000e00f80030262090c32582948007000c04e8165003e090c08d816f07620dec136827702520ba403285af0bf601042e585990bfe096c09a4003803e03d400f809d052209dc0b8824302520194001805307420eec05782b7031602fc0218582815f055c21383970be208342fc4003822a059405a853f0bda16642eb80170022026c001409d803e03e2047c14b05ed02061dc822b0921010619585e2803f007c01ec1470189007e02080f7028e010400f8171011e099c01e80e90b2617542b585dd017206542108157021a0df201ec153007a0564040408f82ca051c020801f05de03a42c985d50bbe15ac00980b90bba095419685d881030aa40644041803e0204072828301e6007c04e808f0342051c02085d50ad6164c0e78102813b03cc00f828302860274040814e813b0ad403281830bad02060cb8080810b01ac03a4041803e0a0c1d280cf011e065c2598085063a0274020819f034a0fe204ec42d034a0f5a042c4ab034a100a040c5d50bbe05b42c9407f8482057a03ac13307560f040e083b480c70ed41e383ad010a0f5201ec28d04ce054c05b806306c500ae04b81a30216094a00cc21b043a006412f401f803e0a3413c81ed007a06bc0f3818f021e166429f85b70be217dc2fc817902ea00441e2802b00fe172a00fc03d036205bc0f0803d036206bc0a380c502de01d414482d3050606040bb8081070a0974085801f043605f40c68082803f08ec032819b003e076a040c2dd058d01d614482d3028605bc03a8109024d00f608d82010356051c0a1809d03da0a3401e80c50102063c02c85e281030da41af80cb01aa02bc0ba801b0101027614480c505a610c40ce8261070a05440b0817d00ca02742f1420181e606b2087c10f051907be05f828483a715040358570833711440cd81d308890786218819d83aa0984093418f82a607b40948064831b035411081e082fb0184110415f847e136a0a8c15f012900d60fb8034817f02f405f85668047088415183748007000c011401f87ba0ecc226801f0891053e259849b085e12c40be83bc824f0e1416f82c6812b049c04a413b831a178a03ac14f00e90366232815080eb063c0a680d90276119202cc07505da08a402c4075845201d41764065833a0f2411283ce80c3018403241df8442018410041db83b610820e7c4b1039e126a0edc3b708e611840be847483ab0c1418b41d387460aca0bfc2df05f5025604a817e839f0a6415941a1834212c20cfc499093a067c1fd41c78ada178c035853c836b0a040da412f85ae09540974193892a13440df84c48317062c21983db0326111201ec0d9007906660e38197832e06642084197833e065c26741c7896612a40d284008333066420d405780ae10540e6840c83870ff42eb41b586d2094a02bc1d9037e103a00fc01f01ce015a001c3330005046608c84d8834f07ac02e41a184560ef2094c1eb043502ae0db81b9025202aa0cac0910676068413181950982073c26a41a38a3602ac0da41a181220cec1318312833b08ac1d340e381c60f0a0cdc299052e10a20cac3130889043e192810e8323178c2ff85cb0b6e001c2fe418d8b3205b42ff413b82c205fa067c1950276033c0d28480819f0e742374035843a086c15580cf01b200d20c2c6270b0602e42d2417d863a0102059c0fd016607da0b3c311061a0b1c0f5412383d60882064c0c90245054e128828c826b09541a54119844a0612003c167000d034e00582a6812f0b9c04b40a582820292060c0c101a607540ed842e81f708442f240e981f603a2081c0b9085903ee12c81a1034e133a074c46d08ea06941f440d38952077c22040c1889e13440e984b4813f0c5416a409782b606da005c2b90016051c0394091812e024204ec09d013e12a40e384bc813f13cc0e984a4813b11042798438812f0fb40ed81c108d502462118409083d01d616884a280b30304180400b8576002c15c83490525))) (q (q (ReplayFast.packedGroup 6 0x17ac2f380970b290106053809f01d2060400182b9023a041419e83bf05d500de0ec81bf034a132200ec00b0039003625984a9063e0ef424d8055006d000e15d800d00060bf201dc00103590036039800d05f900de075806c8063168416b859c8013002406d402981e603a2013c02b04d1008615c8064803b00ac15c4015800203da009c2ab0076011a004c00909ea000407b811501f20c3c0f2830909ee004c17d80588027034406b80c28013140c27684fd0132045c12d850705ae05ac15f8244800f018410e400583ea01f41934001800a001c00482f304ae004c01882c100960004008816f02ca029406982cf017a0e3403b806700d100260098007000a012c00080110062002405280150366172412a86010682171200ac031000e00140258001002201ec004816500d20d6c1a1808d017a1802009c007000a012c000801100620594009825705e6034c05e83e48027001c002804b00020044018807b0012059417e8027018a023419f837100260bd401c80d30462095411780c080270014018804b000e0004008816500f60024013808d067e01dc03481b30b8e02cc1a940078012181c30182110bfd00162f580050012001c31682130c51001e12b8005007e012c0008011006205940038041003a189a003c215000b00242f48005016a001c2bc82110af5001e004816f000e03ec0314005800a09bc018804b00020044004816504ae0b0403d80f101a602341788021067e004c1268622802707c4311400584ae012c00080110062059406982f10b8602942bd4001801200042a8855f0062012c0b28559017a0bd400280a50a4e004c01b40058012157c025816f02ca0014009c2550ab90006000853c800f05041c54001809600c403d816f02ca0b0c0038557000214a400980b9002a023429b833f06e211e411880fd0aa608342ad400189c61394025803100f605940c0805102aa0d741bb822d008a01ec0aa8359030e0d6c1a1813904de0004067808b011a01e401480e10125014601881b3008b029429b40078062012c0b2825705e600dc179825702de0b0c0188165000e0b3c1c68371008a148c28f8479016608ca022c0a50a6608442984037802602e4069403182de012c00485d3006200dc30482110c1500de0b785cf02de174c02580090062095c108854706aa183a018c6150c1a152c309825500220d0430840058a96154429a82c101a60b3c17f8004804f009c05e80b90b19009e2be80bb0c590086315863b05e618e200ec2f101a5005603d801301720e7c1a8808c8013005407a80e70006005407a811b003a0454004804b02de0ab42a2852f0a7a14e429685430366096c12a806904160d5a00ac1470129002606380f30012005400f8052802b05bc06380f3002a002408d80ef009600440b280b505b2033400d80b7009e00941e282e907b20c9a004c0c70236005408f8009009600440b78031018a03cc11d842500060274156821f036e00840e5832305f500862f5856d004216aa00ac0c70012012c008811b003a00540188003055a15a42df85a7004216da00ac01d023603cc004804b02de005400fc00b011d00561348011009e000c01282bb052609b42d885b50b7e169c078807b058207cc12a832e8013002400a85bb003b03cc0b780ab00ba00dc00f812d043e06e200ac00900e216ea004c04b0022007400480150582181200ec11f009605bc0b285d10bce1814281807b03660f7c0228069016a07a41ad40098bce002400ac16f0ba10026025801102ca01ec0d9815506b60d641a18187003a023405a80bd001200942c5814700a10026025807b002205940aa835b06860d640c38271011a02d403b838d01de0484124824b04da002400b80150132009c2bf8045828e02442054027859e0bbc013824f0b01009e0f6806f06f1007619c834301de004405c8027093e0114043824b003a0022038c14301e9012e050859f018e01fc005804b011e01c203fc0c701e605bc03f84870b32165c102859a80ff000c06280f305760cf419483bf00fe16542958563010a1662063c0c7005603d2063c40b00e5028607280a10b4216540b78565000e031c2b040e5842a085c2d240c7818e02ce0b7836f055602ca063c0a10b2e081c1078566814316842ca816f014202960a080a50256012c32140a18b22001c2c740918096014a02cc05901e6024203ac0750016016a02fc26b0016017a04ac0730055023e0a3800d052901ae06381f8804301ac010405780ae0282033c5e50b9e06cc2dc40438086019c257847b037e129a033c2ef06e607340ec84a280b70ee4113848e808f086c047821c801b00341d4804b081500360a3837f001a0b6c32480f5023a101419b83a903aa00fc141800b0262090c033809500b6044c18c817b008e03941a78075060e0d1c09f40ed80160b2c18381a501d9016e005805a81db0c1c08c84dc81cf0ea402540dd84ee0a4206cc1df03f502ae02e810680df002c015402380460e6a018c07100950036205840500de003409e827900620b8c0558275009d02ae07f81010156094a037c06f0a120a54005804e80df0a84147400d80de003427880d881a70b0403d8390819f09bc090406982d2143a02ec14300ba03d202fc14306f501760a1837b023609e40a182e100be035402e821f09fd01760a180f880b70a4413b81a68097) (ReplayFast.packedGroup 4 0x194004800100260494040400980560374153821a800b000403940038572087c11a823901aa0db41c440018012000401f800d0572087c141805f004e00ac1118053009e02d400e8003004a164c19e803d01620c64202816505f2003c2e086170a9e1874077801700220012007c0e3006e016a006c009001a0134151803303fa008c16c827c801b003c004800101ee05c405780650019003e0048001023a003c032821d0252006401681bc801f0004006c5990bae17ec29f85ff025e17da004c01f00020cdc1bf800d03920e3c007800900520662004c00b0012037c00a8035017e01d418381d701d9005617e8038801f0e3c1bf800d03920bf432080390c3e186c1038620800300040738014801b08e411b830d00660d9c0fe40018002101417e800d009a099423f80ad000e00e401085f8801b0004202801501f2046c0c0803f00920b64066801b0192003c05180830076058409180210276003201bc13f03b2064a01ac5a50c3e18bc2aa8631025e18ca018c39903ee032c11b4023872602a40f58022805f0aac01a401d803a00bc01885eb006200dc16b85e6806300dc001804100ae00c404d854505ae150a01bc0410006010c02b80370705010e07480030082010c0b2809f02e6045415685e70b2a091c1c383310352026c29e40438086)) (q (ReplayFast.packedGroup 2 0x442fc85f70bf609541a085e280030014000836d04460a7c06a800301b20ae2001c38100160d3415e806b011200ac1944001800a000c00282b90002001415d81fb000e031401c40078ae208242f94005800a01941558009005e00c407e821b000e04a40b1816680130034002800100ca00240a4400d800a) (ReplayFast.packedGroup 0 0x42ff853f0b32))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10533 : (runProg 5 (evenMask 217) (s10533,get4 s10533 0) p10533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h76 h82 h88 h94 h96 h98 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u98 Z1846 98) 100) 108)
  have u104 := (R u108 (R u100 (R u98 Z1855 98) 100) 108)
  have u116 := (R u108 (R u100 (R u98 Z1858 98) 100) 108)
  have u68 := (R u108 (R u100 (R u98 Z1859 98) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u106 := (R (R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102) u114 114)
  have u42 := (R u106 Z2136 106)
  have u105 := (R u108 (R u106 (R u98 Z2164 98) 106) 108)
  have u110 := (R u108 (R u106 (R u98 Z2173 98) 106) 108)
  have u122 := (R u108 (R u106 (R u98 Z2176 98) 106) 108)
  have u74 := (R u108 (R u106 (R u98 Z2177 98) 106) 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have good : Claims4 f s10533 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z1922 u97 97) u102 102),(R (R (R Z4975 u48 48) u76 76) u112 112),(R (R (R Z7562 u24 24) u88 88) u110 110)⟩,⟨(R u65 Z449 65),(R u113 Z2745 113),(R Z5352 u96 96),(R u65 Z449 65)⟩,⟨Z950,(R u63 Z3237 63),(R (R (R Z6388 u24 24) u88 88) u110 110),Z950⟩,⟨Z1394,Z3774,(R Z7013 u116 116),Z1394⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z2028 u99 99) u104 104),(R (R Z5069 u48 48) u112 112),(R Z7683 u110 110)⟩,⟨(R u15 Z621 15),(R u127 Z2841 127),(R Z5519 u124 124),(R u15 Z621 15)⟩,⟨Z1048,(R u63 Z3273 63),(R Z6723 u68 68),Z1048⟩,⟨Z1411,Z3879,(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),Z1411⟩⟩,⟨⟨(R u38 Z262 38),(R u38 Z2368 38),(R (R (R Z5144 u48 48) u96 96) u112 112),(R u38 Z262 38)⟩,⟨Z695,(R u49 Z2921 49),(R (R Z5661 u96 96) u124 124),Z695⟩,⟨(R u82 Z1108 82),Z3413,(R (R (R (R Z6802 u24 24) u68 68) u88 88) u110 110),(R u82 Z1108 82)⟩,⟨Z1503,Z4848,(R Z7427 u104 104),Z1503⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z2645 u99 99) u116 116),(R (R Z5218 u48 48) u112 112),(R u79 Z341 79)⟩,⟨(R u15 Z759 15),(R u127 Z3153 127),(R (R Z6004 u68 68) u104 104),(R u15 Z759 15)⟩,⟨Z1277,Z3613,(R Z6886 u74 74),Z1277⟩,⟨Z1520,(R Z4921 u76 76),(R (R (R Z7514 u24 24) u88 88) u94 94),Z1520⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u38 Z1928 38),(R (R (R Z4987 u48 48) u76 76) u112 112),(R (R Z7581 u94 94) u104 104)⟩,⟨(R Z482 u42 42),Z2788,(R (R (R Z5369 u48 48) u96 96) u112 112),(R Z482 u42 42)⟩,⟨Z961,(R u127 Z3252 127),(R Z6466 u104 104),Z961⟩,⟨Z1399,Z3830,(R (R Z7024 u105 105) u116 116),Z1399⟩⟩,⟨⟨(R u1 Z206 1),Z2040,Z5094,(R (R Z7716 u94 94) u104 104)⟩,⟨(R u79 Z648 79),(R u127 Z2850 127),(R (R (R Z5538 u48 48) u96 96) u112 112),(R u79 Z648 79)⟩,⟨Z1063,Z3320,(R (R Z6730 u68 68) u122 122),Z1063⟩,⟨Z1418,(R (R (R Z4747 u48 48) u76 76) u112 112),(R (R Z7308 u24 24) u88 88),Z1418⟩⟩,⟨⟨Z281,(R u49 Z2510 49),(R (R Z5168 u48 48) u112 112),Z281⟩,⟨(R u15 Z741 15),Z2976,(R Z5707 u124 124),(R u15 Z741 15)⟩,⟨(R (R Z1126 u88 88) u94 94),Z3458,(R (R Z6812 u68 68) u105 105),(R (R Z1126 u88 88) u94 94)⟩,⟨Z1507,(R (R Z4879 u48 48) u112 112),(R Z7486 u116 116),Z1507⟩⟩,⟨⟨Z353,(R Z2672 u36 36),(R Z5247 u96 96),Z353⟩,⟨(R u15 Z764 15),(R u127 Z3164 127),(R Z6076 u104 104),(R u15 Z764 15)⟩,⟨Z1298,Z3618,(R (R Z6932 u24 24) u88 88),Z1298⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z4933 u48 48) u76 76) u112 112),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u127 (R u79 Z1599 79) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u38 Z1938 38),(R (R (R (R Z5008 u48 48) u76 76) u96 96) u112 112),(R Z7621 u105 105)⟩,⟨(R u15 Z518 15),(R (R Z2802 u102 102) u114 114),(R (R Z5412 u48 48) u112 112),(R u15 Z518 15)⟩,⟨(R Z967 u81 81),(R u127 Z3257 127),(R (R Z6630 u104 104) u105 105),(R Z967 u81 81)⟩,⟨Z1403,Z3848,(R (R (R Z7082 u24 24) u74 74) u88 88),Z1403⟩⟩,⟨⟨(R u65 Z226 65),Z2295,Z5114,(R (R (R Z7827 u104 104) u110 110) u116 116)⟩,⟨(R u79 Z659 79),Z2876,(R (R Z5581 u48 48) u112 112),(R u79 Z659 79)⟩,⟨(R Z1074 u81 81),Z3328,(R (R Z6786 u68 68) u104 104),(R Z1074 u81 81)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z4757 u96 96),(R (R Z7398 u24 24) u88 88),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R u113 Z2534 113),(R Z5190 u124 124),(R (R Z298 u66 66) u102 102)⟩,⟨(R u79 Z745 79),(R u63 Z3025 63),(R (R (R Z5749 u48 48) u96 96) u112 112),(R u79 Z745 79)⟩,⟨(R Z1179 u88 88),Z3524,(R (R Z6837 u68 68) u94 94),(R Z1179 u88 88)⟩,⟨Z1511,(R (R (R Z4899 u48 48) u112 112) u124 124),(R (R (R Z7498 u24 24) u88 88) u116 116),Z1511⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R u49 Z2719 49),(R Z5267 u96 96),(R (R Z400 u68 68) u88 88)⟩,⟨(R u49 (R u1 Z831 1) 49),Z3194,(R (R Z6142 u74 74) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),Z3697,(R (R (R Z6955 u24 24) u88 88) u110 110),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4941 u76 76) u96 96),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u49 (R u1 Z1675 1) 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1989,(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z7660 u104 104)⟩,⟨Z576,(R u63 Z2815 63),(R Z5420 u96 96),Z576⟩,⟨Z980,Z3264,(R Z6648 u104 104),Z980⟩,⟨Z1407,Z3866,(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),Z1407⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z2344 u105 105) u110 110),(R (R Z5134 u48 48) u112 112),(R (R Z7849 u110 110) u116 116)⟩,⟨Z688,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R Z5606 u96 96) u124 124),Z688⟩,⟨Z1085,Z3378,(R (R (R Z6793 u24 24) u68 68) u88 88),Z1085⟩,⟨(R Z1496 u94 94),(R (R Z4795 u48 48) u112 112),(R (R (R Z7407 u24 24) u88 88) u110 110),(R Z1496 u94 94)⟩⟩,⟨⟨(R u79 Z331 79),(R u49 Z2597 49),(R Z5197 u96 96),(R u79 Z331 79)⟩,⟨(R u79 Z751 79),(R Z3094 u44 44),(R (R (R Z5833 u48 48) u112 112) u124 124),(R u79 Z751 79)⟩,⟨Z1264,Z3557,(R (R Z6879 u68 68) u110 110),Z1264⟩,⟨Z1515,(R Z4908 u76 76),(R (R (R Z7506 u24 24) u88 88) u105 105),Z1515⟩⟩,⟨⟨(R u1 Z411 1),(R u113 Z2733 113),(R Z5329 u96 96),(R u1 Z411 1)⟩,⟨(R (R u82 (R (R Z915 u66 66) u81 81) 82) u114 114),Z3201,(R (R Z6370 u24 24) u88 88),(R (R u82 (R (R Z915 u66 66) u81 81) 82) u114 114)⟩,⟨Z1376,Z3756,(R (R Z6985 u94 94) u104 104),Z1376⟩,⟨Z1911,(R Z4952 u76 76),(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),Z1911⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1923 u97 97),(R Z4976 u76 76),(R (R (R (R Z7563 u24 24) u88 88) u110 110) u122 122)⟩,⟨(R (R Z455 u74 74) u105 105),Z2753,(R (R Z5359 u48 48) u112 112),(R (R Z455 u74 74) u105 105)⟩,⟨Z951,(R u127 Z3248 127),(R (R (R Z6390 u24 24) u88 88) u116 116),Z951⟩,⟨Z1395,Z3794,(R (R Z7018 u104 104) u110 110),Z1395⟩⟩,⟨⟨(R Z165 u36 36),(R Z2029 u99 99),Z5072,(R (R (R Z7701 u94 94) u99 99) u110 110)⟩,⟨(R u79 Z645 79),(R u127 Z2846 127),(R Z5521 u96 96),(R u79 Z645 79)⟩,⟨Z1052,(R u127 Z3292 127),(R (R Z6725 u68 68) u105 105),Z1052⟩,⟨Z1412,(R Z4733 u76 76),(R (R (R Z7121 u74 74) u94 94) u104 104),Z1412⟩⟩,⟨⟨(R u38 Z267 38),(R u127 (R u79 Z2443 79) 127),(R Z5145 u96 96),(R u38 Z267 38)⟩,⟨(R (R (R Z720 u74 74) u94 94) u110 110),(R u49 Z2932 49),(R Z5662 u96 96),(R (R (R Z720 u74 74) u94 94) u110 110)⟩,⟨(R u82 Z1109 82),Z3418,(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),(R u82 Z1109 82)⟩,⟨Z1504,(R (R (R Z4855 u48 48) u96 96) u112 112),(R (R Z7440 u94 94) u110 110),Z1504⟩⟩,⟨⟨(R u79 Z343 79),Z2665,(R Z5224 u96 96),(R u79 Z343 79)⟩,⟨(R u15 Z760 15),(R u127 Z3154 127),(R (R Z6025 u68 68) u122 122),(R u15 Z760 15)⟩,⟨Z1280,Z3615,(R (R (R Z6887 u24 24) u74 74) u88 88),Z1280⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4923 u76 76),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u63 (R u15 Z1563 15) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u38 Z1932 38),(R (R Z4989 u76 76) u124 124),(R (R Z7584 u94 94) u110 110)⟩,⟨(R Z483 u42 42),Z2794,(R (R Z5371 u96 96) u124 124),(R Z483 u42 42)⟩,⟨Z963,(R u127 Z3253 127),(R (R Z6508 u94 94) u104 104),Z963⟩,⟨Z1400,Z3832,(R (R Z7031 u110 110) u116 116),Z1400⟩⟩,⟨⟨(R u1 Z213 1),(R u38 Z2046 38),Z5103,(R (R (R Z7727 u94 94) u110 110) u116 116)⟩,⟨(R u79 Z656 79),(R u127 Z2852 127),(R Z5539 u96 96),(R u79 Z656 79)⟩,⟨(R Z1070 u81 81),Z3323,(R (R (R (R Z6734 u24 24) u68 68) u74 74) u88 88),(R Z1070 u81 81)⟩,⟨Z1422,(R (R Z4749 u76 76) u124 124),(R (R (R Z7309 u24 24) u88 88) u94 94),Z1422⟩⟩,⟨⟨Z287,(R u49 Z2519 49),(R (R Z5183 u48 48) u112 112),Z287⟩,⟨(R u79 Z742 79),Z2978,(R (R (R Z5728 u48 48) u96 96) u112 112),(R u79 Z742 79)⟩,⟨Z1171,Z3463,(R Z6816 u68 68),Z1171⟩,⟨Z1508,(R Z4893 u107 107),(R (R (R Z7494 u24 24) u88 88) u104 104),Z1508⟩⟩,⟨⟨Z366,(R Z2673 u36 36),Z5257,Z366⟩,⟨(R u15 Z766 15),(R u127 Z3165 127),Z6096,(R u15 Z766 15)⟩,⟨Z1304,Z3619,(R (R Z6947 u24 24) u88 88),Z1304⟩,⟨Z1629,(R (R Z4935 u76 76) u124 124),(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),Z1629⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u38 Z1939 38),(R (R (R Z5010 u76 76) u96 96) u124 124),(R Z7628 u110 110)⟩,⟨(R u15 Z519 15),(R (R Z2804 u102 102) u114 114),(R (R (R Z5413 u48 48) u112 112) u124 124),(R u15 Z519 15)⟩,⟨(R Z969 u81 81),(R u127 Z3260 127),(R (R Z6632 u104 104) u105 105),(R Z969 u81 81)⟩,⟨Z1404,Z3854,(R (R (R Z7083 u24 24) u74 74) u88 88),Z1404⟩⟩,⟨⟨(R u65 Z227 65),Z2300,(R Z5116 u96 96),(R (R (R Z7829 u104 104) u110 110) u122 122)⟩,⟨(R u79 Z660 79),(R Z2883 u24 24),(R (R (R Z5582 u48 48) u112 112) u124 124),(R u79 Z660 79)⟩,⟨(R Z1075 u81 81),Z3352,(R (R Z6789 u68 68) u110 110),(R Z1075 u81 81)⟩,⟨Z1452,(R (R Z4764 u48 48) u112 112),(R (R (R Z7400 u24 24) u88 88) u94 94),Z1452⟩⟩,⟨⟨(R (R Z299 u66 66) u102 102),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z5191,(R (R Z299 u66 66) u102 102)⟩,⟨(R u79 Z747 79),(R u127 Z3057 127),(R Z5751 u96 96),(R u79 Z747 79)⟩,⟨(R Z1180 u88 88),Z3531,(R (R Z6862 u68 68) u122 122),(R Z1180 u88 88)⟩,⟨Z1512,(R (R Z4900 u48 48) u112 112),(R (R (R Z7500 u24 24) u88 88) u122 122),Z1512⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R u113 Z2727 113),(R (R Z5307 u48 48) u112 112),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u82 Z901 82),Z3195,(R (R Z6238 u24 24) u88 88),(R u82 Z901 82)⟩,⟨Z1341,Z3699,(R (R (R Z6956 u24 24) u88 88) u116 116),Z1341⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z4948 u48 48) u76 76) u112 112),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u49 (R u1 Z1678 1) 49)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z2024 u99 99) u104 104),(R (R (R (R Z5052 u48 48) u76 76) u112 112) u124 124),(R Z7663 u110 110)⟩,⟨Z579,(R u127 Z2834 127),(R (R Z5427 u48 48) u112 112),Z579⟩,⟨(R u82 Z998 82),(R u63 Z3268 63),(R (R Z6650 u104 104) u122 122),(R u82 Z998 82)⟩,⟨Z1408,Z3868,(R (R (R (R Z7091 u24 24) u74 74) u88 88) u110 110),Z1408⟩⟩,⟨⟨(R u65 Z239 65),(R Z2345 u110 110),Z5135,(R (R (R Z7850 u110 110) u116 116) u122 122)⟩,⟨Z689,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z5648 u48 48) u112 112) u124 124),Z689⟩,⟨Z1086,Z3397,(R (R (R Z6794 u24 24) u68 68) u88 88),Z1086⟩,⟨(R Z1497 u94 94),(R Z4815 u96 96),(R (R (R Z7408 u24 24) u88 88) u116 116),(R Z1497 u94 94)⟩⟩,⟨⟨(R u79 Z334 79),(R u49 Z2598 49),(R (R Z5204 u48 48) u112 112),(R u79 Z334 79)⟩,⟨(R u79 Z754 79),(R u63 Z3128 63),(R (R Z5865 u48 48) u112 112),(R u79 Z754 79)⟩,⟨Z1268,Z3560,(R (R (R Z6880 u68 68) u110 110) u122 122),Z1268⟩,⟨Z1516,(R (R Z4910 u76 76) u96 96),(R (R (R Z7508 u24 24) u88 88) u110 110),Z1516⟩⟩,⟨⟨(R u1 Z414 1),(R u113 Z2739 113),Z5339,(R u1 Z414 1)⟩,⟨Z917,(R (R (R Z3226 u94 94) u110 110) u122 122),(R (R Z6372 u24 24) u88 88),Z917⟩,⟨Z1390,Z3763,(R (R Z6988 u94 94) u110 110),Z1390⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z4955 u76 76) u96 96),(R (R (R (R Z7549 u24 24) u88 88) u104 104) u116 116),(R (R Z1918 u97 97) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u38 Z1926 38),(R (R Z4977 u76 76) u124 124),(R (R (R (R Z7565 u24 24) u88 88) u116 116) u122 122)⟩,⟨Z471,(R u38 Z2769 38),(R Z5361 u124 124),Z471⟩,⟨Z952,(R u127 Z3249 127),(R (R (R Z6392 u24 24) u88 88) u116 116),Z952⟩,⟨Z1397,Z3799,(R (R Z7019 u104 104) u116 116),Z1397⟩⟩,⟨⟨Z194,(R u38 Z2033 38),(R (R Z5084 u48 48) u112 112),(R (R Z7705 u94 94) u104 104)⟩,⟨(R u79 Z646 79),(R u127 Z2847 127),(R (R Z5528 u48 48) u112 112),(R u79 Z646 79)⟩,⟨Z1053,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z6727 u68 68) u110 110),Z1053⟩,⟨Z1413,(R Z4737 u76 76),(R (R (R Z7154 u74 74) u104 104) u110 110),Z1413⟩⟩,⟨⟨Z268,(R u127 (R u79 Z2447 79) 127),(R (R Z5146 u96 96) u124 124),Z268⟩,⟨(R (R (R Z722 u74 74) u94 94) u110 110),(R u113 Z2953 113),(R (R Z5704 u48 48) u112 112),(R (R (R Z722 u74 74) u94 94) u110 110)⟩,⟨Z1112,Z3434,(R (R (R (R Z6805 u24 24) u68 68) u88 88) u122 122),Z1112⟩,⟨Z1505,(R (R Z4857 u96 96) u124 124),(R Z7477 u105 105),Z1505⟩⟩,⟨⟨(R u79 Z344 79),(R Z2670 u36 36),(R Z5236 u96 96),(R u79 Z344 79)⟩,⟨(R u15 Z761 15),(R u127 Z3162 127),(R (R Z6027 u68 68) u122 122),(R u15 Z761 15)⟩,⟨Z1288,Z3616,(R Z6888 u74 74),Z1288⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4924 u76 76),(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R u127 (R u79 Z1595 79) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u38 Z1933 38),(R (R Z4991 u76 76) u96 96),(R Z7586 u94 94)⟩,⟨(R Z484 u42 42),(R (R Z2800 u102 102) u114 114),(R Z5372 u96 96),(R Z484 u42 42)⟩,⟨(R Z965 u81 81),(R u127 Z3254 127),(R (R Z6574 u99 99) u104 104),(R Z965 u81 81)⟩,⟨Z1401,Z3842,(R Z7032 u110 110),Z1401⟩⟩,⟨⟨(R u65 Z221 65),(R Z2107 u42 42),(R Z5104 u96 96),(R (R Z7728 u94 94) u110 110)⟩,⟨(R u79 Z657 79),Z2859,(R (R Z5540 u96 96) u124 124),(R u79 Z657 79)⟩,⟨(R Z1071 u81 81),Z3324,(R (R (R Z6765 u24 24) u68 68) u88 88),(R Z1071 u81 81)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z4750 u76 76),(R (R (R Z7311 u24 24) u88 88) u99 99),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R u49 Z2524 49),(R (R Z5187 u48 48) u112 112),(R (R Z295 u66 66) u102 102)⟩,⟨(R u79 Z743 79),(R Z2989 u42 42),(R (R (R Z5747 u48 48) u96 96) u112 112),(R u79 Z743 79)⟩,⟨(R Z1176 u88 88),Z3517,(R (R Z6817 u68 68) u122 122),(R Z1176 u88 88)⟩,⟨Z1509,(R (R Z4894 u48 48) u112 112),(R (R (R Z7495 u24 24) u88 88) u105 105),Z1509⟩⟩,⟨⟨(R Z377 u24 24),Z2700,(R (R (R Z5264 u48 48) u96 96) u112 112),(R Z377 u24 24)⟩,⟨(R u79 Z786 79),(R u127 Z3166 127),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u79 Z786 79)⟩,⟨Z1307,Z3620,(R (R (R Z6948 u24 24) u88 88) u94 94),Z1307⟩,⟨(R Z1630 u24 24),(R Z4939 u76 76),(R (R (R (R Z7532 u24 24) u88 88) u99 99) u104 104),(R Z1630 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u38 Z1940 38),(R (R Z5011 u76 76) u96 96),(R Z7630 u116 116)⟩,⟨(R u79 Z550 79),(R (R Z2805 u102 102) u114 114),(R (R Z5414 u48 48) u112 112),(R u79 Z550 79)⟩,⟨Z970,(R u127 Z3261 127),(R (R Z6638 u104 104) u110 110),Z970⟩,⟨Z1405,Z3860,(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),Z1405⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2342 u105 105) u110 110),(R Z5125 u124 124),(R (R (R Z7837 u105 105) u110 110) u116 116)⟩,⟨Z671,(R Z2884 u24 24),(R (R Z5583 u48 48) u112 112),Z671⟩,⟨Z1076,Z3357,(R Z6791 u68 68),Z1076⟩,⟨(R Z1494 u94 94),Z4767,(R (R Z7403 u24 24) u88 88),(R Z1494 u94 94)⟩⟩,⟨⟨(R u15 Z308 15),(R u49 Z2543 49),(R Z5192 u124 124),(R u15 Z308 15)⟩,⟨(R u79 Z748 79),(R u127 Z3062 127),(R (R Z5752 u96 96) u124 124),(R u79 Z748 79)⟩,⟨Z1260,Z3553,(R (R (R Z6865 u68 68) u104 104) u110 110),Z1260⟩,⟨Z1513,(R Z4903 u124 124),(R (R (R Z7501 u24 24) u88 88) u94 94),Z1513⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R u113 Z2731 113),(R (R (R Z5308 u48 48) u112 112) u124 124),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R (R u82 (R (R Z913 u66 66) u81 81) 82) u114 114),Z3196,(R (R Z6354 u24 24) u88 88),(R (R u82 (R (R Z913 u66 66) u81 81) 82) u114 114)⟩,⟨Z1371,Z3703,(R (R Z6957 u24 24) u88 88),Z1371⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4950 u76 76) u124 124),(R (R Z7544 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49)⟩⟩⟩,⟨⟨⟨Z146,(R (R Z2025 u99 99) u104 104),Z5061,(R (R Z7667 u104 104) u105 105)⟩,⟨(R Z588 u44 44),(R u127 Z2837 127),(R (R Z5462 u96 96) u124 124),(R Z588 u44 44)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R u63 Z3269 63),(R (R Z6652 u104 104) u122 122),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z1409,Z3874,(R (R (R (R Z7092 u24 24) u74 74) u88 88) u116 116),Z1409⟩⟩,⟨⟨Z244,(R u38 Z2356 38),(R Z5136 u124 124),Z244⟩,⟨Z690,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z5659 u48 48) u96 96) u112 112),Z690⟩,⟨Z1096,Z3399,(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),Z1096⟩,⟨Z1501,(R (R Z4822 u48 48) u112 112),(R (R Z7409 u24 24) u88 88),Z1501⟩⟩,⟨⟨(R u79 Z335 79),(R u113 Z2633 113),(R Z5206 u124 124),(R u79 Z335 79)⟩,⟨(R u79 Z757 79),(R u127 Z3151 127),(R (R (R Z5869 u48 48) u112 112) u124 124),(R u79 Z757 79)⟩,⟨Z1271,Z3561,(R (R Z6881 u68 68) u116 116),Z1271⟩,⟨Z1518,(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R (R Z7509 u24 24) u88 88) u116 116),Z1518⟩⟩,⟨⟨(R u1 Z415 1),(R u113 Z2743 113),(R Z5341 u96 96),(R u1 Z415 1)⟩,⟨Z948,(R (R (R Z3228 u94 94) u110 110) u122 122),(R (R (R Z6378 u24 24) u88 88) u105 105),Z948⟩,⟨Z1392,Z3765,(R Z6990 u94 94),Z1392⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z4966 u76 76),(R (R (R Z7550 u24 24) u88 88) u104 104),(R (R Z1919 u97 97) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u38 Z1927 38),(R (R Z4980 u76 76) u96 96),(R (R (R Z7566 u24 24) u88 88) u122 122)⟩,⟨Z480,Z2783,Z5362,Z480⟩,⟨Z960,(R u127 Z3250 127),(R (R (R Z6398 u24 24) u88 88) u122 122),Z960⟩,⟨Z1398,Z3800,(R (R Z7021 u104 104) u122 122),Z1398⟩⟩,⟨⟨(R u1 Z200 1),(R u38 Z2034 38),(R Z5086 u124 124),(R (R (R Z7714 u94 94) u104 104) u110 110)⟩,⟨(R u79 Z647 79),(R u127 Z2849 127),Z5531,(R u79 Z647 79)⟩,⟨Z1057,Z3317,(R Z6729 u68 68),Z1057⟩,⟨Z1414,(R (R Z4740 u76 76) u96 96),(R (R Z7293 u24 24) u88 88),Z1414⟩⟩,⟨⟨Z275,(R u49 Z2509 49),(R Z5147 u96 96),Z275⟩,⟨(R (R (R Z723 u74 74) u94 94) u110 110),(R (R Z2961 u105 105) u122 122),Z5706,(R (R (R Z723 u74 74) u94 94) u110 110)⟩,⟨(R u82 Z1121 82),Z3437,(R (R Z6811 u68 68) u104 104),(R u82 Z1121 82)⟩,⟨Z1506,(R Z4858 u96 96),(R Z7484 u110 110),Z1506⟩⟩,⟨⟨(R u79 Z346 79),(R Z2671 u36 36),(R Z5245 u124 124),(R u79 Z346 79)⟩,⟨(R u15 Z763 15),(R u127 Z3163 127),(R Z6074 u104 104),(R u15 Z763 15)⟩,⟨Z1295,Z3617,(R (R Z6894 u74 74) u104 104),Z1295⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4926 u76 76) u96 96),(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),(R u127 (R u79 Z1598 79) 127)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u38 Z1934 38),(R Z5001 u76 76),(R (R Z7612 u104 104) u105 105)⟩,⟨(R Z485 u42 42),(R Z2801 u114 114),(R (R Z5393 u48 48) u112 112),(R Z485 u42 42)⟩,⟨(R Z966 u81 81),(R u127 Z3256 127),(R Z6602 u104 104),(R Z966 u81 81)⟩,⟨Z1402,Z3843,(R (R (R Z7068 u24 24) u74 74) u88 88),Z1402⟩⟩,⟨⟨(R u65 Z225 65),(R Z2108 u42 42),(R (R Z5111 u48 48) u112 112),(R (R (R Z7819 u104 104) u105 105) u110 110)⟩,⟨(R u79 Z658 79),Z2871,(R Z5541 u96 96),(R u79 Z658 79)⟩,⟨(R Z1072 u81 81),Z3325,(R (R (R Z6779 u24 24) u68 68) u88 88),(R Z1072 u81 81)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z4756,(R (R (R Z7313 u24 24) u88 88) u104 104),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R u113 Z2530 113),(R (R Z5189 u48 48) u112 112),(R (R Z296 u66 66) u102 102)⟩,⟨(R u79 Z744 79),(R Z2990 u42 42),(R (R (R (R Z5748 u48 48) u96 96) u112 112) u124 124),(R u79 Z744 79)⟩,⟨(R Z1177 u88 88),Z3521,(R (R Z6822 u68 68) u104 104),(R Z1177 u88 88)⟩,⟨Z1510,(R (R Z4898 u48 48) u112 112),(R (R (R Z7497 u24 24) u88 88) u110 110),Z1510⟩⟩,⟨⟨(R Z378 u24 24),(R u49 Z2707 49),(R (R Z5266 u96 96) u124 124),(R Z378 u24 24)⟩,⟨(R u49 (R u1 Z830 1) 49),Z3177,(R (R (R Z6116 u24 24) u74 74) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u82 Z1316 82),Z3644,(R (R (R Z6952 u24 24) u88 88) u104 104),(R u82 Z1316 82)⟩,⟨(R Z1631 u24 24),(R Z4940 u76 76),(R (R (R (R Z7533 u24 24) u88 88) u99 99) u105 105),(R Z1631 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u38 Z1944 38),(R (R (R Z5032 u48 48) u76 76) u112 112),(R (R Z7653 u99 99) u104 104)⟩,⟨(R u79 Z555 79),(R u63 Z2814 63),(R Z5417 u124 124),(R u79 Z555 79)⟩,⟨Z979,(R u127 Z3263 127),(R (R Z6642 u104 104) u116 116),Z979⟩,⟨Z1406,Z3861,(R (R (R Z7087 u24 24) u74 74) u88 88),Z1406⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z2343 u105 105) u110 110),(R Z5127 u96 96),(R (R Z7840 u105 105) u116 116)⟩,⟨Z677,(R (R Z2907 u88 88) u116 116),(R (R (R Z5604 u48 48) u96 96) u112 112),Z677⟩,⟨Z1084,Z3359,(R (R Z6792 u68 68) u122 122),Z1084⟩,⟨(R Z1495 u94 94),(R (R Z4780 u48 48) u112 112),(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z1495 u94 94)⟩⟩,⟨⟨(R u15 Z309 15),(R u49 Z2546 49),Z5195,(R u15 Z309 15)⟩,⟨(R u79 Z749 79),Z3086,(R (R Z5832 u48 48) u112 112),(R u79 Z749 79)⟩,⟨Z1262,Z3555,(R (R (R Z6873 u68 68) u105 105) u122 122),Z1262⟩,⟨Z1514,(R Z4907 u76 76),(R (R (R Z7505 u24 24) u88 88) u104 104),Z1514⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R u113 Z2732 113),Z5328,(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u114 114),Z3199,(R (R (R Z6358 u24 24) u88 88) u94 94),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u114 114)⟩,⟨Z1375,Z3706,(R Z6975 u104 104),Z1375⟩,⟨(R Z1788 u36 36),(R Z4951 u76 76),(R (R (R (R Z7546 u24 24) u88 88) u104 104) u105 105),(R Z1788 u36 36)⟩⟩⟩,⟨⟨⟨Z158,(R Z2027 u104 104),(R Z5062 u96 96),(R (R Z7669 u104 104) u110 110)⟩,⟨(R Z590 u44 44),(R u127 Z2840 127),(R Z5510 u96 96),(R Z590 u44 44)⟩,⟨Z1023,(R u63 Z3271 63),(R Z6716 u68 68),Z1023⟩,⟨Z1410,Z3875,(R (R (R Z7093 u24 24) u74 74) u88 88),Z1410⟩⟩,⟨⟨Z247,(R u38 Z2357 38),Z5137,Z247⟩,⟨Z691,(R u49 Z2920 49),(R Z5660 u96 96),Z691⟩,⟨(R (R Z1102 u18 18) u24 24),Z3412,(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R (R Z1102 u18 18) u24 24)⟩,⟨Z1502,(R Z4838 u96 96),(R (R (R Z7410 u24 24) u88 88) u122 122),Z1502⟩⟩,⟨⟨(R u79 Z340 79),(R u113 Z2635 113),Z5207,(R u79 Z340 79)⟩,⟨Z758,(R u127 Z3152 127),(R (R Z6002 u68 68) u104 104),Z758⟩,⟨Z1274,Z3587,(R (R Z6883 u68 68) u122 122),Z1274⟩,⟨Z1519,(R (R Z4919 u76 76) u124 124),(R (R (R Z7511 u24 24) u88 88) u122 122),Z1519⟩⟩,⟨⟨(R u1 Z426 1),(R u113 Z2744 113),(R Z5350 u124 124),(R u1 Z426 1)⟩,⟨Z949,(R (R (R Z3229 u94 94) u110 110) u122 122),(R (R (R Z6386 u24 24) u88 88) u110 110),Z949⟩,⟨Z1393,Z3773,(R (R Z7008 u99 99) u122 122),Z1393⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z4968 u76 76) u96 96),(R (R (R (R Z7551 u24 24) u88 88) u104 104) u122 122),(R (R Z1920 u97 97) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10533 ok10533)
