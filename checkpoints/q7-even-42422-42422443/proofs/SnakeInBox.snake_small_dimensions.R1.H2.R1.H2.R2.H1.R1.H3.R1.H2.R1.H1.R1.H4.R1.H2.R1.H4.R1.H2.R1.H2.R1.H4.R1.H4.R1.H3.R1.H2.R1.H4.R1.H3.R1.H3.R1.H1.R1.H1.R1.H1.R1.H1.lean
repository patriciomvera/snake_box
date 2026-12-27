import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1098968476817260580) (lf 57349)) (node (lf 1269903) (lf 9298023790048298139676) (lf 1269903) (lf 1269903)) (node (lf 120410416455883) (lf 105014366601228) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192074449) (lf 114358336192520) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 684626317392527492) (lf 3342691) (lf 882806689282687032) (lf 684626317392527492)) (node (lf 12550758539) (lf 131953878499386) (lf 12550758539) (lf 12550758539)) (node (lf 16309248211) (lf 81371108990996) (lf 16309248211) (lf 16309248211)) (node (lf 16577781975) (lf 891787500258377736) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 85771570872336) (lf 9003056050843736145988) (lf 1543675923)) (node (lf 1098979476296319140) (lf 8265060178308352278580) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778331) (lf 12819251250) (lf 778331) (lf 778331)) (node (lf 1007735) (lf 107759387836428) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598996) (lf 7084333434206809341976) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1126004372998078634) (lf 9298239989218691383372) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577781927) (lf 1044942878508122180) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 909808494763917332) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3260743) (lf 909818390368567334) (lf 1204363)) (node (lf 4362346513) (lf 9298122869240100470812) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688525) (lf 122609103093772) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 6789140484234552836104) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 3482023) (lf 945857084065988664) (lf 13624369291)) (node (lf 1433745) (lf 16107044936) (lf 1433745) (lf 1433745)) (node (lf 12618104422856248672278) (lf 909832139095752740) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283625) (lf 1098953083654602760) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161240211) (lf 119856431841296) (lf 1098989367538188362) (lf 14161240211)) (node (lf 101717107859607) (lf 8265069188806141919290) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 12819300408) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 115454895603724) (lf 2023647) (lf 2023647))) (node (node (lf 1946378251) (lf 7896071238244798824472) (lf 1946378251) (lf 1946378251)) (node (lf 1441222253865320480) (lf 9298239996915272777818) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 136355080093924) (lf 1098987173548294214) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424537) (lf 747687704271306788) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3195219) (lf 936857585553293354) (lf 11074183301)) (node (lf 352291) (lf 113261375242286) (lf 352291) (lf 352291)) (node (lf 12322920488879339945998) (lf 1004392886789505044) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087124272316468) (lf 8560054936911655288840) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5301739535) (lf 3375485) (lf 127556637229126) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 119861129461846) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 1004396186532397094) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 1044925280483049484) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537312403) (lf 7896125277042280857616) (lf 9003056058540317540434) (lf 10537312403)) (node (lf 35737953542169) (lf 8855446067257749012544) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315726437) (lf 13154902084) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 738671708923527188) (lf 8657838145) (lf 8657838145))) (node (node (lf 8043618171440365453450) (lf 8855401009271242670104) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940559313576148996) (lf 1004384089891045384) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930661) (lf 13960208476) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227941) (lf 8560118002699601379364) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 9002893911361545863218) (lf 11208351879)) (node (lf 56628540137479) (lf 136351522422836) (lf 56628540137479) (lf 56628540137479)) (node (lf 132506252353741) (lf 1004411578487455764) (lf 132506252353741) (lf 132506252353741)) (node (lf 16443547829) (lf 13959757832) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187857) (lf 12885450816) (lf 884828) (lf 1187857)) (node (lf 64324987412517) (lf 7527136368864564609070) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555817037) (lf 1004400584847409194) (lf 53332555817037) (lf 53332555817037)) (node (lf 70926889558125) (lf 101162317971468) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838921751) (lf 9150287705672744402968) (lf 5838921751) (lf 5838921751)) (node (lf 864792845495992472) (lf 1117015860944044104) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1099005867796758692) (lf 15570821224) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3227907) (lf 107762072190996) (lf 3227907) (lf 3227907))) (node (node (lf 10738704532) (lf 119857237147676) (lf 10738704532) (lf 10738704532)) (node (lf 1035945575395639430) (lf 1004411577682149384) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 127556167467100) (lf 16175194347) (lf 16175194347)) (node (lf 3506479) (lf 8560181053094384680996) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 90119) (lf 3473729) (lf 93469628776486) (lf 90119)) (node (lf 1564823) (lf 1116978477548503068) (lf 1564823) (lf 1564823)) (node (lf 120410282221707) (lf 105015306240012) (lf 120410282221707) (lf 120410282221707)) (node (lf 17248952553) (lf 1098953083653816328) (lf 17248952553) (lf 17248952553))) (node (node (lf 83572548509828) (lf 3342697) (lf 8560181064089500958776) (lf 83572548509828)) (node (lf 1392804) (lf 113262583201856) (lf 1392804) (lf 1392804)) (node (lf 2007251) (lf 860280998322323492) (lf 2007251) (lf 2007251)) (node (lf 66528440393833) (lf 8560199052099731406856) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422740499) (lf 8043483056850111528976) (lf 1044949476047650886) (lf 3422740499)) (node (lf 1098979476296204436) (lf 9298167918430513791028) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827035) (lf 891817741525762098) (lf 1827035) (lf 1827035)) (node (lf 974943) (lf 1098987168514752524) (lf 974943) (lf 974943))) (node (node (lf 10268893333) (lf 810731500642664472) (lf 10268893333) (lf 10268893333)) (node (lf 532543) (lf 8855401038958056620110) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 1098986074036666436) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162383) (lf 114359142154260) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3457353) (lf 101166478721066) (lf 1409359877)) (node (lf 10805813393) (lf 9298140883638609985564) (lf 10805813393) (lf 10805813393)) (node (lf 59928551661581) (lf 115455096930316) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662515) (lf 7453223270889304653832) (lf 16443662515) (lf 16443662515))) (node (node (lf 42333143932939) (lf 3277173) (lf 9003056044246666379320) (lf 42333143932939)) (node (lf 1974417) (lf 117661435084876) (lf 1974417) (lf 1974417)) (node (lf 9076798001593970114710) (lf 945860936114782244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114361) (lf 909808493555515404) (lf 16712114361) (lf 16712114361))) (node (node (lf 15944596496403) (lf 138548129792016) (lf 1044950576230367314) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 1116998268757803072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 1004411580903374904) (lf 942183) (lf 942183)) (node (lf 1827007) (lf 7248510988) (lf 1827007) (lf 1827007))) (node (node (lf 6107127827) (lf 1008889885857742872) (lf 6107127827) (lf 6107127827)) (node (lf 565315) (lf 9298276037806919712880) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 111063492952138) (lf 7449976939) (lf 7449976939)) (node (lf 3391773) (lf 97867541135396) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3342675) (lf 93465736871978) (lf 1105927)) (node (lf 1400995) (lf 136351119769646) (lf 1400995) (lf 1400995)) (node (lf 114912858300559) (lf 1004396185324437524) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641320629) (lf 101164197019656) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301723143) (lf 3359103) (lf 13556875338) (lf 5301723143)) (node (lf 133603213615283) (lf 138552827412566) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398212635) (lf 1004410480183771174) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 114360349671436) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147957909) (lf 9298122862643030704144) (lf 134148204101724) (lf 12147957909)) (node (lf 11511308765289750364184) (lf 927853678659469384) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7852630117) (lf 14966898758) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 747678908178284564) (lf 17249050817) (lf 17249050817))) (node (node (lf 18143888187405) (lf 9298140881439586730008) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 1004396184519131144) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429734148749317144652) (lf 134154378797172) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162407) (lf 111061680865316) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 107764488110136) (lf 13356032135)) (node (lf 819750800901554310) (lf 112162400469046) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1008921229322190992) (lf 114362028294164) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147479) (lf 9127690248) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224988445433233416) (lf 15033172003) (lf 16375513196) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 8265060175009817395246) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398229021) (lf 14966669354) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025499227619436) (lf 13556596748) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159251) (lf 100065759117336) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780440) (lf 8265069198701746569292) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7047274567) (lf 16376127604) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 115458653700116) (lf 3318163) (lf 3318163))) (node (node (lf 221207) (lf 138548935098396) (lf 221207) (lf 221207)) (node (lf 57729259986953) (lf 945830694914506760) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 134155384815708) (lf 16040943791) (lf 16040943791)) (node (lf 3277107) (lf 909817291930681380) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 828753597075750950) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 8265060165114212745244) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 1564684) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 81372987424776) (lf 1990771) (lf 1990771))) (node (node (lf 5033271307) (lf 3260781) (lf 8560199078488010473528) (lf 5033271307)) (node (lf 61026049777679) (lf 131954281152576) (lf 61026049777679) (lf 61026049777679)) (node (lf 2007237) (lf 860288694903832612) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259515448) (lf 1044949471886901256) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570453523) (lf 98965710602256) (lf 1044943972449714246) (lf 5570453523)) (node (lf 65424767508531) (lf 8265006136212335362102) (lf 65424767508531) (lf 65424767508531)) (node (lf 1585337444088922204) (lf 114362028539954) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105583) (lf 1044946171204288524) (lf 2105583) (lf 2105583))) (node (node (lf 10268876937) (lf 9297969744653746339864) (lf 10268876937) (lf 10268876937)) (node (lf 1581247) (lf 8855446074954330406990) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 945864779774967878) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490065) (lf 945837291782946836) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 107763548586026) (lf 2483134469)) (node (lf 12953329817) (lf 9298239962830412316700) (lf 12953329817) (lf 12953329817)) (node (lf 114362968260804) (lf 6376095756) (lf 114362968260804) (lf 114362968260804)) (node (lf 16846315699) (lf 738665112927502344) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797105876965343236) (lf 3375481) (lf 13960249412) (lf 9887797105876965343236)) (node (lf 63225610018867) (lf 136353133035596) (lf 63225610018867) (lf 63225610018867)) (node (lf 16711950551) (lf 90166329573412) (lf 16711950551) (lf 16711950551)) (node (lf 9445854497302812360888) (lf 81371108376588) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29138736029701) (lf 8265006115321614434320) (lf 13959528540) (lf 29138736029701)) (node (lf 9076653868811560468630) (lf 8043699256020504772672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 122609506648120) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 134148204101644) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 8265060162915189489688) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 107764958093380) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 111063493083210) (lf 16040943819) (lf 16040943819)) (node (lf 3522845) (lf 8560090981101837107236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 936849889508655154) (lf 4764803079)) (node (lf 1315106070263537698) (lf 105565196386356) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 8781650092566125297806) (lf 9932627988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028069) (lf 936849886690082824) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731956871) (lf 3473791) (lf 15570960488) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 138553095848026) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407855819) (lf 945847187588923430) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 12348489740) (lf 16846315707) (lf 16846315707))) (node (node (lf 6641530511650192507012) (lf 9298167898639304491024) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 136901614297269) (lf 1117004865827602504) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852564517) (lf 1704031) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 7231925398996240449556) (lf 17248952545) (lf 17248952545))) (node (node (lf 10477894764999764770828) (lf 95667980976156) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 98531217785703672605851654) (lf 1004403881100640264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211051) (lf 122609640112210) (lf 7584211051) (lf 7584211051)) (node (lf 3309863) (lf 11006738468) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40133852209159) (lf 3490145) (lf 12348784696) (lf 40133852209159)) (node (lf 8486322024707295297670) (lf 131953610063926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 945837291984273428) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 936856483759947784) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956873) (lf 16643981347) (lf 9002902928456405270596) (lf 9731956873)) (node (lf 134702591025331) (lf 9150404814656219037748) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057693) (lf 1004411579963850794) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468946164) (lf 15570108428) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 7896026202252887867526) (lf 112160387203096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 67623924949035) (lf 9298122895628379537484) (lf 67623924949035) (lf 67623924949035)) (node (lf 6912794663) (lf 1004411581708681284) (lf 6912794663) (lf 6912794663)) (node (lf 3178761) (lf 134150351650836) (lf 3178761) (lf 3178761))) (node (node (lf 778255) (lf 8264952078723155656732) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 1044940126038065160) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 134155384815724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506487) (lf 114360216027172) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 11140825126) (lf 1335429)) (node (lf 6509830173) (lf 9298086840443081441308) (lf 6509830173) (lf 6509830173)) (node (lf 51132458688581) (lf 122608700391436) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986896979) (lf 8559955857719852957704) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033517067) (lf 3285391) (lf 1044949475108126776) (lf 5033517067)) (node (lf 11745452175) (lf 13825065032) (lf 11745452175) (lf 11745452175)) (node (lf 134154513055892) (lf 882810541331480612) (lf 134154513055892) (lf 134154513055892)) (node (lf 136905775554793) (lf 74774039199752) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161191059) (lf 9664266256) (lf 945866979670638666) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 8265060179407863906358) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1585337444088922144) (lf 105015306715186) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2056431) (lf 13959397388) (lf 2056431) (lf 2056431))) (node (node (lf 12416393353) (lf 9150404799263056248856) (lf 12416393353) (lf 12416393353)) (node (lf 1581121) (lf 9298140915524447191126) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 1044943978019749958) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277077) (lf 1044916484659019796) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 127554758180906) (lf 4630814725)) (node (lf 15101075617) (lf 102266258800686) (lf 15101075617) (lf 15101075617)) (node (lf 13960323268) (lf 14966161420) (lf 13960323268) (lf 13960323268)) (node (lf 68727597867123) (lf 93467615510536) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171471) (lf 3506553) (lf 134153572876356) (lf 1171471)) (node (lf 63225610002451) (lf 123159127523406) (lf 63225610002451) (lf 63225610002451)) (node (lf 1843353) (lf 90167202013220) (lf 1843353) (lf 1843353)) (node (lf 8389615707) (lf 909817289648668684) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836931262867980292) (lf 981863889644355600) (lf 134154378182764) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 8265069192104676802624) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892515) (lf 122607895281720) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 7231862348601457147924) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111123) (lf 8043708241229526974488) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 105012487356424) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 1099000918181838922) (lf 15772246187) (lf 15772246187)) (node (lf 3490079) (lf 7453313358275015016484) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 11946131506) (lf 9597689991)) (node (lf 12148056197) (lf 117659824472116) (lf 12148056197) (lf 12148056197)) (node (lf 132505178595533) (lf 882810540257738772) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712114357) (lf 9002839845076273135624) (lf 16712114357) (lf 16712114357))) (node (node (lf 11745222791) (lf 10201096216) (lf 127557442535506) (lf 11745222791)) (node (lf 31339638579237) (lf 136355548954736) (lf 31339638579237) (lf 31339638579237)) (node (lf 999919527894007962) (lf 91266713378854) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 9298289549712696230074) (lf 114361557778444) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 702645109585575960) (lf 3691192343) (lf 3691192343)) (node (lf 106115288703129) (lf 1008919572671742024) (lf 106115288703129) (lf 106115288703129)) (node (lf 15638241445) (lf 753727) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 101165002326036) (lf 3162371) (lf 3162371))) (node (node (lf 87971467575444) (lf 10469572636) (lf 87971467575444) (lf 87971467575444)) (node (lf 118211393151111) (lf 14966390792) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960527) (lf 115455969452114) (lf 7449960527) (lf 7449960527)) (node (lf 3309867) (lf 8560172045895129923620) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205138888510980100) (lf 3195235) (lf 7305793459875714990136) (lf 9740205138888510980100)) (node (lf 10994736874783047434250) (lf 12482838586) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470512451469747699730) (lf 122605479362580) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130775) (lf 9002893888271801679880) (lf 16712130775) (lf 16712130775))) (node (node (lf 14026940553) (lf 83572547584016) (lf 114362363510852) (lf 14026940553)) (node (lf 101716973625493) (lf 9150449850652492824628) (lf 101716973625493) (lf 101716973625493)) (node (lf 12839492372788972978204) (lf 1044940128319766570) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 17181942004) (lf 909834881834975244) (lf 17181942004) (lf 17181942004))) (node (node (lf 18143619751945) (lf 123155503644696) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260109995) (lf 8855446073854818779212) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 122609506746436) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 9002893894868871446548) (lf 3293449) (lf 3293449))) (node (node (lf 1319055) (lf 8855256896282189807644) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385855918146) (lf 1099000913752653832) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1657386792662171752) (lf 9126903816) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3391803) (lf 945846088949710884) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 1044925280752042020) (lf 90117)) (node (lf 1564827) (lf 918820090991411228) (lf 1564827) (lf 1564827)) (node (lf 129206509478091) (lf 90166329114636) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194345) (lf 74772964802568) (lf 16175194345) (lf 16175194345))) (node (node (lf 79174032212100) (lf 3178857) (lf 9002893914660080746552) (lf 79174032212100)) (node (lf 15772115115) (lf 136351925076026) (lf 15772115115) (lf 15772115115)) (node (lf 14698569875) (lf 122605479493652) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 9002902895471056437256) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 7084252365015470014480) (lf 1098986069003436100) (lf 1812111379)) (node (lf 1098979476296319124) (lf 8855355988668131672116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778327) (lf 14966734898) (lf 778327) (lf 778327)) (node (lf 1007727) (lf 108857825738764) (lf 1007727) (lf 1007727))) (node (node (lf 10330428896601853558792) (lf 8264925054926368129048) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 9298276018015710412876) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15503777959) (lf 107764958199876) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 8560199058696801173524) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 114360350113830) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 8265123215508996046876) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710733) (lf 13960208396) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 90169080578056) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 3506545) (lf 1044936275599786040) (lf 13624500363)) (node (lf 1974447) (lf 16643981384) (lf 1974447) (lf 1974447)) (node (lf 12618104422856248573974) (lf 1004413778584485924) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018101) (lf 738671705165299724) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161436819) (lf 123154966773776) (lf 1044946171472969802) (lf 14161436819)) (node (lf 135802102669479) (lf 9150593969139103825978) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 14966784056) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 1044950569250865164) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 8265006119719660945432) (lf 3959660571) (lf 3959660571)) (node (lf 12953526433) (lf 9150666047623862812768) (lf 12953526433) (lf 12953526433)) (node (lf 136355549880550) (lf 1099000917913403462) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490073) (lf 747687705345048612) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3227987) (lf 8560181056392919564330) (lf 13221666949)) (node (lf 417827) (lf 119858445107246) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 747678908379611156) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936101522781798452) (lf 6789203534629336137736) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3154239499) (lf 3391869) (lf 134153707094086) (lf 3154239499)) (node (lf 102816619602099) (lf 123159664394326) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 1004400584578973734) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266875) (lf 90167201529868) (lf 8255266875) (lf 8255266875))) (node (node (lf 99516339658901) (lf 8265060158517142978576) (lf 1098993765584830546) (lf 99516339658901)) (node (lf 66524816023605) (lf 9298167925027583557696) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852597349) (lf 13154115652) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 8560027921910960783380) (lf 17249050873) (lf 17249050873))) (node (node (lf 1286173) (lf 9298122867041077215256) (lf 1286173) (lf 1286173)) (node (lf 11953940561512599404548) (lf 860277697908342792) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 68727060930637) (lf 13959422044) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260709) (lf 828752498637864996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3293533) (lf 9002902918560800620594) (lf 13355835527)) (node (lf 10847144907794593103878) (lf 138550545711156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085556881) (lf 909832138022010900) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298276040563618513076) (lf 115457848393736) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9346855575561) (lf 589859) (lf 16375513180) (lf 9346855575561)) (node (lf 64324987412501) (lf 8265006131814288850990) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057755) (lf 860288695306485802) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889558109) (lf 1098979471933243404) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10268893331) (lf 9297861658262689251352) (lf 10268893331) (lf 10268893331)) (node (lf 1116998273120780468) (lf 1135030259721961544) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1892455) (lf 15571083368) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 108861583835156) (lf 3260675) (lf 3260675))) (node (node (lf 270359) (lf 123155772080156) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 909832137216704520) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 12818677852) (lf 16175194343) (lf 16175194343)) (node (lf 3162419) (lf 9002902910864219226148) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 97867675353126) (lf 155655)) (node (lf 1826967) (lf 1134992876326420508) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 122607492284428) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175145169) (lf 6051198663690790535176) (lf 16175145169) (lf 16175145169))) (node (node (lf 1138699) (lf 3178861) (lf 891813888537444408) (lf 1138699)) (node (lf 1433647) (lf 117660629778496) (lf 1433647) (lf 1433647)) (node (lf 1728661) (lf 1004396186398179364) (lf 1728661) (lf 1728661)) (node (lf 70926621122665) (lf 909801898767892488) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570224147) (lf 8264843985735028801552) (lf 114362497728582) (lf 5570224147)) (node (lf 1499191) (lf 7527109351664846848054) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 1004411580500721714) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 114362765885452) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893321) (lf 7527082313574408159256) (lf 10268893321) (lf 10268893321)) (node (lf 516155) (lf 9298122896727891165262) (lf 516155) (lf 516155)) (node (lf 66527500755017) (lf 1099000917779185732) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375377) (lf 1044949472692207636) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3162443) (lf 7453313361573549899818) (lf 2483101701)) (node (lf 12953329821) (lf 8855446047466539712540) (lf 12953329821) (lf 12953329821)) (node (lf 59929625468941) (lf 122609640030220) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880275) (lf 936838891573641224) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559941) (lf 3309941) (lf 1098979471933669432) (lf 15944059559941)) (node (lf 131954281660560) (lf 119860458373196) (lf 131954281660560) (lf 131954281660560)) (node (lf 1843415) (lf 945846088077295652) (lf 1843415) (lf 1843415)) (node (lf 17249018089) (lf 114359141564428) (lf 17249018089) (lf 17249018089))) (node (node (lf 29138736029715) (lf 783705504831881232) (lf 115462680445010) (lf 29138736029715)) (node (lf 9076653869361651925158) (lf 1135012667535720512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 909832140437930040) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 134148203970572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 1116976278525247512) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 122604673818632) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 111057050501194) (lf 7315742795) (lf 7315742795)) (node (lf 3440925) (lf 7231925407792333471780) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 101167015591986) (lf 1006706695)) (node (lf 1466531) (lf 138550143057966) (lf 1466531) (lf 1466531)) (node (lf 131405666967751) (lf 860285395295158292) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980549875) (lf 7231952413996934955016) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301985295) (lf 3383707) (lf 134153975529546) (lf 5301985295)) (node (lf 102816619585683) (lf 123159932829786) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 1004411579695415334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 91265639432204) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 8265123208911926280208) (lf 1099005860212736104) (lf 10537312389)) (node (lf 11511308769138242387992) (lf 963882476215304264) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 7315693637) (lf 14966931530) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 93468420816916) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129505521685) (lf 8855446045267516456984) (lf 51129505521685) (lf 51129505521685)) (node (lf 1630279) (lf 860285394489851912) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408012) (lf 134155385569396) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3211559) (lf 13959987236) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 108863999754296) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 113261912113206) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1080978823360118928) (lf 114359142178836) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147447) (lf 134149546344456) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784716) (lf 15033172035) (lf 936857587298123844) (lf 1224996691971784716)) (node (lf 64324987297813) (lf 9150593962542034059310) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605853) (lf 882810541734133802) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227619420) (lf 1703948) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 12282159239) (lf 102264782405656) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120764056) (lf 8043744298613848326220) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 7047274535) (lf 16375513183) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 9932865556) (lf 3350935) (lf 3350935))) (node (node (lf 221199) (lf 7600842270470639566876) (lf 221199) (lf 221199)) (node (lf 57729259970569) (lf 1004418174752014344) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911055) (lf 127556167499880) (lf 16040911055) (lf 16040911055)) (node (lf 3309875) (lf 945870281963618340) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 107763280150566) (lf 1106053)) (node (lf 2214830105) (lf 9150503880653881835548) (lf 2214830105) (lf 2214830105)) (node (lf 8634058123378647646346) (lf 778252) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255348851) (lf 7231790284410349322248) (lf 8255348851) (lf 8255348851))) (node (node (lf 2885804043) (lf 3309933) (lf 909828287046959160) (lf 2885804043)) (node (lf 11142328850567594852366) (lf 136352327729216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1613973) (lf 1004403882979688484) (lf 1613973) (lf 1613973)) (node (lf 13872496543863466164280) (lf 114358336978952) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10134659219) (lf 100065222246416) (lf 9003056051943247773766) (lf 10134659219)) (node (lf 65424767508503) (lf 9150449851752004452406) (lf 65424767508503) (lf 65424767508503)) (node (lf 1585320401457348640) (lf 945860937054306354) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105567) (lf 111057922768908) (lf 2105567) (lf 2105567))) (node (node (lf 12416393365) (lf 7084369463003828371480) (lf 12416393365) (lf 12416393365)) (node (lf 1564859) (lf 9150593980134220103758) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040712) (lf 1004418178912763974) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522833) (lf 8560235087493820203028) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 108863060230186) (lf 4630618117)) (node (lf 15100813465) (lf 9298275991627431346204) (lf 15100813465) (lf 15100813465)) (node (lf 114362968260804) (lf 127556167467020) (lf 114362968260804) (lf 114362968260804)) (node (lf 16309182643) (lf 9002749773083725561864) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797112474236461066) (lf 3424633) (lf 13154091076) (lf 9887797112474236461066)) (node (lf 63225878454323) (lf 138552156323916) (lf 63225878454323) (lf 63225878454323)) (node (lf 15101255833) (lf 122606553104420) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 828752495148040204) (lf 2056315) (lf 2056315))) (node (node (lf 10182728842672787832836) (lf 918813493921644560) (lf 134154378182748) (lf 10182728842672787832836)) (node (lf 1515577) (lf 8855355995265201438784) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 945860937456959544) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 6567779561946705330196) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550643867) (lf 9150503878454858579992) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 122609103093823) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 111057922941002) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 101166076067876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 8560118010396182773810) (lf 2617368583)) (node (lf 1315106069256880132) (lf 12080185396) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092566125265038) (lf 12819005460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980582645) (lf 828737104401334280) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892722831) (lf 3506559) (lf 1704044) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 131956428636256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 120410684874907) (lf 1004418176765280294) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 882806686598234124) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 85772107743256) (lf 1237015) (lf 1237015)) (node (lf 106115288719513) (lf 1135019264605519944) (lf 106115288719513) (lf 106115288719513)) (node (lf 6778560549) (lf 1827024) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 7305712375291212873748) (lf 17248952513) (lf 17248952513))) (node (node (lf 10478164982626875818004) (lf 98966515908636) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821732469624815622) (lf 9127321608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211047) (lf 1044950575089516626) (lf 7584211047) (lf 7584211047)) (node (lf 3326247) (lf 134151425392676) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 127555697705016) (lf 13745036271621)) (node (lf 1400875) (lf 136351656640566) (lf 1400875) (lf 1400875)) (node (lf 63227757748243) (lf 1004418175557320724) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986667575) (lf 882780299929878536) (lf 7986667575) (lf 7986667575))) (node (node (lf 114908697059465) (lf 16643981379) (lf 936859786321412164) (lf 114908697059465)) (node (lf 99517816152213) (lf 9297978767246163886132) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725718491165) (lf 114362028474410) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754468946164) (lf 884748) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1253401) (lf 113259898847256) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 8265123241897275113548) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040927463) (lf 1004413780731969604) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 7305793440084505690132) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 9297969746852769595420) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081294923) (lf 105012488142856) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974385) (lf 666607512983797768) (lf 1974385) (lf 1974385)) (node (lf 3522871) (lf 1098992669294493732) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 11140956198) (lf 1138823)) (node (lf 2214797329) (lf 8043744272225569259548) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710789) (lf 122608834625548) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986896947) (lf 666607518889443336) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476787339) (lf 3375473) (lf 114361558204472) (lf 11476787339)) (node (lf 96218744414351) (lf 14362001480) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1004410480049553444) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 1098953083654471688) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013723795) (lf 112159850332176) (lf 9002956974950468698186) (lf 12013723795)) (node (lf 101717107957927) (lf 8265105215404137693238) (lf 101717107957927) (lf 101717107957927)) (node (lf 17248821457) (lf 122607492759602) (lf 17248821457) (lf 17248821457)) (node (lf 2056415) (lf 127557308317708) (lf 2056415) (lf 2056415))) (node (node (lf 6789122479188201341064) (lf 864774696171208728) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1441187619047669792) (lf 8855446081551400173658) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1117024664621465828) (lf 108864469827654) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293461) (lf 9003056024455457079316) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3490127) (lf 7305793452179133595690) (lf 10000343173)) (node (lf 8265006124671490523280) (lf 105564793733166) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1695823) (lf 134153237331980) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 7231889363602151653384) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140973579) (lf 3539321) (lf 111063962566726) (lf 1140973579)) (node (lf 63225878437907) (lf 131955220676686) (lf 63225878437907) (lf 63225878437907)) (node (lf 2039961) (lf 122606553235492) (lf 2039961) (lf 2039961)) (node (lf 8389615675) (lf 114360215437324) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836931263069331460) (lf 1008885487811231760) (lf 1044950569250947154) (lf 10182836931263069331460)) (node (lf 35737953558553) (lf 9298086860234290741312) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990891) (lf 105015709368376) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 7305649324896429572116) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627467) (lf 8265069170114444247064) (lf 12550627467) (lf 12550627467)) (node (lf 11953940561512800755778) (lf 122604673400840) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1126030764498567338) (lf 115462680338514) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3522847) (lf 936849888569131044) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 127555295051826) (lf 10134560903)) (node (lf 15369412773) (lf 119858847760436) (lf 15369412773) (lf 15369412773)) (node (lf 114912858316945) (lf 1004410478975811604) (lf 114912858316945) (lf 114912858316945)) (node (lf 16980549861) (lf 107761266884616) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706439) (lf 12080021539) (lf 14093746258) (lf 13892706439)) (node (lf 31339638579221) (lf 138554572243056) (lf 31339638579221) (lf 31339638579221)) (node (lf 1126021967331868826) (lf 122606687453222) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2072701) (lf 945857082320945164) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 8043483061248158040088) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184565) (lf 1008926169741606984) (lf 136902151184565) (lf 136902151184565)) (node (lf 16443547845) (lf 1564764) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 936849887495389204) (lf 3187075) (lf 3187075))) (node (node (lf 87971467575444) (lf 112160655638556) (lf 87971467575444) (lf 87971467575444)) (node (lf 1035945575865442498) (lf 882810539452432392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927727) (lf 122609640243282) (lf 7449927727) (lf 7449927727)) (node (lf 3359023) (lf 882795694166409252) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205143286557491204) (lf 3228003) (lf 7453367412465659838520) (lf 9740205143286557491204)) (node (lf 10994736881380117200906) (lf 113262180548666) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668770955282) (lf 1044940126843371540) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130743) (lf 7453376393276635529224) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027071633) (lf 7084234350616960499728) (lf 1098992671441977412) (lf 14027071633)) (node (lf 134702591025317) (lf 918833285130944564) (lf 134702591025317) (lf 134702591025317)) (node (lf 12839492374438441746460) (lf 1098983323848310826) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1056887) (lf 114362363183116) (lf 1056887) (lf 1056887))) (node (node (lf 31337759285257) (lf 131951596797976) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109979) (lf 9150593979034708475980) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 1004418178778546244) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 8560181044298291658772) (lf 3326217) (lf 3326217))) (node (node (lf 1564833) (lf 864776895194464284) (lf 1564833) (lf 1564833)) (node (lf 99739700883462732043010058) (lf 105013292728332) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723052) (lf 882780298318807048) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440955) (lf 9002956954059747770404) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 9003056033251550101540) (lf 155653)) (node (lf 1826971) (lf 981870486714122268) (lf 1826971) (lf 1826971)) (node (lf 113813212455051) (lf 122606552645644) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194321) (lf 1044909887320064008) (lf 16175194321) (lf 16175194321))) (node (node (lf 83572078723204) (lf 3211625) (lf 936857586492817464) (lf 83572078723204)) (node (lf 8633913991695749628042) (lf 12885491776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 1099000914557960212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 7748542312855034740744) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 702640711539064848) (lf 909835982554611782) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 9298077846437966217268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778319) (lf 882810542271004722) (lf 778319) (lf 778319)) (node (lf 1007711) (lf 1044943972181000204) (lf 1007711) (lf 1007711))) (node (node (lf 10330428900450345598984) (lf 6715425574329711493144) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126004372998013082) (lf 8043744299713359953998) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076870068535266164902) (lf 107759388057668) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 909808495837659156) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1044949473900167206) (lf 1089541)) (node (lf 6510092321) (lf 8855419025868775440412) (lf 6510092321) (lf 6510092321)) (node (lf 59929625468997) (lf 13959421964) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846332147) (lf 7231862342004387381256) (lf 16846332147) (lf 16846332147))) (node (node (lf 909820593553129611) (lf 3539313) (lf 101162318266424) (lf 909820593553129611)) (node (lf 1581201) (lf 16912449608) (lf 1581201) (lf 1581201)) (node (lf 14430134471) (lf 114362028425252) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 9932275724) (lf 16712114409) (lf 16712114409))) (node (node (lf 7748434236364146507923) (lf 131951059927056) (lf 1098989367538319434) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 918839882200711232) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 1004410481391730744) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 115455969345548) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 8855301930079440338968) (lf 6107144219) (lf 6107144219)) (node (lf 17248559289) (lf 9298240000213807661152) (lf 17248559289) (lf 17248559289)) (node (lf 136355549880548) (lf 945866978798223434) (lf 136355549880548) (lf 136355549880548)) (node (lf 3244315) (lf 936842191987621924) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 891806191956049962) (lf 13221798021)) (node (lf 1351843) (lf 123156980039726) (lf 1351843) (lf 1351843)) (node (lf 114912858300615) (lf 1004393986301149204) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724936103172250566708) (lf 97865662087176) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301723147) (lf 3416479) (lf 13556744266) (lf 5301723147)) (node (lf 100617462112403) (lf 131955757547606) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133398278171) (lf 12819152934) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255135803) (lf 1098968476816801804) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537345173) (lf 7896134284241535614992) (lf 127550597431388) (lf 10537345173)) (node (lf 66524279119897) (lf 9298239982621621616704) (lf 66524279119897) (lf 66524279119897)) (node (lf 7047258181) (lf 14966882372) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 738671709997269012) (lf 17249050865) (lf 17249050865))) (node (node (lf 15944730714125) (lf 8265123213309972791320) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609413) (lf 1004392885984198664) (lf 15369609413) (lf 15369609413)) (node (lf 110016824881924623630630988) (lf 14966980700) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3309861) (lf 9002839860469435924516) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3342685) (lf 1098992670234017842) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 105565330604086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 132505178579089) (lf 909808494965243924) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 9127559176) (lf 2023543) (lf 2023543))) (node (node (lf 18143082815497) (lf 589891) (lf 15570141288) (lf 18143082815497)) (node (lf 31339638464533) (lf 9298023799943902789678) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555816989) (lf 1004403883382341674) (lf 53332555816989) (lf 53332555816989)) (node (lf 70926889492573) (lf 13153894412) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10268893319) (lf 95667712540696) (lf 10268893319) (lf 10268893319)) (node (lf 9150449853405433594008) (lf 1135043453861691464) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 7449944167) (lf 1564780) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 111060607123476) (lf 3285391) (lf 3285391))) (node (node (lf 270351) (lf 131951865233436) (lf 270351) (lf 270351)) (node (lf 57729259987013) (lf 1004413776705437704) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194319) (lf 7248535644) (lf 16175194319) (lf 16175194319)) (node (lf 3195187) (lf 7748542328248197529636) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 101166210285606) (lf 155659)) (node (lf 1564815) (lf 7600977378459460927516) (lf 1564815) (lf 1564815)) (node (lf 8634058124478226456770) (lf 105015708942348) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17248952529) (lf 6567707497755597504520) (lf 17248952529) (lf 17248952529))) (node (node (lf 1006739467) (lf 3195245) (lf 9002902921859335503928) (lf 1006739467)) (node (lf 25841409253391) (lf 119859653066816) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443400389) (lf 860285396368900132) (lf 16443400389) (lf 16443400389)) (node (lf 66528306077753) (lf 9002920909869565952008) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422773267) (lf 9297861653864642740240) (lf 1044943972181180486) (lf 3422773267)) (node (lf 31339772796967) (lf 7527136373262611120182) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 909832140035276850) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 945866977925742604) (lf 2105595) (lf 2105595))) (node (node (lf 12416393367) (lf 8264952076524132401176) (lf 12416393367) (lf 12416393367)) (node (lf 516151) (lf 8265123242996786741326) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 1004413780866187334) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440913) (lf 114359142285332) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 936849888971784234) (lf 4630585349)) (node (lf 15100813469) (lf 9150593952646429409308) (lf 15100813469) (lf 15100813469)) (node (lf 114912724082885) (lf 6174531596) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577880243) (lf 738665111853760520) (lf 16577880243) (lf 16577880243))) (node (node (lf 42333143965709) (lf 3342709) (lf 108864805060676) (lf 42333143965709)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 2040023) (lf 1004418176631062564) (lf 2040023) (lf 2040023)) (node (lf 17249018041) (lf 81370034634764) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944596496389) (lf 810727102596153360) (lf 1098993771758911570) (lf 15944596496389)) (node (lf 9076653869361651925142) (lf 7600977398250670227520) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 106994141370981130044981282) (lf 1004413779926663224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 127550597431308) (lf 2105473) (lf 2105473))) (node (node (lf 85232590957988797898440714) (lf 1134990677303164952) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 614467) (lf 105014367084580) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 122609103241290) (lf 7315742763) (lf 7315742763)) (node (lf 3473693) (lf 7305712384087305895972) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3408215) (lf 7231952437086679138354) (lf 1543577607)) (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (node (lf 8781650092566125297862) (lf 1004400583371014164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104664576181) (lf 7305739390291907379208) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 81605370723237347941498886) (lf 3408255) (lf 14094565458) (lf 81605370723237347941498886)) (node (lf 6863008549520194945170) (lf 131956025983066) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104576584825608357357895706) (lf 1004413778718703654) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 11408850956) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147990677) (lf 9298140877041540218896) (lf 12147990677) (lf 12147990677)) (node (lf 106115288719541) (lf 981896874993221704) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315693605) (lf 1703999) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 6789203541226405904404) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129505521677) (lf 9150593950447406153752) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834058006599) (lf 1004400582565707784) (lf 47834058006599) (lf 47834058006599)) (node (lf 13429788191944845590604) (lf 115461539463250) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227943) (lf 11006607396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3440993) (lf 111063023042616) (lf 1122313)) (node (lf 1035923583015338118) (lf 117659958689846) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1080987069898670224) (lf 122609506353172) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986896983) (lf 7305793433487435923464) (lf 7986896983) (lf 7986896983))) (node (node (lf 1224996691971784712) (lf 16107044899) (lf 891820484533469252) (lf 1224996691971784712)) (node (lf 101716973740197) (lf 7084369478396991160372) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725987057741) (lf 1004410480452206634) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025499227553884) (lf 14093533196) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429642887) (lf 105563317338136) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 8265105227498765598796) (lf 1531963) (lf 1531963)) (node (lf 7449927719) (lf 16376389748) (lf 7449927719) (lf 7449927719)) (node (lf 3482023) (lf 127553281785876) (lf 3482023) (lf 3482023))) (node (node (lf 188431) (lf 7527082315773431414812) (lf 188431) (lf 188431)) (node (lf 1477237857281687620) (lf 105012488011784) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040911023) (lf 1099005865245966440) (lf 16040911023) (lf 16040911023)) (node (lf 3359031) (lf 114360215896100) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 108862791794726) (lf 1138821)) (node (lf 2214830097) (lf 9298077833243826683932) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 1826828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 7305577260705321746440) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885902347) (lf 3342701) (lf 945870283305795640) (lf 2885902347)) (node (lf 11142328850567594819598) (lf 138551351017536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2007189) (lf 12819136548) (lf 2007189) (lf 2007189)) (node (lf 13872528070710259417144) (lf 945830695786921992) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 102264245534736) (lf 114362766164042) (lf 10403094675)) (node (lf 65424633258023) (lf 9298023804341949300790) (lf 65424633258023) (lf 65424633258023)) (node (lf 12987084341976450695200) (lf 1004418177570586674) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 1098989367538040844) (lf 2105535) (lf 2105535))) (node (node (lf 10805780617) (lf 8264961083723387158552) (lf 10805780617) (lf 10805780617)) (node (lf 1564855) (lf 8265123247394833252438) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004680) (lf 108858027245638) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178773) (lf 945837292856688660) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3359055) (lf 13960036394) (lf 2483200005)) (node (lf 12953329809) (lf 98967723868206) (lf 12953329809) (lf 12953329809)) (node (lf 13960323274) (lf 12818677772) (lf 13960323274) (lf 13960323274)) (node (lf 9224480056519836713138) (lf 747672312182259720) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797112474035109892) (lf 3449251) (lf 127556503011396) (lf 9887797112474035109892)) (node (lf 32439284424723) (lf 117661569302606) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711868569) (lf 1044940127917113380) (lf 16711868569) (lf 16711868569)) (node (lf 8389615731) (lf 11006148620) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182836931263069331474) (lf 927820693310603280) (lf 127557308350568) (lf 10182836931263069331474)) (node (lf 35737953558581) (lf 9150503900445091135552) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925351) (lf 1004418177973239864) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 6789140490831622602772) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698127515) (lf 9298077831044803428376) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 13960208479) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 122609103372362) (lf 16846250187) (lf 16846250187)) (node (lf 3408159) (lf 7231952429390097743908) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3539287) (lf 107764085456946) (lf 2617434119)) (node (lf 10773348927598900822020) (lf 112162266251316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8781650092016033906830) (lf 9932890132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 8560117987306438590472) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745222795) (lf 3539327) (lf 16376266868) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 136354475212896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 122606687322150) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 891813885987192844) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910035) (lf 6641530511643681980440) (lf 1677910035) (lf 1677910035)) (node (lf 136902151184567) (lf 963883575726948424) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443580645) (lf 14094426194) (lf 16443580645) (lf 16443580645)) (node (lf 17248821441) (lf 936846588960456724) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478164982626875817996) (lf 100066027552796) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98531217821735768159698950) (lf 12818907144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211023) (lf 1044950569250971730) (lf 7584211023) (lf 7584211023)) (node (lf 3162411) (lf 7305793448880598712356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 12348915768) (lf 40133852274697)) (node (lf 32438747488267) (lf 138550679928886) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470512453668972421186) (lf 105013293318164) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130803) (lf 8560172030501967134728) (lf 16712130803) (lf 16712130803))) (node (node (lf 14026940559) (lf 1135019264605519907) (lf 114362363379780) (lf 14026940559)) (node (lf 134702322573477) (lf 864790089333997620) (lf 134702322573477) (lf 134702322573477)) (node (lf 12839492374438441861196) (lf 1004418177033715754) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 17181942010) (lf 16375513100) (lf 17181942010) (lf 17181942010))) (node (node (lf 13745439023113) (lf 117657945423896) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957843482) (lf 8855419052257054507084) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16577798375) (lf 114362364190788) (lf 16577798375) (lf 16577798375)) (node (lf 3227913) (lf 936856484565254164) (lf 3227913) (lf 3227913))) (node (node (lf 1319067) (lf 7084369465202851627036) (lf 1319067) (lf 1319067)) (node (lf 58829174317131) (lf 122604674187272) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856946281) (lf 738665108095467528) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227961) (lf 945846087875969060) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 134151559610406) (lf 1204359)) (node (lf 4362346521) (lf 8265105201110486532124) (lf 4362346521) (lf 4362346521)) (node (lf 42336231399437) (lf 111063492804620) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255332435) (lf 9002677715489687502856) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624270987) (lf 3441009) (lf 1098992670636671032) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 14630469704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 47834326425623) (lf 891817740586237988) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130793) (lf 1044909887589253128) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 113259361976336) (lf 1044946171204436042) (lf 14161207443)) (node (lf 101717107957911) (lf 8265123229802647207990) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206689) (lf 1098983324385181746) (lf 15101206689) (lf 15101206689)) (node (lf 2056383) (lf 13959528460) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 7527136356769936703512) (lf 1269787) (lf 1269787)) (node (lf 1441222253865320504) (lf 9150593986731289870426) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1117024664621465828) (lf 108858899685446) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326229) (lf 91270471270436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 936856486041649194) (lf 11074084997)) (node (lf 303139) (lf 11677532206) (lf 303139) (lf 303139)) (node (lf 61028197556295) (lf 134155384815628) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681444) (lf 7305676339897124077576) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1140973575) (lf 3187075) (lf 13960265798) (lf 1140973575)) (node (lf 92487031319406406334308386) (lf 136353267253326) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16711950489) (lf 1098983323445657636) (lf 16711950489) (lf 16711950489)) (node (lf 8255332443) (lf 945846087204503564) (lf 8255332443) (lf 8255332443))) (node (node (lf 99516071190675) (lf 1116971880478736400) (lf 115455969427538) (lf 99516071190675)) (node (lf 66524816023607) (lf 8265105220901695832128) (lf 66524816023607) (lf 66524816023607)) (node (lf 8929278100447367282850) (lf 122607895412792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 936838892378947604) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111115) (lf 9298086838244058185752) (lf 14698111115) (lf 14698111115)) (node (lf 11953832472922519257092) (lf 860268901815189512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 68727060930667) (lf 122609641062482) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178789) (lf 7748461263454904713252) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3178845) (lf 11946262578) (lf 11208302727)) (node (lf 1026919682161262724) (lf 123157382692916) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 132506252353743) (lf 891817739512496148) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104664461493) (lf 108860778528776) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892968591) (lf 12080144436) (lf 134154512400466) (lf 13892968591)) (node (lf 64325255864371) (lf 138555109113976) (lf 64325255864371) (lf 64325255864371)) (node (lf 1126021967331803290) (lf 1099000915765919782) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727732084845) (lf 101161244229644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691175955) (lf 8264843990133075312664) (lf 3691175955) (lf 3691175955)) (node (lf 136901614280857) (lf 1117012562409111624) (lf 136901614280857) (lf 136901614280857)) (node (lf 16443547813) (lf 778332) (lf 16443547813) (lf 16443547813)) (node (lf 3195139) (lf 8560117993903508357140) (lf 3195139) (lf 3195139))) (node (node (lf 10738704538) (lf 113260167282716) (lf 10738704538) (lf 10738704538)) (node (lf 963883583311200390) (lf 1004410478170505224) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 1098993770618060882) (lf 7449731119) (lf 7449731119)) (node (lf 3440943) (lf 9002893903664964468772) (lf 3440943) (lf 3440943)))) (node (node (node (lf 84122371432583) (lf 3260771) (lf 936856486981173304) (lf 84122371432583)) (node (lf 12550791339) (lf 117660227125306) (lf 12550791339) (lf 12550791339)) (node (lf 14698602707) (lf 1044916484390510612) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 936857583271591944) (lf 16577880279) (lf 16577880279))) (node (node (lf 936836693155233928) (lf 684626313029550096) (lf 1044942872669552708) (lf 936836693155233928)) (node (lf 134702322458773) (lf 1008905279020531764) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826911) (lf 1099000916034355242) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 107758314094604) (lf 1056879) (lf 1056879))) (node (node (lf 31338296188937) (lf 136349643374616) (lf 31338296188937) (lf 31338296188937)) (node (lf 138001260044443) (lf 9298167931624653324364) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 107758515617860) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 9002902902068126203924) (lf 3178765) (lf 3178765))) (node (node (lf 1826977) (lf 8265006121918684200988) (lf 1826977) (lf 1826977)) (node (lf 99740291179273090748661770) (lf 81370235961356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723048) (lf 891787497707765768) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506491) (lf 1044925280483508260) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 1098968476817391652) (lf 286725)) (node (lf 1237135) (lf 1008892084880998428) (lf 1237135) (lf 1237135)) (node (lf 129207314784459) (lf 122606686879756) (lf 129207314784459) (lf 129207314784459)) (node (lf 141303419314385) (lf 74774038544392) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 83572548509830) (lf 3309929) (lf 891813887463702584) (lf 83572548509830)) (node (lf 1400997) (lf 112163071557696) (lf 1400997) (lf 1400997)) (node (lf 1728709) (lf 1004393987374891044) (lf 1728709) (lf 1728709)) (node (lf 2039929) (lf 909801897694150664) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 7526974222785304559632) (lf 114362497597510) (lf 5570207763)) (node (lf 1098977826827436180) (lf 8265123228703135580212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1843423) (lf 1004410480989077554) (lf 1843423) (lf 1843423)) (node (lf 974959) (lf 108858899480588) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345582600) (lf 7084360455804573614104) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564735) (lf 8265105228598277226574) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 122608700719172) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 945870280889876500) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3424585) (lf 91266713616422) (lf 872488965)) (node (lf 10805813401) (lf 9150566931048665137180) (lf 10805813401) (lf 10805813401)) (node (lf 51132458639373) (lf 115461539381260) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662547) (lf 7305649318299359805448) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559947) (lf 3178869) (lf 1044936275868319800) (lf 15944059559947)) (node (lf 1974465) (lf 113263388508236) (lf 1974465) (lf 1974465)) (node (lf 14430036119) (lf 122609506484260) (lf 14430036119) (lf 14430036119)) (node (lf 136905641238713) (lf 882786895388639244) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1220629) (lf 136349106503696) (lf 115462680313938) (lf 1220629)) (node (lf 135801968418983) (lf 1008911876090298432) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 891817741928415288) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 127550328897548) (lf 1958079) (lf 1958079))) (node (node (lf 3959644179) (lf 9150449835259330035736) (lf 3959644179) (lf 3959644179)) (node (lf 1153027620231119008) (lf 9298276029010826690656) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 1004418179181199434) (lf 1925227) (lf 1925227)) (node (lf 3375389) (lf 6789203550022498926628) (lf 3375389) (lf 3375389)))) (node (node (node (lf 882795696851320965) (lf 3293523) (lf 1044949474168602666) (lf 882795696851320965)) (node (lf 1368227) (lf 131953073193006) (lf 1368227) (lf 1368227)) (node (lf 131405666967755) (lf 860280997248581652) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104933028083) (lf 9002812823478508863496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154239495) (lf 3506557) (lf 127556905664586) (lf 3154239495)) (node (lf 133602945179827) (lf 136353804124246) (lf 133602945179827) (lf 133602945179827)) (node (lf 67626206978123) (lf 14966636582) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 11140382732) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876933) (lf 8855401004873196158992) (lf 1099005860212703324) (lf 10268876933)) (node (lf 66524816023577) (lf 9298276011418640646208) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258149) (lf 13289119814) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 91269397528596) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129237069845) (lf 9150566928849641881624) (lf 51129237069845) (lf 51129237069845)) (node (lf 13758931077) (lf 860280996443275272) (lf 13758931077) (lf 13758931077)) (node (lf 13429788193594314408036) (lf 13960208492) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326245) (lf 107763145932836) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 9003056040948131495986) (lf 13355901063)) (node (lf 127005875298439) (lf 12214403126) (lf 127005875298439) (lf 127005875298439)) (node (lf 1080987069898670284) (lf 1004413777510744084) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147507) (lf 127552476479496) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035172900632860393480) (lf 13691805772) (lf 134155988795496) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 1008901980485648430) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725718605901) (lf 12819185706) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 13288128524) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282175639) (lf 98966247473176) (lf 12282175639) (lf 12282175639)) (node (lf 1116994424628740248) (lf 7896134317226884448332) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7986815079) (lf 1826924) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 13959856148) (lf 3293443) (lf 3293443))) (node (node (lf 778273) (lf 136349911810076) (lf 778273) (lf 778273)) (node (lf 40136939708425) (lf 122609506254856) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 134153237332060) (lf 16040943823) (lf 16040943823)) (node (lf 3227955) (lf 909817290856939556) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 936849888703348774) (lf 286739)) (node (lf 8191210140627507527822) (lf 8043699236229295472668) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8043708269824413548682) (lf 122607894986764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153054011731804368) (lf 6789068426640514777096) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 2885787659) (lf 3244397) (lf 909828285973217336) (lf 2885787659)) (node (lf 61026049810471) (lf 123158187999296) (lf 61026049810471) (lf 61026049810471)) (node (lf 14161584277) (lf 1004400584444756004) (lf 14161584277) (lf 14161584277)) (node (lf 13872528070710259515496) (lf 114358336847880) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570256915) (lf 95667175669776) (lf 108858899660870) (lf 5570256915)) (node (lf 31339772796951) (lf 7896071254737473241142) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843297) (lf 1004413779524010034) (lf 1843297) (lf 1843297)) (node (lf 2105591) (lf 111056849027084) (lf 2105591) (lf 2105591))) (node (node (lf 101715094446217) (lf 9150395792063801491480) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 9298140911126400680014) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820872) (lf 122609506762822) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457297) (lf 1098992668220751892) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 8560118005998136262698) (lf 1409392645)) (node (lf 10805780625) (lf 9298167905236374257692) (lf 10805780625) (lf 10805780625)) (node (lf 114362968260804) (lf 12818546700) (lf 114362968260804) (lf 114362968260804)) (node (lf 16846315731) (lf 8560027915313891016712) (lf 16846315731) (lf 16846315731))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 111063828348996) (lf 81000833945388945089052676)) (node (lf 32439284441139) (lf 131955086458956) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761433) (lf 105014367060004) (lf 1761433) (lf 1761433)) (node (lf 16712016057) (lf 1044916484389896204) (lf 16712016057) (lf 16712016057))) (node (node (lf 29139004497941) (lf 837748700360425488) (lf 127557308317788) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 7896125303430559924288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 114362028589112) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 1099005860212703244) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361555) (lf 8043699234030272217112) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 1826879) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 1044946177043005514) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 936846590034198564) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 7305739413381651562546) (lf 2617319431)) (node (lf 1315079680977813508) (lf 102266661453876) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8191291231262545068174) (lf 1004403881905946644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662517) (lf 7453313342881852227592) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956875) (lf 3441023) (lf 1704028) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 136354072559706) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825607806998102042) (lf 122609506500646) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846315739) (lf 11945787404) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925125) (lf 9150593946049359642640) (lf 12147925125) (lf 12147925125)) (node (lf 101717107974297) (lf 1008918473160097864) (lf 101717107974297) (lf 101717107974297)) (node (lf 7852564549) (lf 1704127) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 97866467393556) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129237020685) (lf 9298167903037351002136) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 860288693024784392) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314358860) (lf 115455097012306) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3260711) (lf 127554355527716) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 13960151096) (lf 13745036271623)) (node (lf 1035927981061849222) (lf 123157516910646) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1080987069898653840) (lf 945860935041040404) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986896951) (lf 7453367386077380771848) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971768328) (lf 16107044931) (lf 891820485607211076) (lf 1224996691971768328)) (node (lf 101716973740181) (lf 8855256909476329340980) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555702301) (lf 891817740988891178) (lf 53332555702301) (lf 53332555702301)) (node (lf 140754468946164) (lf 753676) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429905047) (lf 10201137176) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 9150548943038434689100) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986798631) (lf 891820491177246788) (lf 7986798631) (lf 7986798631)) (node (lf 3383707) (lf 9932996628) (lf 3383707) (lf 3383707))) (node (node (lf 778263) (lf 8043591149838238384156) (lf 778263) (lf 778263)) (node (lf 1477237857281687560) (lf 122604674056200) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040714415) (lf 134153237332076) (lf 16040714415) (lf 16040714415)) (node (lf 3424567) (lf 1044949473765949476) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 13960003622) (lf 1204357)) (node (lf 4362346525) (lf 8265069172313467502620) (lf 4362346525) (lf 4362346525)) (node (lf 1679437) (lf 107758515421196) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 936830095480487944) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033385995) (lf 3211631) (lf 114361558073400) (lf 5033385995)) (node (lf 11745452199) (lf 13690830920) (lf 11745452199) (lf 11745452199)) (node (lf 16443285653) (lf 14966620196) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710125199416) (lf 1044909887320719368) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013707411) (lf 105562780467216) (lf 945866978596896842) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 963870381587365942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 1044940128856637490) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056439) (lf 115462680231948) (lf 2056439) (lf 2056439))) (node (node (lf 12416458905) (lf 8855256894083166552088) (lf 12416458905) (lf 12416458905)) (node (lf 1564847) (lf 8855419057754612645974) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 122608834805830) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227925) (lf 81371108966420) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 11409260586) (lf 4630683653)) (node (lf 15100813457) (lf 100067235512366) (lf 15100813457) (lf 15100813457)) (node (lf 13758972100) (lf 7248535564) (lf 13758972100) (lf 13758972100)) (node (lf 2007157) (lf 6789167505832317108232) (lf 2007157) (lf 2007157))) (node (node (lf 9887797112474236461060) (lf 3473785) (lf 13154222148) (lf 9887797112474236461060)) (node (lf 63225878470707) (lf 119860592590926) (lf 63225878470707) (lf 63225878470707)) (node (lf 2040033) (lf 105014367191076) (lf 2040033) (lf 2040033)) (node (lf 8389615723) (lf 882795691481792524) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182836929063844724740) (lf 963849490866438160) (lf 1099005866386817128) (lf 10182836929063844724740)) (node (lf 31339772813337) (lf 9298077853035035983936) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990887) (lf 101161244287032) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 90169885884436) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627475) (lf 7896134288639582126104) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 122609640030271) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 1098989372571549770) (lf 16846250155) (lf 16846250155)) (node (lf 3440927) (lf 7305739405685070168100) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 13960101938) (lf 4765048839)) (node (lf 10773348927598900822020) (lf 113261777895476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 123709085573325) (lf 14966489108) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905641205941) (lf 828737105475076104) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892706443) (lf 10200834072) (lf 14093615186) (lf 13892706443)) (node (lf 1482805) (lf 138553498501216) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868874) (lf 1044957720237375526) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846119099) (lf 909828284765110284) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 7084252369413516525592) (lf 1677910023) (lf 1677910023)) (node (lf 136901614297241) (lf 981897974504865864) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638241477) (lf 14966997074) (lf 15638241477) (lf 15638241477)) (node (lf 9482761497348356702400) (lf 8560090972305744085012) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 87971467575444) (lf 105563585773596) (lf 87971467575444) (lf 87971467575444)) (node (lf 127008023109831) (lf 9127583752) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 115461539594322) (lf 7584210991) (lf 7584210991)) (node (lf 3244331) (lf 936856485638996004) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9739988966106397196292) (lf 3162467) (lf 134152767569976) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 105565599039546) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470404365078690807826) (lf 81370236551188) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130791) (lf 882780301003620360) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715081) (lf 5756068777307456864272) (lf 1044949475913433156) (lf 10805715081)) (node (lf 134702322573461) (lf 7527136372163099492404) (lf 134702322573461) (lf 134702322573461)) (node (lf 12839366271999406604316) (lf 122606955757610) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16980590836) (lf 891820483057057804) (lf 16980590836) (lf 16980590836))) (node (node (lf 31337759301641) (lf 119856968712216) (lf 31337759301641) (lf 31337759301641)) (node (lf 102816351084699) (lf 9298140910026889052236) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 114362363404356) (lf 15638257863) (lf 15638257863)) (node (lf 3260681) (lf 8560172037099036901396) (lf 3260681) (lf 3260681))) (node (node (lf 1319063) (lf 8264961085922410414108) (lf 1319063) (lf 1319063)) (node (lf 50032947060747) (lf 1098983321566609416) (lf 50032947060747) (lf 50032947060747)) (node (lf 70926084186217) (lf 828737101985054728) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359035) (lf 8560235096289913225252) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 936857585284857894) (lf 1335431)) (node (lf 6509830169) (lf 8855401011470265925660) (lf 6509830169) (lf 6509830169)) (node (lf 59929625469003) (lf 111057050353676) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255332403) (lf 6567779555349635563528) (lf 8255332403) (lf 8255332403))) (node (node (lf 11476885643) (lf 3457393) (lf 945857082992246840) (lf 11476885643)) (node (lf 1581231) (lf 15033172040) (lf 1581231) (lf 1581231)) (node (lf 65426781003799) (lf 1004411579561197604) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130745) (lf 9003056017858387312648) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013756563) (lf 117657408552976) (lf 111057922916426) (lf 12013756563)) (node (lf 135802102669491) (lf 1008908577555415098) (lf 135802102669491) (lf 135802102669491)) (node (lf 1153045214564843680) (lf 1099000916571226162) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023663) (lf 134154378182668) (lf 2023663) (lf 2023663))) (node (node (lf 1946378259) (lf 7600923333064909127704) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 9298167939321234718810) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131957033582820) (lf 122608834936902) (lf 131957033582820) (lf 131957033582820)) (node (lf 3375385) (lf 7305658340891777351716) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 8560172049193664806954) (lf 13221568645)) (node (lf 319523) (lf 112161863598126) (lf 319523) (lf 319523)) (node (lf 12322920488879339946054) (lf 860277698713649172) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13724936103172250681396) (lf 936842190108573704) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3154255887) (lf 3219847) (lf 13288308806) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 138552290541646) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 136354475983000) (lf 1099000915631702052) (lf 136354475983000) (lf 136354475983000)) (node (lf 8255332411) (lf 90166127788044) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268876947) (lf 1134986279256653840) (lf 1098993765584699474) (lf 10268876947)) (node (lf 66524279136281) (lf 9298122889031309770816) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876069) (lf 1099000916973879352) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 7748371182666264117268) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698373275) (lf 8265105198911463276568) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 666607518017028104) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478797) (lf 13959397439) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195173) (lf 828752497564123172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3244381) (lf 134152364916786) (lf 13355786375)) (node (lf 1368103) (lf 131953475846196) (lf 1368103) (lf 1368103)) (node (lf 123709085573265) (lf 891794096455729172) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980549813) (lf 111059801817096) (lf 16980549813) (lf 16980549813))) (node (node (lf 7600842263877932630150) (lf 12885426211) (lf 15570108508) (lf 7600842263877932630150)) (node (lf 29140480991253) (lf 6715425586424339398702) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 860285396771553322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 1044936275599491084) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 5838659603) (lf 8855139800492854706200) (lf 5838659603) (lf 5838659603)) (node (lf 136902151184537) (lf 1135026961187029064) (lf 136902151184537) (lf 136902151184537)) (node (lf 15369543845) (lf 1826908) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 828743702544842772) (lf 3219847) (lf 3219847))) (node (node (lf 10537353364) (lf 117658213859356) (lf 10537353364) (lf 10537353364)) (node (lf 1035941177349128326) (lf 891817738707189768) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110620845065368920025317422) (lf 1099000918718709842) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3457327) (lf 936857585150640164) (lf 3457327) (lf 3457327)))) (node (node (node (lf 84122371432581) (lf 3309923) (lf 8560172056890246201400) (lf 84122371432581)) (node (lf 15772016811) (lf 123157785346106) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 105013293449236) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 891787499184635912) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 8264825971336519286800) (lf 1044942872938086468) (lf 1204243)) (node (lf 828761849185206420) (lf 8043699249423435006004) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 794719) (lf 1004403883919212594) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 1044942872669356044) (lf 1056863) (lf 1056863))) (node (node (lf 10330320810210796666888) (lf 138548666662936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 855786745484361882) (lf 9150666036628746534988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577781959) (lf 122608700588100) (lf 16577781959) (lf 16577781959)) (node (lf 3195149) (lf 7748542319452104507412) (lf 3195149) (lf 3195149))) (node (node (lf 1269911) (lf 8855301932278463594524) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 122605478772748) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200706664) (lf 909801896485683208) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3522875) (lf 90167201988644) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p31954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146291fc5790b4148f62f185e10a7948ee1ca8167065148e643688b3916a22ca91bd23712da0cf44b45237868e0cfc532459d8af2167291ace111bf2073c73252338e1e1c5c3775231875200dc09b9209078129ce539897ca45f13fc3a0851523ae0e821c1c393070548b60fa81ff033529ce549833b14e548ae0fe820b033548a602e826ea44f16042be872a857f090c15f5225844e066a911c6cd07050e9e3a483a6a44315a4028859500f6221c3bcc8670ef1487e01d819101094876197816702d6021290dc2470af209aa3b5c39104620e9a2b7c0bf05290c562b7861b062a14b4132876b11010e161c983849e270e4c36683849e0306cc0ee4efd8e5e18ec3754ef98a8a16523c7c78f12f12be62f685e90a792666120808f04f5261e4c389991dfa106c7944999930e266420c8f0095e30fac2a283c09333107c4c3498f882610542238438930f3c4c78784251df126164cc8985130e2bb41a38af0930f0cec19f8af8930b26644c78985067a261a90cc04102a12dd65ba8b8109c62de290bc7310dd5485601983c38a960f0a3adc4290a9616b41d48241011e00cc3ad481990ce2062909c55f008a0972908c55d0cc5483e083803505d64654906d18d026d1e6e433879a908b1824301872a84ab08f442288990f860952905c3a9084e073c8cd91cd2413206c3cec8010f39481e21284271c0d481629a85370db12c4e29885330db11f6e2c18b128faf0e443aa8239074d1e3e14f8965054a23e4153897b0722236446b84ff0e7a088c0ae85170f1e06cc0df895309ca25da3c7c4ff054a23e411182a712f61cf446b88d907220a7c4b2815d0a2e1e3c3e6897f09e2254c11581dc8f9b1d2437a478f8d9a1b5c4bf84e312ed0576111873d09fe175c1c780bf06da21a443788cb11421ecc3ed88c90f1e227c901829501d603b42fd85fd04e615ac027808f004e16b42a0827b0fb21f5c43388af0ece21ec3e680110a5a09940ae866f03e61c2c0ce86b30709480e2eb838f017e0a4a900c735073d47fe27f873d0a2d47de12282fd23ed47f63f18794a3f7026413c47e3917a1f8a8fcc24505f247de020825ca3eb08bc8f9c0d301f947c68f885510a9a440a8f8cfdb0a923f728f7d1ef21f2153c89c51ef8a92152c87d51ed8246121218bc38d062d47ae3b98812a29b0e248a651e9805a0efa8f3c31b1625479640191dd91961f6a88ac1fb041a03f2879c86b1e3b23143d446c78d921b1c29e426d848e09b2589c24716253c2e78590f923ba43ca785cf0b083a106c78e4f0ba22a10a478551e387220e9a8f0c1eb01d5477e36586f4a3bb108c20d8efaa3b7175c2fe44518a1a037422844818d9e120426d51d9a3b243e42138f1ca3b310942158efaa1eb3c64898842921e9475e405887190e621c28eac3930daa178439551d38a120e4c36b872aa3a3010c1e451cf8ca61bca0f0c63302460b420efc1df03ea07828dac52d236a17328e6c2e3020a04e28e5c54704a947262b8805707a5471e12991c580f2470e3df8773917e1dca8e0c6cd0e5546fe3a286eea37b223c3e051bb9096232c3cf51b98dce10ac2e651b7903a20421ddc3a9077546d644588bd10ed46ce373864284a308f412851b1847a00c412b51af8b5617228d6c3a9078546ae2d685c8a3530efc8d3c5cd23432054447c8af111d1f568d087d4a34b222c2e447658eca22a4321475b84f61f543ad88110785468e342816f065920ae41591a1917a20428cfc1cf0169467641588bd0f79466e2a780370785466631886d705a5465e0838138a32b15441758256a32708640f985150f66232c4345191875e1854083847aa31f04e48c6c7c30f3322643cc46a1905622f43be46998d321a84395518b839e10ac05b518982b619a40c291878d2a46163d18873117146061c681590cd60c6434a87ed119622c2044c6cb09b5021e0448013010d173e34e86ab0e55172e1da91808a47173c29185caa30716ac20f85cca30316e40518410a2f31b541c04115822a044c10747c98b2a45e43e444518bde114237cc50d0bde115237bc6f70e1a1be28bfc167069e066a3e9c50d08a11dae3b587d2a2fb1f44411c867104545ee45e882a903b1d6c40e5179917a220a8bbc8bd0fa945d63b28844a2e715a41e848858b2a1d7e3af88848fd31d943f4481f8ebe207a8b8c7690fb145be41588bd111520c639885fc8f9722fc3e547698ed220c28b5d16b1d6e155c760516d917a1f223f3c7e7115e1f5a8b5c5590abe3bfa8b4c86f22cf22843c7516582d605a4011416382ca058c0115163817e03b2589c06904dd1dbe3fb88cb11810e861c483a08edb175c39e8501017e088c28b886910de1dbc3b688570f1e227c26680eb084617ea4d3c9a706860cd453949a795260ce453249999332269c1a283391325269e4cc8b13066e269a4ccc343066a0d044cc516183ee07fc0ee515f836206d4209515da2ba424c214907aa2bb108c20e9080a15f45748648429215d4576211841d216d456e2a1868d0c79456682b906f05ba43528abc1f9040207728a8d1511de6109c8705151885210947774253847a094a8a7d14f22a23f4c8aac2d920bd454e38a870d05020e128a8c2dd05ce3ea28a7cfb320960b8483b43bd87520ef26f9d14f1be6009c0158ea29be7453c70580311be5453e014802f006a37d28a6c225073d) (ReplayFast.packedGroup 6 0x1bb4375918b011e16b430b8105015a172444591770fc61edc13c82bf0ce2176c43b52d382ce0cb2968c0c108860fa42fe52cf817e4b361d0929d01d54b2e95188a50bf51ed678e87b4a59313c491752c782ce0cba962c05d04d947868f081d4a58715e413652c18332021a95fc15b03094af639a83a0a57708b428f52b98b060eca95bc20101f94ad60d284eb0d721332959d1bd0b994ac611b84630a3d43ce10c90f2a55f0e84956c80b10e21462955c227028a0762954c1ed03094a9e20280a4a54b10042ffc1bf0dae13722fcc5ff0dfa17e2951c21725431cfc1d0529f8dda1c0c2fd529d8f22202a94dc03d04b943ce8f690f303a94a2e94580eca533459c07652978aaa168294ac8990bf94a4e2ea83cd08854a4621181d4914b2034452528f807a4802946c0ef2517459c4378518a5134a0428c52878f46202a942d1fb01054a0e28a928190e2228a93fd1db24fb1e4c076527b906a1e2a93cc2a5010d49de07c8086a4eb177414a52298af248a2939c1d501de459c3d652718d72132a937c139001a02d292ac515248f1bb4910c89710d548768f69215a2d203b2907c8190f51482e02092018ab209728fdc05900b6083a8f4c0110f5147660f9887aa39f03ac2fd87938f2622928e6c01b0101472e2a7925ca38f179430751b9818203b28d9c733235313c428a51958ffe21d28c9c1230c660b4a8c5c6eb0a921bb20aec39302b9263e1da898ea30313fc8c95173875246a23b6c4e10ed9458e1ca921c862b08fc18a50f587d24882578c02b238d29ce123925491ab00bc8c548d38a9246ca468c5492371233e19f9180919b476487a48cb8a12491a464c429242923160168af08adf0e3c2b748c3a46e29ca45fc389240122f611e920e87870ea41e148b5875247a2457c037241522a62d791fa91430eac8b9489f806a4652439c23d2395219e01b91cc90b71d0c8e7424f847a093a149c38f052509ee120827a84f3090413c480f8442458a1e7c3ab079d0f4e1d583d286330e3418c4265847e0992131c23f04c50a561c7829487fb0eb41fe4257847a095a160c24305810af612182bc873f0e241cf439d87120e721cdc38907350efe1d483be88f30ebc23c43d187560f421eac3ab07a911d61d7847488ef0ebc23b44cd8a021332220c50508811e9640787a4901b203c40647ff901e1ffa3f9c80f0fe51e4e407879283e721cc0f947af90e61eba41dc87310752006439885a8f2321cc3c847a390e61e8a3e3c8010f8d1e1e40087868ef720043bd401190ce0042431c86710c51e164338784908f219c42348999142227a41cc8a1107120a645088288fbf22843ef484f916a213a413c8b5104d225e46288c290b3231442c47f9918a1fe243bc8cb10ed1d9e465876690af232c42b484b9196212a41ac8cb10691fde46587f68fdb232c3f64881913222a2430c89910c106b645781ac90bf22bc42f482d915e20b23c0c8af0f01177e45f85de8f6f22f43db40cd917a03323acc8bd0eb120fe45e883e8e172344385487f91aa1c2a43ec8cd0e1521ee469870a90f3233c385487791921c2a2efc8970bbd14b643e852c8f7721ec29647b990f214b23dbc8770a591ece440852c8f5321fc29641f38f7207ca3d2c7bb03e51e263db81f28ecf1ecc0f941ad8f4a06b2066c789019900463b380108ec71d8c00847618ec200423aec75d00211d663ac80108a2f086427f851710d623143d481a303a6230c35d86eb10d2232c3fb82e306e549b6222843886e70e2c1b9437587160dd2267c501099d132e28084ca8943140c25044a38a06128a21fc505087d110e282844287f70eb41fd43ff875a0ffa1fcc3ad07f111ee1d7847a8a2b13fc28a451189fe1442289c4ff0a25493e112924ea4830e4c92040898a1202221d3c391074d48a61239228a4470e4c911526b86b21daa8f3c58323cd47b611191fea29b1d048a651d18c6647b28cdc3a9233546c62a691b0a333092c8cc51c9875647228bcc3b123a11206284848089af0e4c8bc429d872e0a7212ec24504b91156286845487930ec41e444858a12135a20ac3b50829103e1da840e881b0ed4206444f8a1a113a226c50d0899114e286845286570e54195432f872a0cba198c39506610e061c9838086ff0e4c1bf426f848e09ba135c24704d509c61238270859b092c16642d184960b421f0c3b7090909a6123826887670ecc1f044a98a1612a2194c39506510cb61ca832c85ab092c16a42cf84960b3a169c24b05a50a16124828487c70ecc1f143df87660f7a1edc3b307b50f761d983dc88230ed42084413876a104a26fc50909bd136e28484da89b3142426c44dd8a1213728afc3b522bd147e283851e81b30ecc06c525186ae49428fbc55d23ed484e122921283c3092c0f051a3872a468a934c86d0f4322d43d047b58f6a07ca933c0370781499690483c0a4c714dc331485390e6214a3f7c8b50fdd49860d981d6a4bf09a413580130a5e097292ec6410782496e40c88aaa4b3041491852578f3622aa92ac06101aa09b2929c5810af21ac206cc0690b060f8a06ac0d901aa008a1e0c3a9078149461ca867b02ce0cb2927c4ff0e8214528a9c1bb22a54936542896f0676299a925c6cb0de549260d181d2a48f06f4067820e8f63086443a81d3101e1ec2922c225245d490e117819aa4831b341c0451989fe)) (q (ReplayFast.packedGroup 6 0x90c1c3943f191216b497f88870f52164c2ca86210c3e186c39b85f510f6214ca1d83bf1022206c40e877b07a64e8c03d543b884a32ba97fc02d07d220641e04d75805a0fa43e28819116a10a420d92fe976315a41f480510756504c393820d070e00aca208bb11b06094ca1d87c50f7e33ac3bc875f287e01e42c9845501c217cc2358d74a88300ac1d593bd11894bfe2b483e900a21ef43e287bf103a1de43af88a100f601e42c9821b018217d497f543f87260e5ca1ec5b901460a12a1dc56900a2090c2d682530f7a1f143df881d0f6e1de4a1cc75f11420f4c310861f0c3601ec2c985950baa4e8c39b943790a621eaa1ac569075650d2a0fccc5283e0e5c1ca852f04d550d640e87b7114216bc2d6843b082236c29abd3570b2950ce2d687b6a8635044662542f80260f22a16c5af07f950ae29a8410a85337040e78c68a83f3314a0f83c8a84f041c30a8478a84b141406581f2a84701eca10c7730f7e094a8c6c10505be4632a0fc395072e004c134541d887603842f9846aa83715446f65419908e1f12a0bc0110f89505638e8203090e136aa09c395072e160c0348270a8230e541cb921aa81f1b6c32152e1a5c246b2a06c0910f8a1e1405a540ba65a095a1e7c569079d502602f83b2a80f024405a540583260da2a01c17306d150061c98395024618cc16a53ff807e0f222e3c88f0b8d4fde9fb80b09137226c2fe53fd826e495c32053fb8c520b3a9fcc08f016926662d68998a7ef1e043e0518d826e463443953f58d0e0d929f9c3e90ad201441e953e3806a4f8a9f8c7150e464fbe24886b0a7db0f942b48ef8a7d715dc1d953e9910219029f3c64111021f0a9f2c393072a0b3c1668533002e09729e6d3cd06c54f8e09b87990f86095a9f0c6170c814f7e32093dd915a4f6e3e38256a7b3038499753d7872e0e4407c860b05554f568b493a4a7a7259c19d8a50a7a312ec1b053cf867a29429e6c715072a1c8c1c886b103260d829e5c03d2793157412e53c7872a0e5c9e2c05d04d14f0e2eb85faa7830e2c35d8876a77f00e41dd93bda5be094a988c63126211bb635d86eca7773d6c84e82eb1f754ee601a824e90a3032c98948398452077237ec0c110a2212c41c886908861bf49d253b7a386095a9dac04f005a01ec8f583bca76706fc36b84daa4431ccc910476d843e01d43b653b180fe01f401153af84664cea94ed29d073d4eb60d186bb06e54eae3a386f4a7531a0c19853a78e824e961118518a747056c33484a0a7430ab431b83068fe71fcc43a539f867e05643358318a73b1634569532b9162068c35d932aa737163456e539982de12a24b1c4e312c5495635c9254a72f19a4348411d82420474107539589da13bc2708a28a72700fc0425391829a075a973c21f25cd4e3e1ac819aa71b087439a8341073d4e2e1c981b3041d4e260d98384a64b01d499253878bde037422952a781ae4a9a9b0c16126c14e1616b9367229d4e0e1ba93818ff220129a5d34b077d4cae3fb83748b4b085439880ad2655168e2d1852f0b49478610a87910f5e47829bfc415086d4df68b480ea8fe3058433981f30fe20c5a09fc13f028e008a945c22325154dc69b881b905994dee0278264a6f301d40c2537183c24dc41675377825e084c0e951b3843246ca9bac6b90dd94dce0c287a30fe12dee9b98a2d09e62dea9b9c4f109da284a9b8c63109b54dbe38b919906594db641c886ea6d70ca433f82d2a6d30abc1b9536582c24d929b3c1170599488628a92210dd54d96281838b0ce60abc18b87f310fd49563999254a6c70abc82c53618ce60c5a9aec01d02a14bbe200935c906f4bbc41b483d8f4a20f29afc1b9041d49ee93d80eca6bb1c3438884dd04021f4a3dac7b503a54d6e027856b23d1145e2788516a6b30e2c3fb876706e6054c156832ca6af1d7c3dc5307888611042b4930707fd4d560d38372a6a702c49a8c78710354d3e13d804f269b00443ec534b8b2a4d263af8812a68f017c90f53458daa0a0c1c25343807647ec01153418f42201c1cf533f84721d5428f533d846e4cee3a3851ea673213c43652ffa5fe110299bc85910d54be611692f8a66b0e84999c1d50f5e202a998c0c101d54cbe2f982aaa65b4b7c1e0532b8b86473a994c3f108a14c9e020825c8363055c0aa82bf0fd21d8a0d7c1af0362008a992c15903094c8e0da81dca55b06bc0a081da8edb146493481868d8b4ab41cf41ab83561b143b653218e1e1c5c37a531f8b9a4c763c38894a637077c78081dd0dea1bdc0d886c923ee4c661428288a62f1d1c36686f4a62b12e4043467d8cfa1caa1f9c3f32627177422053118c5a1caa987c5dd05254c361158f00a6171d7c3df53098c2e1eda983c7690f514c1601980b4a60716dc14253018eb21ef412b51cf817e175c8e752ffa4f603aa97ec0bf01d54bee0d186bb06e94be63a8851ea5ef1cd497ac3a10dda4bce44b8804a5e320ec43d52ef909e128a976c07501d94bae94485faa5d3088c03a92e78a3249a40c2488d8ebe2232965c73f25954b963a392b0a5c71e843c652cd83d64b32970c25725bf1f1c40d528d80ea4a3296ec20703354b6e1cf928703094b668b2832ea5af032c22152c9842e4b2296ac3cd231719cc0b084a28bb71aec0d1838b09e21ccc10c84ff10d221ac3fb8f1d112e0dd41b981d303aa) (ReplayFast.packedGroup 6 0x30425d8c5690b2509c61388393072e33141ca826b0a6a09a400d828519cd09c61388cc5278e2ec25e1c7d90f0a4fe25d8d431198a504c6b08bd507d2351a138c241198a0e5c1ca826b0ac609a4024940b04e2105ca098bb1179e17cc6808bc31aca351c60885410b5a0eac04785c91796222a5e7ccc528160e5c1c882ab01c22f0c6808241072e33141ca826b0ac609a40248271082e504c6b28d47182215042d683ab011e2c2c3be8bcb8eb20aec3db4bc3872629e25d8d4311ac122261df8bb1102516be083813684e33314a08827088e714ec14242b9a3d60f0215bc4bf0c2a1a1c32042b585ce095a13ac02d078247ac03c4271a83e33141388275057232649e39413048e0e541cb826b24be502c29782d7056a2f6c5e78bcb17be47e46c18bbd17ee00dc0828bc302e648c215acd41072e0e54135853504d2006c2b18537003a0124a05824724be09d415c8c99278e504c5ef802d056e11cc5e185af0c42222469382b51a6522261cb839504d614d4134801b0ac614dc00e80492826360c6d08ddd056b222438e820307a20f4c21d849b08220ad22d7c24307520e5c1ca826b0a6a09a400d85630092504c1e08811103a1edc2d78d831ad116be1c98397050a349c67183d10b5e10ec2088d2a97872f0c16b83950722185c62383690d0e4972623c63706052f0e17c8d209113207440883c088e73484a0993c717be091c1cb839524be0b5c135852f23f22f0c62942b7805a504c9e382b917be0ea41c98397072a09ac29a826900360a142b18537003a0124a058c990e3a080c6848cdf04820f04408881d07a20f4c21d849b082234342d780990f6e1d642398d13056b13741f04275857232649e39413048e1c541ca8723072e0e441998c5904d209ac92f940b0092006c29a856304ea34245e5802d056a43d40b9817b1186360462542b5866608240fd839507221a3491b93d31a3909d61c98397050a2f7c199820903f60e541c8824317aa00b4682827500f61dc43bd88891df21a3491b833d033629dc8fb82b71b4250d467d4275805a090c1d4833307261c541ca8723072e0e440b9817b067e0cec4618ef9147629dc3588883056a0bf43ac8275188d34161998715072a1c8c1c88d05118625a4358817b05fa314a682c20903f605240cd40a981521d62675c02d1036204c3bd875f00f60cfc77c47d58faa0efa62cc2b9278e2f6ca098d6f07d201442b48c99048e0e4c1ca839704d209ac92f940b003614d46828285048633ac9e693d90b2a43d4441802918b247dc6c4861728694f66199820903f60e541c8868d246e36249e9c2fd03354f361998715072a1c8c1c8817302f6230c62c8d81a3ee1ac25efc3e507d62f7a15ccdeb193236041438cf9282636649e38bf107ce01440168395072e09a4135940b003614d42b18d17057236bc208843b07a2207440883bf084a378264ccc991b02152c6f54d83848e0e541cb82fb24bd32662a085451b0509c6a0f8271279a151c2a28c98a79b36042a98cb484e33314a0f8270a65b0fac77c52ff86120c041c98395022e0b526bac15b272e33be8c28180993b1c543918c898cb21ac261fd3d314992f0e0b99258910f014403d481f8d1a2982159c53b0cc50ac60b993f484e30ac415982d704e2207c4438cb505c2345a443c2d704e218dc1ca8391110e323416e82e319224f3461f488785ae09c4a098395072e0b846ba8d08903f32641708d048567504c1cb8391056635bc6c08c990ad24f1c5ed805107d200ac12b87c50f7e1de43af807927b2164a30dd30b0b210ace15894132872185ca21861b193a221ca098d9b0566207c97f85ad287e33ba30dd4430c3632dca20932c975b1d7c9f6461ba8860f942b4861704860ea41c98395072e186c9e38bc300a200b4134826b003614d41428c890b5a0ae43d48ca110462eb42085443a826366465a8deb278e2fc41f38c33085246c496f88b4a87350e4a058d16a87350e4a05c393072a0e5ca2282688c3700e41f2940a85630e4c1ca83970562186ca1c9443288b007416a853704d5510e1ca839704d150ee028817b00f550e6a098395072e34146848c8d1aeb3464134803900ba2f2c6ba825284e30e4c1ca8397059e0b3429b801d04e1186e1c983951b0232d46f68deb1a2e0ea401c8629059e0b5c12b87c51032232461942b1a8260e4c1ca83970486186c6c08d99196a37ac1d493c717e20f9c6198429116a204440d87c723620ac4134826b003614d42b182850f6e16b467c4bad88760f42585c08f0161186e30d8bad16164f1c5ed4b0b96164cb69e38bf296170acc58552ffa78e2f8a5d8c75f0b252c2e01c9413278e2ec45ef881d07ca20441df842517d9207e15983a91616090c3dc881f1763504c1ca839704d209ac9e38049003614d45ef8be308220f9421d88a0856700e41d48b0b0486106c2d582b305621ecc3e382529617504c1ca83970ac615a4138805d17bd0ace20d80392826095c3e28819077e0f949e38bde85630e4c1ca82b305622c2a5d6c61b278e2f0a15cc5ad0752090c1c98395083602641df88110f6e1d6415d82b91615186ea09861b1ade3274443c3eb0c3f00e499682528c370e1c5d88c99175a32dc30f861b1941187e016856907d201441d58243083616ac1df88111036204c40e87b70ef650e230dc02d175a15a41f480510756))) (q (q (ReplayFast.packedGroup 6 0x1b9c47a443d8a1614342b58569199a03646c641cd884e00cc6b185450752122c28584fd0a1a02443cf8bb71bbe1da41f588c50d82204440d8813103a45b48bd877b0f0e1d7c1ff83fd039a131c21e8d9301b2334c2b5804f2892098c9da85950b2619ac2eb81590d16132221ec56900a210f437183d28f3f109c0198c99105646b23b4c48b17d6064493b8dbc821f122c0878da70b56376a371c59500f61a24345943727451b060198545235a206c3c389b8821f14ac2188bdf1a8a109c0198d630a8a13f48d68811103620fc3c38769176636e43718be507d61b0423d800d0216043c3cf85d9039a20f44dcc0e3016120f641e8440839b109c01981cd01ca02ba3cfc5090a1a2d5a360c3eb1766109c0198545235a204c3af881122da2074293850b09fa143436084c50f3e51346c680d9199a013ca248263276a165413a85930cd6175c0ac868b01c603948ec479f87d62ecc21384fd0f3e141c21b8b4e8f3f17643608427006615148d68817110214ac271863d0d121a2c43b887b10d226e40f285188dc72f7c3b48db90862351421380331ac615148d68817110214ac283850b03221b8ca4a8d8d07ca10dc3cf84e3293218f24dcc83b08811e7e2838b4e8dc706440368427006615148d6881710c2220440d8787102220fc28385090a1a11d423d800d01fe057c3718b8d1372087c0bf879f0f422d5c425886d07ca146437d84a28ed32f7c2d587691be152be1a28d748ed314ac2188d45084e00cc6b18545235a204441f84c308f603fc005917b01220fec409875f102e2184440881b0f0e149ca578769265a2f623b4c545235a206c3bd868d0ed205cc0c98bd107d601eaa59c5072963142c25f54af81221b8e283850b00da00ec0c894990c7a190437182d702a2070c05784f72957030494547698a0e142ca4c400f89860eb464c882f0ed245d43d4800f08f5529e285850d0ad615a466480d91ae137161d694a502221d8a264c4c9098e47626d6c03b031e365e02e80849a73142c2868cdd01b2368a08cc50b0a1204625f7c11705a510c66d68bdf1ac637a4a5384931afe10742a191ad10261d7c40d8787250234e4343843117de0fac2ca44319b5a35fc20e80910a0e14346e284311b2e17cc07c846c9b2f4a042c783e5268e365a6e2c5070a1a371423480e1016134e65ef8dad1ac637a4a5384931afe10742a191ad10261d7c283850b29561a3469c94ad832612faa55cd631afe52a494085430b2952a6283850b07d612fc0c88beea94f00cc2498d7ea503142c286856b0ad2335406c8d9698f34a042fd4bdf892a31e46338bdf1905529626191fc97bf02442108d630a8216aca528c73091a316c01991ad1022206c40a917b0f0e2f7aa52c5ab075a32648bd88111192124462d54a38c52045c17b82d2a9434fe49a883c28eeb1dd403c43d180ae15c41e8549f8c2a273c8cb4763a2ea1d8aa4ec761105a510a91cd2390d29526e0b994998d0e12faa4bc5ab083e130c1fc54958a16143499a54938eca205aa48cb0113da139457f548f820e04caa46c53b07c150fea1f881aa91714242869489814616e420a54878c520b4a064c0c501921d62a42c50b0a1251a2a41c50b0a1214341ed83dd0a6a520600d8414a8ff00e49ded3bd2359495e21391ac939f495c32149c98e361c4c37a495b92b6273c4e284f11391273e27284eb139d4c3e065930ea8fb142c2848b6b09c62dc2a3dc71b0e261bce32f86f29437142c28484e309e2286aa3cd20902651dd63c08774a8ef1d04a3ac2250d8951ce605839ea8e31cf48f6946fa50217f2a36c7810ec14a5639f839c98174a54404411982320f82319c50b0a1203fc08381051856302c31983e0a8d7045c90c5469876e4742a33c2a506d54cd602f83dca59b13cc05682150e624b3499a54658cd2056c39d8347073e201c3d0884f1166061425183e90d29518e36b81bf07094bd639a86b925e934262a58d08a573118497c496380d24ae24adc95b12c625728e0c74523814ade0fa92b6a8c31d34958545f80ae098aa2ec6af0b41516e14b826c993302442108c988fcf0b043f389989c1b383417082e31c15383670682eb1c3d5166295847aa8af1e643c1518fa31e46c2a2ac83f0f291fae42387eaa8a71c7c3075451a31e095aa27c5b9082550762d584232886065ca0e85c8832f024421180b0831b065c0c6820ea88702442d59442a89b15a41f4805107a1512e36686f0a89315ac9bd54478ad20fa42ca544588be0f7aa21c42307f9510618d82d0a87f1e7409b520da41a46c2a1cc429077d50d638b870f2863197437854258d0a4e62a0fc5310a5e11141ef9413803610429fac031005637ea140c28103760dfa9ecc55327a700e412b53cd883630d29e3d2bd0ece200a91bc217266947f6088862108f543d6a12887a9bbb106c2d585cc9b5f203445d4d89872a0e441b04d83910222426c0c73b0d2222ec6b7c80d073d34ce39d839e9a5710941e14d27898611ea68ec105006e04dc8fe82be9a2706440434d0da2da098a684d1ad23421722682c5330a6e168267cc04f02f601da671c2a90b3d337e346864097bf223c5ef4cc58b5a234264cc4c307fd3166a1493f898a71f1c1284c4ba37a17225efc3ff016a13ac8c14bdb81c22f3e1cb839105552f2e2d685ab19f250fc6d74271998a4f1c1388bd5004e) (ReplayFast.packedGroup 6 0x463601a918ca64b086c99252cf84424b3a9bec22326f953160188252998700d466151c18726470292bc03324ad37762a58ddca71f08c49c743f381960fca97ec22125f948be111922ea4bf091492f54c18aa653029ccc68527314fd601c93f4a57b085c95e54c3845a4c8a464c3a9119122a612088a8913f08f444f543388ae50ca935c1271741335e3a4926a876f0edc66b54c180720efaa5fc5690ad6407a47ac54511e952f62a992e0a977023c2d68278a9731554352923ea96f15cc2ba872aa8b715e4a2d54b58aae4ffaa54c66b062d479613e9462a1ef14549b68442a1d70b941748e32a0cf1c7c38c86352479419603383dca0c707fc0fb81d89d2315ec1ef4e7d80c6083a738c39b23ca15ba736ce6d1ce23a441f490f69ce339f47384e6da0c639f473650639d2243aa7cdc35104d5098e2b582629efb3df416f82eb20c93df67c782e11ea93d4e7a982e105be3df27a9cf5305d6418a7abcf9b20ce0bac7ab4f9b85c20b7c7cd4e9187d60f9c8844e7d9d220f9473e5421a84201daa53d31105a5528e28680d3041d526e10e8180a73312249cc48f7842e088410e88f6a8b3217c42152d18baa030440588090f2220ec44c92d101d951467c48fed05d644caa1dc5e70a7950ce20092ef0a3e07d40fc84dd0e321f4a9bec0bf26fa47b29afc0c10baa110a970c03925c1232e11788cb276214249af53d38456478a9a8c0c101921df405853498e724e5a92ec03505d6527a8e8c617057d467e283850916b628142788b5e9a4f0bac1718c8e936b138c4da4cfd820e349a674c83f08f1335608381051a29189e28585090c4e0f82666c6290cc5106601a94508573124415c8d44870b482409c42b9870a333469c83e50a8a0eac2c38419049a2e8401b82b9078220445ec8cf719a910661c28cfd1a720f942a280370782206c3e38cc3192d0ae60168d3907ca151415c943a870b161c691849505fa00dc69c83e50a8a0f0440d87c7102233341db83ab070a3354126841927a5335664b8dd1050e340c6b38ce90c422eda666c4891aad330e17282569983157417d825c870b0bc41c244199a060b7c64b43858e360814314831b05a20b3c00e8384876f161c1db810f180d0ede66a8d39198633241f28587262615141e0881b0f0e0edc66985090a1a330420c8ccd081e022c66d8c070856467a20cc509098610645a64cc1876e334c661858719924c4c69c83e50a8a0f04408917b107e206c3c384172692301c0e78ccf19823332667c4c328b23262660d48b27f23302661c3b719a6049c6e881fd040a124466e8cd50a8618546678c0703b2073c661842d199a336c007c5ab001d330e66a8cdd0e361c4c66d86ef08561b9c50a43b79a72161c2438cc90a8a4c4c1f284871992142c28483b723a2330c9a485070912337417186172462526c92e53498a161424083810519a651a46615313806e2e821c2c269052e0e12360c50b0a1a1b02978c02b0f3d34e6285850d1a714a0617d93caa49f124c17e520f833200fc6cb4dd18ad215ac2b1850b0a1a37441ed8cca9bd300dc1e088110fc6041415f939f24613746286850b01b235226bfc035026d34e66a480d9198d33f62c38ce499ef157417a929a99eb1ac425f4ced809e508a672c49505f932ce3bd8824976f09042a094329743043c60a4b8d868228c69a081808dcb2e8451842fd97fe043e62b8d67176e043c17e8d632916322c65986e50926326a372c42b0b5a023c2a083a9006650dc65f848b195a23243ad8811103620541b6883f0f0e223ca5180b50b9a323c27591fc85fb359c17e810e8dbf4d2477c42fd8926358c2a0948b05fa1b7c67b8ced0752122c67a88c9102e220437286150c791b96a4591f719f918f6373863c8dbf124c6b1848b0dbe1b9424a8d8a8dcb358c249848b0dbe2e342a086e50c2212546ef86210eb6347c1b6811705e60b4a5c6cd630ad615a424a8d388dcb0ea42d682410dc91b7e2d682410a821b7c1d494372502374430a86e5a41e232236fc5ad048215046bd94a70dbe35fa17ec4931ac61504a45848b092a0bf46768d7b294e35fc6c582410b5a1b7e1d7842b0dce18548da42fd8d0e1504a4583f1006610a437283bf103620543c3888f05fa33dc67e868d19ca0be40c985090a1a23442d384150116008405a81c324310bf62148033296a1b7c17e46e58a0e142c1f283eb290612fc0c88be08dbf16b404784290066150428384fd0a1214348b9924f077e1b9436f86671022206c40a91770f0e223c4cc827927f22c2c2e4838b09d613c405f85f5171a4bc498942fd8d0e37a4a5482fd26a152d6214803309161a1ca1b8dd1295218549275437875233148d088c8a6a316b4343854122e6493c36d86112421493e2d682410a820ea41df8811102a1edc44785890b9136f630a86409b1f013c5784ceb885a31b25efc81b0f0e2c2a5dbcbb7021d2e865d084e517492edea45824d05112ece3c287c504a52d5e08b8150937345eca2148f587d622d2462c56b009e098a3cfc54704a51da61f58cea8dc70fac1f28d8f292a2f9a360cc8701b2327a264c2250e820e7c8eb924e898f4d441df443d8a0e142c218c199097d043e0878c56839b28242728b60821f124c2188bdf1ac61c6c389848b1a8a0ea42a28033084e043c0e68da71b7218548d68811087a1edc37784371b6a)) (q (ReplayFast.packedGroup 6 0x95a98fc5ad011e4c7c058556b8a9647c280fc051009e407a4aec95d2ad5568639e946e98171cfc60592a2ab3f052491644a9895212fa677c33f19dd55ce10e83472b3155aeab9956aab3b546c2c6946eab3716342fe525d8aa2073c92e55998e7e0e7a9dfc553277d565e39f85fa9e0b0f9c78252eb8e7a4baa957c2250e824abaacac6550d61564e45292a0ab2307dc10380fc92bb55cc10e821712b911fe23f84beab1f09f49c444cb8d72069427584caaafb14cc16954a9843a085c4b05195a366465497d416383fe081c05281628b671c9c39285b3050a55f404d820e83d352a40f48372930f42bc4c3558d88c210e2ac5c7f92759025e1a2866902b6025aa0bc05704c94e5e03a8182a30b056c8c2939687ef0fdca0b51a9829a077a384c72f23510c5e384831696871cec5a148bf8c761cbc1108343117e56266d79396920708741098902ab0f115c99f504b9eb2412c16f8fb28c9b089428c41878e3219340c3923ca4731ce43349238ab07560c4cd55859cb20f9c8414e838cd23a0aab0c2c32ac20e0aa82c0572a0943de39990f69d07088c74143d987b201aaac1c34515e92d0e3978b428df700c437d558185860a02abfd0a71dbe10a483f557d813e55c2abdcfcb20ae0b8486a46f38e321c4437954f7825e53da1f1c57b07c527d609789f4aaf318a41684b418e721cec5a041ad8e7606b2abbc05115e155d61a29540aae7089410c821f12ad55c62d98284aadf15ec1ed55678a5e559aab6d0771eb20b8c8254b1782b6056458b464d8c9a46faab5c9a3042627f2518c15b146126261a38343131155a638c87110de9559e29885f0aacb13cc2758b72aac744341f390fca42318a490855158cd20f34a8a84a2827b058c09e8022a4470b0c911956183fe0cb2240c1bf09012bfe27684e315fd557e27281a52301534ea698692aabb214c405555b9076202aaabc3cd2aae1462aacc5730b3d555e9b692d6827b04f40cd5549869e5522677c1590cd633baaaac34114c1554e196832b02d609b2aa8c733025e13c4a7b5325a64a1e22aa7c7fd06e5550639782192a8155361618382aa97091c125832aa9ef084c28a886d10d61e8478e94f703015506278863b2a821452a1dc5eb287554de10d9536a4d349a40bf4837906e547a518c21d146135d631d8d74946304bc5185549858e4b4a7f0cfe107ce3f6241bc669109622c434a46fb8a9a094a34bc0c1106d1a4e34b86fb0d25551e3348694aa871cccaa15545836a0762aa1c4ed0a215506436886b1166225c34887011df954fe065883782c220daa9ec3f110a153861a394e0906f0f343398836862f1fbc18b5539aa7212fa973c73325cd54ee84c908507ca41f2254c487095154e623e9424aa6f01d48dd546da8da02d2677ccef0d2154d639c8518aa67008400e80deaa630b0c8d1503da08e0fac81e552f82de0cc2a96c46104724cea79dcf431e760fa422044a182c21282a95cd75123d1ec63d885149f630d543584f7d843e086c4914f578e722b627a1cf571e863ec48024e0d9efa3fcc79e82e31f5d32ce6598078888338342204e019c023c6c1f58efaaa53017c2274fb185c60bac7d8552785860c1a41bc837088546ee0ad951f23760612a92c4f10991548e0ac92e6aa3f056ca8f552182b252a23aec7730eb9547e1e6951d8cd2128aa8dc73d0a3154660ac81809ea71cf42884f439eae3d0a79dcf531e75545e3f78318aa2b07b42214fd587d60fa47ea53b7a76e01daa89c039235943e687c8e92aa231c9c392871f0662543e1bb820eaa1b19ac19f8694aa17047c1075185a30a06128aed15d1dc23b4c20d8ed6aa131b7443b55079d3a3a242118e04aa0b15c41ea550388360f0aa80c02b25e20fa402891c4a9ff05bc1974d0d9a1a1ef2888c02b0062381a783cf2d1c0e0fa4783510b9d3a43fc1f391108b8f171c3e050f9a1f20f9c885545f8ae2517aa7ed07d1ca20f9c84254fb842e22faa7cc859100950c60188bb3161502ce0188bb30165387635785a29c1b09347068e1d05be391a8ced19d07fd078e01a8252830f1c6438894308307061c0f18182a9ef07a40e953258fde52a228bc7330a2d3f8e39d8fe2a5b725ec548833b14e142068538e5707d642027f1c21d25b53cee7f18f3b05c63eb28c3c05b09513a7e4b7812f13b13a0e39c92389cf301a413647618cd6461c99244419c1a38ca0d6c39f1b5e1a52098ce831d3e0f9473c40978c761cbc060850504361a4445c88b10f4620ec0f993c110ee06040c284410206025c35c812f026201bc0d68760a9eb019c25383b2a9e71cbc31d8690a9e3005400d8084a9df19ac0ac91d8a9db017402d8330a9d71ce4a74c21f0a313ede7da8fb71c41539e3e888232391473600a91cca9cb38cc1f38fe29f6f0f9c7db54e3890e5092a70c21d0d89537e1e684a2a9bb045c1684115822a0542877c3e907d643ba362c7410d89536e25b846ca9b304741f054d782920c2291cd2390a3102de3358694816702dc00180b2a9ab00b403c91eba3d622d2a69c8b31139534611481d6a99f017c1ef54cd8c2e041416054cb8b2218e43db54c9820a4742a63c8b10d21508601594209b8b090c6e2518f8062463a906c03124191fc628187f0a51b086c946498f8b62263a8b9c54b22e5337e2a18cde9ce30884738463d8a9218f292ac4e324a9) (q (ReplayFast.packedGroup 6 0x19f6285867c89074c4416a41e58c2a041c9fe41b98372120c26c40ef8aa6495a074c0e903ca03ba34ac737100e202445988992c0e1a52b42c38d02b21e9293dc1ff070548de39a81a509d648da28ac0c124f64d7a266c515266e13329c1d2a303464e0a87bc5dd21ed5a0e36687cc84eb15141f58274acbf1d3cb2f546f8bae1cf4a37960a936714d429d82d32aa5262e4c595551365262e1a1834713154d0610e9340ac470ec44c341118222588a830c249048a0a227bcc24d1e72418416f8f78ad03152c2a2854f229559fe2148ff0aa170e540b4950b2cfb19ec196567b8e320e0ab3cc1af03ad59de22e92f8aceb153462586faace715ac2c9567187260e5417782ccacdf0ee4466566d8d4a4a5a47fc21d044223faa9fc5dd2a7d59ae2d685ccacd34c749fc56678482023c3ac5665a8ae04daadcc23f2b71598e2af8045079156ae16b9212a9e7142c2869656a88f4d4c45a530b8c1611b2686c55127ba56aa458c61508f51fb62a392f12616511a157cd0d04a507a619c82af0cd61aec0f488b129e507a63f687f703d1598627882192441475eb0591d72b3121660da822d03b5213642c884cacaf15dc1ed41bd837a595ab2fc35527a559761a687d6acb706fc36b83828ed70d7c3b556598aee5022b2bc1b9004559562f295588ec30cfc3b044df8402137a367c6cf0da614f2b29c54f24ad59460698452ac9f017cb1c564d852e39e2b25c4871851592642388aa84f3023c13c564785d2337ab22c49318ed590e3a5860eac83017c042563f807e57b2b18d6310f79576617595d8ac7b122c640563b9852122c5fe5639807a0212a2ad455232d46962d591a4ac6f1854280850308e9516628085030c2a58bca2c8474ac5f140427f962eac6b589cb19c8490f8e227ab18c6150a02140c41f8474ac5f1b9c27a43f98a0a14042d583f8879f141428183ceac5b158c2cf562b839e589ca2c84f6ac53073c27b56278a02140c0838476ac4b0fec8bd885c812b45dc04a827b034e1d62b11c621057d58862d583fea6f71f1c97847698ad6013c408876922da4dea99cd51b2672128a5cdc0cb1735587e94d852f25894c960818101020a4c92a27c03d00ba020a81fc3950cf61caa717c0a3289d01a60348e2ea07716642cb853c9fc319e43584f518ea2179428f81f908a53ce679c82eb05c23d427eac49303b138ee81d903f07d238ea713ce271faa3f82b0ec19903263ceab0dc91100ea259a717c58307bd389e7178e2507ca389a79ccf3905c63eaab0cc5350a621682b0bd311059d4f7e2a893de94332d7c1e68b8e8c5f0f3450c462b8c5e18ac395476f884a52f2312c72f0d764bec3b786ea8c471894311872aab13088439d9589073d49d60659274a8eb1cfca3a56158cee19d429e5613873e07b440387a126f158463a7835b27a5583e2ea85faa53b088494e560d86ba168aa8ec357258d1a860cb86a128854a7694e80eca513056ca8e51dba512476a9bcc21b26f1582e39e93a4ac131d0c377468f8e6e4e94436886f1166226434796078e0e17f2b02d19b2ba213e2a50c4292941580e1ed956f2c0315fc39555858a5e0972846d585211957fe2c68a5eabdf57bc55255fd84420e82acdc2210e7e4b441d055158e6e566a5cdc5dd10a22e6c14a489d8baa1cdc2c685fd113a228c4279514a9a7534c2fe55fba53a03aaafcc1670335114622b8450aa2b20eca8a55f78b1a1a52afac5d51da557ce31482d4abdf57bc52955f18106016402f8452abdf2a6c5518919117e2a12af6c05f010557ae32986b0abd3194c37b559d8e6e5672af3c231074d579632f86f6abc7195437b55e18e7651d2aefc5990b2e1b1aaeec16706d54c3e9878851173720ec3f0413b8572358a09ac13b000a04d25a2c73d0e662d12515cb9b174a13ac51555db95ae13ac4f14cf9805233e2adac5532b692d0e39c8b429207086c481521185ea48425a0c737168151ae179946aaa430cfca9052d78bba4b5aaecc02b10e5552633f9548a9ff1a14a7f4e798b0639e29a8c08d26a120f6282883c836305640d8518780be461aad0d5a12a35575e84d8ed9085241f2aeac2370a3d2f7e5ef83bea4d3087c93455d3802e00740425287aae20a222b9c5730aae167a00fc019003e0212748c05f1d2106160c29287073556c602e95b0aba3217c40a55cf89a60702ae6c1cf0272003405751f393c613244eb4f53846e117c8f94c798e7a31e47a9457d8afa09aa587c15b161d4a0e39e92830bf5572e5428aa3067a299aae4ca8515460d1c4b748a5914a5662ae3c2c32481053e0a78046ab8b15ccae1c5590b3d57069228a9e94d325c4543833b14d156fe5588a87067a29a2acbc57b089617c2769c8a5254137de6fb83eb1da551965478a6f067a2b52702c2250432275a6fecdfd07ca3812889c3eb07ce444aa16c21d28c92296452959681330264a1655bd846a0e9aadcc05723d1470e8e1824ea98356e41b453d992e22ac41a38a869f3f013c0288f9ea5bf4f6496f94c0ab770c24adcc31b060d56de2a3914aab6b152c2a29002ab67151c2a6855321fd56c62be826cab5f185c32155ad910256ae30a8642a843013ca10503da0fa39441f590989c7f40f471f55a99cc243441f590b0a38b00ac8e282569b8b02646e24d1d861a3472ad3c037239547d622d91f4ab4b152c91855a38a9a) (ReplayFast.packedGroup 6 0x5ba605f921c9cfb13bcb7442b18b2a0ac403d406780ce39f28f0c0ad23c14a56398863b06861ba49799294aa9b06fc36b954cae47089cb90d22d03ad5c7e12f92270af204eab8ecfd305c63ea2b8dc0db004550d614194350a795c660da92aa899b069410c84cca43b088c90e5717a0c233343638cdf8e8a1bd2456c55105ce22b466f40018002002c09b5601854650f259ec10708f52c4629c85790aee01ac0114ae396722b8c588953f16794dd639885c326e9545638f87110d61039e060815b00ea0af407347f389da1fca93ec21b00ea49f4a8a54e7a9ce505aa2fc5790b3d45f62bd96008c8f45f4a2f43b18762191a367c3b10d9d06f61d881bcacf30ec4b3c41af876206baaefc3b12bbd58561d89614a5b30ec496c41638762058a0c3c3b1030d04f61d8813ca8770ec4a1d48cb8762232a833c3b120cd4ec61d893b0827f0ec409f4af987622be29a1c3b1268529ce1d88a72a47b0ec491e46c787621b1a8b2c3b122c9008e1d880228a7b0ec429e48d58dce148a3c1c8d50dce1e0c3c38881112a190c29588d0ae2b33146c1863c8bb7176c8d9571382b60612a38c4f128e15c462698498830b08740c256e384065b8ab87c221073d5bae39a95fca7fb175cb7551d78e6e4ff2112c22523ad0ad62a382b494631cec51856d580725b52b5fc3512d7d19363a0864cad470d4cb5157018a8e330a47fc22511fd3d4622e8f50968b1d045a25671822e59c206ac3b120c20352a77c38d29dd573601795cc8f6308643d841b1848606c2518c34714613f8e1a38fe28fe30e343f856e581a61f4ab67c2330a3d54863a391dea9bf1b2c3e653a789d64dda13bc37304ee0dd29d0c14503bd4c8e0da8838a48300cc9fc4faf84564c8a13bc2770629212e060929c90473ebc7dd82db1e791fa6103829c8f9f0884afa47b98e8a477a383c4eb2dc909261258249248117a62f4829c87eb1cec94e43838e2e1c3cb678382857b0f3441a884b08861c1ca6f41a7ae024e9a0bec739016d05de33581590f421fbc45981812a421a4409393a080f3185c1f385710a9e00b41d4804f047e0b7418694170fa21f3c3e588230ef220643f487b907a2221c03c83bf23a20af42ec83f5018205f40bb81a710791a8e25289628d371a6c351872aae1b2d8c50384eb16b55ad64b196b5258d51e633b8584878300dc0839479078140ee01f80828dab0ec436886d5207556e62b895b8ae173bac86781cf1ecd5c2610c8217042a24c2a39c73f28e55c1eb838e5b07d242d2b83c3e707ca399a83cc54f07813b561f490789cab3b7c1f28ed49c9b39341f28e54a1130f9c1f59088ae0b07dc8f142358e9e08d48f155958e865652821c3eb20855c0e3a793d2ae0345a44074c798b8631e29e3c389034a4f1ab7fc67b065d47ae01691eaadfb1adc35a87b8adf719ac19e8690a1eb141487a475d8eba01ea1dac73707695be610e9598ac4739cc73f83e51d2d555e24a86f691cf0b0c17f47618bba555a073c78b01cd0ed62c687608763588c1d883b5086e239ab11c3b52c455bde1bf838103ea1c348f150f58bba43d2b7ac12703bd5bce233846f2de3034c22a56ef8e6a4a72b76c3cd25ad5bae39f85fcadd302b49be56e7842e06940e956e58d721cd4375568d80625a329c0d38127595b8e102872aadc319ec19556dfa2da505aad6d5ad11215b760d9837ea60308f4018809126015b6e2a9947eadb30b441858264890b4664242555f8e66557a625c02b0a9a312c12956d78b56106c2e4527b85860cac194871724f55b562a98252ada7152c2e491a1116947ae8f5807aa82f15c4a0b56d1844603aab03d6072bed09be191826ea507088c94156cf83ea478ab66c35b0fad5b2e2ea92eaad9346cc28b85daad8f0b0c18056c5844603b4b61d16710de582a37ec3cd0dfa4b52b60d0fd1ce643b61f490ec8df3037437c56bf858659f2929c67b0656494caa947f38b864a0a384c21f0e121fcca9056b9ad722ab2aa2c2272a8954c61a895309fa33dbc7e882eb21d15af61a19476ad7754944ec56b993b6549455956b785860daab5ac57f0d0a5022b59ca7903d22a92b58c21909ca1ec2b57c429083a36c279cca3b1e722a22af5c7432bd55ab60508414ad5715fc33c9408a83f10b4a0f44d189a212629b6ca3b25ae2a2279cd36d25ad3a462f28e9097873ce45e155b586820cdc53255b3aa4a2402a87c34514a1187e2a9861e9fb70c94a874fd98cae1582159c53105651946ad995b51fb615047ec46478c8e194429e56a995b20d1452f5353919200cc9a956a78a6a1052b52c0910161020601e8080aa6b00cc8b8c5450ad62222454c917067a244a04cc09922e222a21c2c037084e0e141df43e38bca0f8a8edc73d23b554be1119534a4cb499409a4f798d0a54ba36fc3eb0dbe23d25e1cf791fb926665e18998ad4708c4afc51f98ab247e2b50c28705395a7e00d801501055a762229064ad371114b4cc4690552119ab4bc44500d15a563b582aaad2714dc299859aad23182c2d1568f898238baa0fd41f088a0f24009801528560f7ab46c61527bd5a2e20b9662ad131e6c09a568785d64832b03c2e105d63d3aafbcf7105be417aa8ec67b2a3949461619250a7fb19a4afb51cf842a02b48e74c53834607523b5c74f0ed522b662988ac84c31f8c11f8617020a1edc3ac826123a1))))) (q (q (q (ReplayFast.packedGroup 6 0x204416b8be1179a45b41ee862900920074b6c4a1b8b0e339408c4a19839a2d724cec4e313c1243628385092e1a467c27284e31415242601893de8f531abca0242b78332098e283850b0d5e12fa08cc2630f520464a798da282331ea415b826302322424a79849318c122c6b10800d11612426a798d7082331ea413181190dce53cc6cf41198302105c08c85512a26205c44083b90f52098c484890d108e1262486c50b0a1a5214b2b8d0a9213154417095ae8f53046415b82630302105c1d587a9121226742a8884718b6311424c95130ae211c4a42890d0c2e3132486c551047a204440b87b71102190c17087650b5616b4486948b19c1267613182b7190a211e283850b108d24266b68263056e141c28586e71906211e35794ac8f531ea42498c828f530eac11e87130e361bbc28585090a1a15342498487190a311463986e70ae218543d48a1917311ea66398181082e130c633948b189216b48da4119856e10f41998cbf190e32ec6208549023208fc48487a91946211c1d687b7114e18f434385070a16267425f47a9997e32ec37381190a92060420b87a92906327a3d4c909047e286a15bc43d0302105c15b8cbf190e32ec2a4823f0dce242444887a91946520c64f8a1b87562dd23d4ccbf112208fc65d88470f51224630a8617112232b2423c50b0a1a158c2b883db193d1ea61d68909197e15243d487b7108e229c67e88d3195a521469349098b5616b4651948b19150ade15b854d0aa237c215bc12704c610f415b8909290a5cdc0c08417297a121c6c54909806a141c2858ddf0d5e12fc083817304a61f143cd8133039e30f215bc2630a0e142c15b86af097e05cc45e43b78c2e5cba15bc035024e10f415b82eb006a098c0c08417076e1b9c48488d30c8a14ac34385a30be617149ed8894921b142c2848d0f28d2369a484c2eb006a4f721dbc4871bb5098e21e8263076d1d9628585091a3651a46ed42b78302105c24c94852e6e4b8412b8d8b1b0e341c3e186e70c2e1d9208cc6110c2a046465642639ac65c140fe82051212098c602810f039e049c0ec82b68c6703e496042b7997e060438d87130a12329c243842d166a1bbc65d86e71451098e6b6833304c6493c17580350c66095c9f187c302e6220424385070a160adc61542639ac637440c084170a0e142c0fe820509fa043c0e78031024e0bac0ec841904ae002c08281030f7a1f143e1916d0f361e14440826304ca04d4ae6838f017e086c3f89325143a286c32249099ac65c14484890d1b16306408781cf024e0bac24c8419290a30e2486c9091ac65c140c0841728fd242665f8c9b180a043c09388af09322246a428c8e8dc7243448484e3121510f638d820b0e261c84371843d05f6352c35483310dea484221ec89124d62e3421e8d52a87f16344f34d4ba7a20d8a5c6c50b0a1251a41769213093110f64488ba1076e358c3718181082e082c3908331087a1a1c25d836105ae2e346a285452722205c4408d6d27c2340a5c6c23f1ba2060420b8487085a35b46818d571ace352c30b83af0dce16ac2a191b4887b1c84105833111222e8437185070a160d8c25f843d05ae05cc5c653918a8a00dc8d64b8d8302105c6b68d0317b204140148b31026e35143ca8487085a45ec41f8d571a96333c60a48918d5e22425bac571236922465ba82ed05f60b5c2d185f31ada359c0c084170a921b9c46a88911102190c30b8d029663466c01b943e8dc7141c28586e316622dd62ac81810a121434909825d002a1abcb0c937e8dc71c6c105850b0e42142493586e3069a0d54198921328d21f3490884988dc70edc283850b0dc62cc61ad8359097d1b8e93592131662126428585090dc6066494d95d30a660f82371c181054e358c6e884170a0e143437182a502e611b41b38d7917ce1a1c36f46e39ac6060420b85070a1a0a9c152846d1af22f9c37193b49663484c0c0871b0a1214342ae86a904ba1f3400a82b326fd28561f593b4939351a469a49b5843a2e32207c6e71acd06064e49391081e141c0fe82050a12283ca3e81db024e05144da821f02b628540c087a110da546c5ba82a70c9a2cc250ac509081e4e4450781fd040a076c0a289b5142a5ce4389833306824f4c59853918a0e103c5564a1583fa0814a3d939114292cd665184c319592676b9d8c409317262c59a899d068a2bda598cb3109c62cdab9ecab309c62aaab9dc193192526d64da89ae942b103c2838509141e2df45b984eb1421283e5bb8a1509c6283a5bbc4e509e22ddab9cc40f0a0e142457fcaff16095cde6938c8518820b846264d279a4e347c16f8cbe98730414683440f8a1a1424207840d18715cd6b958b08ae0b150c2a38cbe9b6b5214683440f881e30e6b828c39084236d2b82c42b083e3082207c5310a1214342079705002a0f22b82d7051b0e10ac60c5705884a109c61c52e98ca648ca339c32f06620d3c16940e78436039a32bc73325d1128633984a087070d341c19561065a1c34b8246498cae192429e573381ae036c09f573185d205ec0f2572f8a9e1094373949307855cb62aa86a719992bfe57f8b0109ce2c1ab95c9f109d62c1aaeed5dd06613d361758f4ca7871cc42e193c2ae531df49fc5727a5e200ac3de87c50f7e45b43bc82b18ebe512418582b0971b056c5c653a7834a4e9ab92c73d0bf9) (ReplayFast.packedGroup 6 0x51ac780936680f316745ba82630776060420b85070a16153c03c825f0b5e22445e28119005a22d48e5881b0d0e1dec1e088868b5f15e4007820b0e42156490582f3065a486c151859e80f3331c2a7859d16ea0afc1dd8181082e01e44488bc507ce00b445a93b52396204419f96de80f30afc13183bb0b5e0bcc6818bd9175e01e22d7c559264e098a2cecb7504c60b5c2ce85af24162f122d7c54f05ae2dd413183bb0302105c283850d00a20f9ca6a80e124164c2c653459d85ae2dd41318495241632fa27ec0f9087110be02e921e857f003c6914263801e10bc24c94850b5e098c27e80370b3a0afc69f8cff0c2e5cbc69e459d85ae4a3c69342bf89fa00dc105800f0e42521419692290302105c3178d1f19ba0c3415f91ad0aa6167465f42bf820a142c284881110361f8c3ce82bf026e18440b995d307c118bea428181082e340c8cd88110fc6041431744fd8416003c3909485065a48a40c08417189e32146268c450a9e0b7418684fd2a26167462044fd8c2e142c2848811102e1f8c44091d10c8203fc3438d0507c1098e2d7820b001e10bc24c83bb03fa066c27e8c57290a003c3498bd11a7e33fc1f3854f04c51a4ea42869305d20b6c68f4693a90a060420b85070a16142434980ff020a0f845e68d1f0c220f9c0bd854f2336499440b81c31102503c4ad46938302105c34986c10fc618bc5fc8df107ce05ecad246c18302105c3ca8811026e466c353c17b17f11a4e0c08417179a347c0bd8b308c5f185ca64854f23362cc440b833f27d116be105800f0e4210bc24c9485065a349462d8d8b1a0e0ba408286170b5e18bc5ee817b026e1e6c45588d31b0d18be082800f1a4a0ba41dd9229199215c402b830d23a21f943e582648b5f316c27e803519361676181928e885f10bc2ce8c5b005e30622cec033006e2ffa27ec4fd006e00b45e044fd98b600a45ee442f885e3512218cd7f0f321f0c9dc442f885e003c2188c9718ae0b9469144318d4a141c28584bf091205cc218881b0f3a1f1c21e855304ad11966bf81071aad10f665685af188110c60c08417235a0f0c2a98cba885f1a940078181082e141c285843d085e46b41e18525097e05cc91594b9251e0bd469e8c831a36347466d442f90361e74408883f0d4a122400781810a0e142c284850d085e0bd421884bf02e648ac01e85a32c321194041801b082a13f466a813689fb31cc62694a518cd10c640d879d18da1a9424485070a1633541e08136885f1c4c0fe800f23c61a94105928f085e066c218443d8d4a003c105871303fa0b5c947819b23c610bc218c9851a4510be3528555001e082c390832d065e15e4b8b859c881f141c28583c182e612fa1ddd4f31a910e161548086857325bc1a08a8482a300ec0a842b78a1614343178a208397103c6b641c7839e0e12062d48d0829022e29a92c4801f022c0c0850b0a121434062800f241e06646d694f12ba612641f0853b26fd003e045825f038e358c69c80c50396124c243800f07d20ada007cdd103022fe45f585430c2a2eec5f3842d17ea003c5f241cb8116071c6b1825f1a72072c6a28bd90302105c0e38d630a8a0eec409875f1ba2022c06285070a160ae417e8193097e1a1c99642b9824e0ade38d871303fa081437781db1219098e0c084170776205c440881b0f3a0b8c30b88670c86070c36d890c83970fa41f28bdc838f022c06281810a16142428686af1c3a211c91f8d052c32155c24c83e10042071a08cc6c1178a0f9c64d40c584be1ca438d87132e3e59b409d408b8a0e142c08c808b0d5210c2045c0c5087a2f1464381190302105c283850b092a124424486a9097e310464d8cad02e600dc083808b142a358a045cc9b0752321c5e2804f047e060420b85090a1a53cc64f83e7077a20443ac96190b46022c0e3c4150c1610ba062c119066608f415c8d6329e6286c1e082b7092a1244244826318b633246b88bdd1af605cc01a810700ae0eac44387710eee20748b687590f3247241e89417018a04cc6bf81c703960b7c3f842b785720adc6b1449d855240ea1e0c2b91ac60adc15c8d63078205cc13143c1943a286c08c82b91ac61a9c19985530c6e1254244849d19a631141e081cf180d12760c084170aa60eec40d879d1022207401c83a9047a141c27e850923920f449da8bab17822fac5c68107093a070c0e381cb01921e2445986931431287650d82b91ac653cc0c0841719960adc1318be102e64ed250dca1d02320ae46b18b35091253cc5ba8d7b1ae2130c50d4b8d9782523c5f54b758302105cb6d4b3582322dd459a8b8c9837586420a4b35a90604642448b351b252e362448da696eb287415c8d6329e60adc5ba8d731b1a0f9c5f24b758572358c15b94f3023212541d78a1d047a060420b948b166a332c6308d7117c233c40278035020e154ca8988110eb2023c60d4b358572358c15b8119143a1a9cb488d7907ce2f9a50ec4910231286e28585090a1a2adc1e68ac0857304642488a1d1436151c08c82b90302105c283850b09121aa425f817303322cd49da8beb0782073c5dd4b358a0e142c08c86a9097e06640b98489143a286c01a82b91af62f74083804f00f61ddc3cc81331453073c60c4a1d94360464283850b0d5212fc0b98199231a35142a382b91ba2060420b850b0a1a0f94a8992e107d6)) (q (ReplayFast.packedGroup 6 0x43c03c82fd039605ec6b184910912073419b833f0276076ca4a8181193635ec2a38107145210620c0c0791ac6060420b854527224b844098bad193d076e03c8d630302105c5ee8bc50a8a4b8209dc10f0396073419f807902760c34248800f0e42082c12f832f1ac60bf40bd8181082e142c28681db17ba2f349c882f50c520b44409801d0ebe4fb41ee8be083b7043c0b985070a1612fc2ae803d0cb209720e6c00f0e42082c03c813b04be0cbc0e582fd021e1c4c0fe820523c6076c0e6834113e907360fe820503b6003c390820b00f204ec12f832f021e05cc283850b0a1212fc32c865304c62bca0e5c10f02e6141c2858181082e01e417e8d63001e072c692939110261d7c25f8687001e072c69280791ac637449968bd127da1a4a0e5c10f02e601e400787130a0e142c39083c0821f0734248800f056e072c03c8d63021e151c01a8181082e4ef4692410f856e003c03c810f181d0ade03c81cd19ca01e40e68d630396151c66182e527c61f1407f879b0c4e11920e6c0791ac6072c2a38181082e073415f82b7024e0b948c6849925c236d215bc2bf039601e417e82b705ce35b215bc0791ac6072c15f81cd0e42003c38986b10a8e060420b85070a124b846c5868d14c205240a68961138e13944e641cd839601e4007849305fa073469f8c0f0d4e1e643e1889e839b01e424982fd1ac6072c2a382e52e0246349f187c50f86041c3cd8881026a073c61e868d0d8219120e5c1cb00f2003c10587130a0e142c0fe8721039a49ac15b8bdd03360f062488cf4856f01e415b813b001e07341e0926b174213f40e7820503fa07642488d250e42082c12f832f005e18443ca916d292a18bc6b8843d1a0d13f615b8491039a306215bc079174249ac0e68d63001e1c4c39086b1056e349424c8d8b290a1a34174830314c10ade2d782b709fa30f403c8ba11ac6150c34682e92c8e191430a86170d831b9c3b245af856e13f403c8721001e1c4c3588ba124d6358c28381fd040a14240e781d90b5e372c2a1868d05d2289c51684e30c8916be102807924d607f40ec8ba1005e073c15b8721001e1c4c3588d6303021c6c21686ef090e1b0434685af14651b0601781cf1b7237c46ef85ab020e3264099879d106516be03c8d630a861a3417486e703ca376a15bd49500f22e84935800f0e361c4c0fe82051a7e34a460781d9039e1bbc69e890d0dce0ada27ec0791742003c455879b0b5e13f460786a7801e142c28481cf005e04cc3538107139233fa2d7c8ab0f3601e45d0850b0a1230f40e7802f02661a9c0838d1f28d2377a27ec8ab0f3601e45d082e9026a073c60a43c1839a01e46b1800f1926326c2488cbf1122301408781cf2c8e0ba4b4488aa839b01e498980791ac615140e58181082e46b440b8881039a2f14a4a8c9f07ca13f409d8495078113f60078c9300f2358c38985070e4214243588cbf0d1a22445ae8b6109c6456a0e6c0791ac615140c08417235a206c3ce83b9001e1c4c283850b040a1c84284926b174213f409d8d390d62126435383e5097e521468f8cff0d1a2d7495581cc89fb01e45d0926b1ac615140c08417235a206c3ce83b9001e1c4c283850b0e42097c2d786b1093212fca42922b292a1a9c67f8d0b07ca13f2353c00f020a04dc16d82e31a7d16be007872104160cbc03c8ba11ac615140c08417235a206c3ce81cb0c22070c3178d03020a16bc09b83e505b62f44349d4951a5118be2ae800f0e42082c197824500f21c94283850b040a142428682f50c520b44167801d07ba161429e82831e26333425d895a8c2304cc09a80ff020a041c16b86272af234522d7c0791742358c2a2800f020a48c416d8d228b3b0b8c92c44fd90261d7c408916d1ba216543468d1f1b4610f618694168783003c64981cb178a01e46b185450302105c8d688130ebe206c3ce881122da37442ca868d292a32fc64f8489282e0ce421e41cb80f2072c5d043bd80f2003c3898721092a1ac20e5c1fd041601b40078127033601e428382050e4214240e595eb0b39072e0fe820b00da003c0cd94b280f30ef403c8493001e16bc0e5861117e9072e27e800f00f2124424983bd0b5e18bc0e5818107821a9c3498ceb18cd1a9e27e86150a0e01e428581fd0416124c00783bd033612fc3438be529162f24b8a8bba8d27003c0c0817b1a5a10b4698462f9a7e1a9c6424611990605ec69e45af80f21244389871b0dde07f41058493001e0ef40cd8507040a14242cec1d912b513f60fe820b00f2124c00783bd0336121c24894f30e361c4c285850d1b2631cc69a8beb02f613f437789bd13860f344d644fd80f2121c2488ddf0dce376a1dec079090e355c0e58d67077a0f0603c84910e261c6c377849329e6003c28585090a1a130c5c78b5f17320f346948da318c20ba430a8cfd2c92234a1dec07909221c4c38d86ef0396124c0c094f3077a077c216890d1842319c6c681cf056d0ef60c08079078a14242868435077a0aa467185a30a6a12eca788414877b14242868087207612ec00d8c1a839701e424881ca877745ec41f8cce80f301e46a24263ae5613c427189ee80f3098c03c81910302046627e808680f32dd415f8263092a0eec0078181082e082c0fe872100f232fc5fc85af07ce00b41978cdd077a4ed4408817322da505c1868d1f05e6) (ReplayFast.packedGroup 6 0x4abc54a4cf1955a4abc54344a7801e129c1074ced98363f843494ceb86d631ca674c68502de0cbc1768f7899cb41d4768842920d1338603483db20ca4ea266ec96712da0d0c4be4cdb94c625fc1a28adc99ab0f6c1ee852f285d2da653a8a95067a2b7258cc971155a2ac4a708a86937f2d4431d8b529377188c2ce8306930726544dd89832a7e26fa574cb1916da2ba4a9f8b6898332c94a3b8b4e975b30645d682e71f1d0cb6649832c99a7240403a89d8999f249c03a8aa2994f324c19845bb8b7614f25d2ca7f0d762b5a512c7390e5e2e924d0c54f0aa655ac80346e58dca13c42718a2488cb0e4c21e8465194d267e38b8cce932711fc0924981932626844c0953f133d047608e83e0999f16ec64947258e9e1c92666c06504d1332e7e28fa705c63cd2656ccad1bfa0fac7824cc9950a2a94b5d8a9e998f2a14a3b8a9e99871d0c3154913922623e265fc34f25a5244e19d891299770cec53a4cad9dee3bfc1f48dfa994f1b4429e467d8cfa1a0429e49ed89e227b2651c21f11f5327e7708ed7083e3b7264dcc9b1eee38641f38f7a9937326c1f583e51c29326e70983e91ee5325e728909907d24212649c6830cfe14f20dec6cf037a1372647c5b50879322e93494e8978706fc1074441978611041f58f42990f1a7c356843c97ff3bc45ff8ee4990b418436386549907392483483e720d531cea7f84be98db1a3485c4c67a16243441f290bc98c340e481883e52065273e4e7813898b7442c8778e7707ca3a0262bce3b18ae410c71e4c5787ca0f9c7204c459cc231148684c4f87ca422a626c74b0c923126b0a86b0980f5c1c60390ac988b0fa485e4c419bee3b7a61ec5850d8d30e62e58f0a9857195438b95948b030eac1d690ba84df16041374bdd97ba3bc232ac6552c113086256896298371c5c38686b098332eb479e4c15a9820daa607c171041d301e86083eb1cb9301683b82eb1eb12ffe1f58df897f315a444449f593ea43525fad0bd1cc20f9c85844a7894e0f72444c54511112fae00b888697cf0bac77a4be5831606541074be185d23f4a5eec68d1de92f6602c952897a32f4476185411d812f462a3854d1e592f3675d8fa5005e2c2a5e4c201040e04925e2c5d518152f063678a1a9777073c5d9c7c5175f00bc3cd878524dd1e566748794975b0b941748ff297575bfc19785750b352e8611f82be971f427c0e78eda971b073c2a680b296eb4ecca1e4b6180622ecc01896a496bb18549f34b358b564672579cb0b2cce1df2514c377051127d61758f66910f1674168449da58e54742ba85a084cb0994154826501ee127444385090aae167c29a89f5003652d4a0a8a289387135450d48878406155c50e89c30e2e15d42e78886943b180caac49c38406270c38686090b9e168a4e1c203093a27d400d94b5087a270c21a8a1b8b6a10524e1c203087a135421a4265810e066413246d7854e0d8a132ca1b093a155c50c85a12c32270c30489f5003652d41328627143a1b5c514c4150869289e2488308943b127450c8d0500ba00fc2ab85a10aea458c00e82d5143627d4043849122b21bdc53181490605099624e805d007e155c2d0857522c6158c68285f313ea007402494b5082e0e4c1388dc71a5e0b542918d1111160c348b68264943727d450d8dc71b821b9c2488dc89437270c304855714321684313849d007e586404389f5003652d40ca862f086a135420a4a198976021a4e1c9c3010d285652c8a57149a294c52e86fd122127d6a5a927701f2182c4fa846c816b02440e7802f016a515c09a4a0f8a921b9cad688d486fb0df414242bf8b560eb42a48615057d281636581c093eb118425e85a28dab0e4c36a843c9163041c0e7802f07761e5409c47bb805e527a15bc091056d14b62a485ab075a130c30a87bb0a5a20b48ba88b0939b00bcb3281969393272417282d91ea927267ad82df20a1271e7598fbf039e3cd224ec03f010a12744e1c4bb0b45058e2168162937b13c42718a04837706ec0dbc1b70045269e2ab9655296a00fc369842d08b6115406d8082930b05a4092496183f24b724adc39502ce083a486d6072e3a3cda369d6512be1137e20586d309be11521c1c2c30705224623e93b2910f155c2d040d581aa0a72032c06500c2083a423c2a506d1211602e945b05111fc601781cf232d1f962a792668f970b8ca64476590ce482483c472b80760452394c09f041d1c9633d8fb08e431aecb3042518a9a0942033c9a7149a4f3c530400f801e019a38dc00f22f91a6e007869a8e27003cb0b4115801e0452360c00f1fb5173e00785ce831b003c0c64483801e120a353c00f2a151a6600794a68c47003c3114693801e580a317c00f250918ae007903e8c4f003ca5b4611801e21122d7c00f2381167600793108a1b003c9c5411d801e0472285c00f2685142600791fa8a0f003c91344fd801e1a62232c00f23a910f6007872a841f003c107440f801e18aca6c43c1801a001405843bda72a283a17ec05d25850afe3db91a4856f46c401893f684c714dc299859e841715c43db420580de04da0fec7bf0ebe2ec20edc1a52d61073614b82888397153c2ce4181805633b209dc02b009e01ea03cc07904b9043e009935c80f3004c136400f9abe003c1de840f021d003e08781730a0e01e4390800f0e2604ec35894b08277))) (q (q (ReplayFast.packedGroup 6 0x321a38dc4b708722334b2d8e0d15fd09be18e898317861c6a114c361010e0a84ae994f1045247f438d94ed04de0cc40ff94d08de30a2437885b72339260e18e820f1452070238dd2870d31113e1a883330d5a12dc256844f09260534af188cd087234fa227c08701ee03c4ae98c0f054253c44dd8b3b0382113c043805f1a92467c1d984d10e35113e0438b3b2ba653c44c182a101e2113c01f83c90a622c94144444f932a113cae78498932b23345704983810e0a8421a943d0511260658b8981208626544c14b179a16410c58b8b2e967728a418349bb84524a1c4dd8b3a95c71ab46d38c869303260457142b7856e4392932d06114fa028cb28871f1d150ade8638ef1056e3f3a931d05705be3d9a92cca8728ee2ab24fac9f51f95061e0c3860e95ff2bfc68e41dd8aa2452a0d7c1af03b927ae2eb85d513d50f8e1f1860ea49f3e947e75247ac020a22918c67b06620d44abe929aa4574e2416a499f8e3e267a709c52f24c509be13792c52b62481421e411b8236384a914d0b721721b9c85952278bc6161290fca672d662a8a19ac969066a25b2908c7230e2a1ac28fec1b529a147ee529834512dd47567ae8fc105be414a57eca5128ee297257acafd28ee2bd28c9c6cb1437286c21b4d3d8bfe464a08fc11f023634f416751d194c257fc52951c9952e2abc2c68ab0a3833f5cb3f8ebaa3631d0c3584db98e9236e2647c5b1191d060e09781828b6b16c42da8c86a1f743ec9df8ff2845308a493051a59a92269a8cfd335281217acb724cdd99ba467c1a39554a33f543c5494cc399860d828cec6cd050946363158360990b00e4642517d913e5064a134fdb9fb62a428adc70325ed4566222942b299d442e0fc8454a1eb0f345368a8b067625d265dccbb15290dde1bb847305a943bea4488912879430634192c49fc325ec7f08a90a1772a9453c8a9f0e422762753c5350a62167a6a9c0331aa5321601880351d4d1bce3798585190942b65d790ac9783321ca3c9651178142b645593e094fb29f4a1e506b9c5e596ca1e50518e3e1c6431a943a94fb596ca444a7ba87a10ca324ca37067625922f6d5150bda1922535c97314d60cec5444a3994fa29ec3b08a38a08751dc4c0503f8a8e02ca819d43f13c940c6a1d8452a02b41ac83983e520d13f8eb1c84bf0d0a53b27f0c34715b13f6e2c68a929f8b48142834fb195120d1c4b94fa7992638ea7d2d05b05be3db2372c50f0dc91b563a586d4899b1394266467382ce19ca782c2171e093bfe2148efe9f1f4184b3c4765806e1d925bbc4ef16ed3dee27393749eef1cecb7d4f73806652826ffc6d11bfd289639b8a2489bf179c26f49a7934e09927aac2f12e5935c63188d708a0f097c2834f43805a511a79ac3ad26013c4e1c790f49e0b14049e34eff8b5a5b4a04ac24101293bde1c693248d830e543604c39882e30e22ddd0610b753b5e1a792c6975b2eb49dd4ea392e22a1c5588aa913b628c452a4e8ba9da2cfa740c1a326ed39765478e5794ba0d044bc47eb95160f3454446078c02181cb714111a3fa1fac088432d865a091c1944e4194aa2a1c1a18ab09c7b2a3c56a834712f10ae615c8a52968f1ce45a3447f897e11fca124e3baa964b6270cc615115938561a089aa9c27047c1074e07953e13245424dff85920e026fec197263a46ba6fbcdf7084a109c61a4df79bc610a46174d1b8c2e346a5f5cbeb04b937c63a586b09bbf392c2148e5695d3108c8474ae195c22ba26edd5bf1a7d32ee65d897e83d329bc56b8a5d15aa07a453f4ae995d22d3a597c98313511fb63f68e6495c351dc57045bba47a16ea15bc423056d2c3e2768b0e965b2cb46ff841b1c0d2cb6214841d1d152c9604f8284961b2a2c5448a652a7e28ea570cb0d15c22cbc592953f16591fb686f8fcd0fda42fa587c733248e550a4c0cae513021ccc9739523161d374615693ac8cfb19f421e4dcb88ca0b526e3c4bf1b83122ca124db98d9610f26dac67b191136be8ee92749b4f0dec34c4da3a56e20e26cfc6a50611364e39d839c9b1b256c05093b083770e4c0dd4d8b897e1a142544d878bc2178c32495149aff097c135850784e2141a5afd0651cf24ea41ed4a0b8e1a1c6430746e98e6a1ba4979938c937b5c344de8a0b09ca2d7a6bdcaa5153e13c44ec4d79893652620ddc08503762f92052c1ff014a45924f0c4e109de2782501cb4f164a2d4ca928a029ac713b46b14d7186f6047c16a4b3f872a4594011820f023e0cc259dc30724c20b5258ac9d912de2a945299551153d2b965958b3b162a2cfca9f8ae4932b35c44ca49819302266a58dd2b729a126564ca9713163535ce30d88729ae305640c24d6d92f22a3c19d8a6e981f14246074cbf858632fa6b3cacb09d2278a6b1c4f313c5357e2138dc09aaf00e47594d53806e3a8a6a4c03f2c811a0634085849a8b056c7f14d3fad722a1a69ec393041d261616289849a7300ac9db4d3593ce275419e89d69a631c54393860e9a5f1c3ca294d2d865e5adc1984d29886a0f22693c09f17ca53c2692c0292e61348e028804f2029347e1ca853d19261674aa94d1d9602132457b4d1b875656e20bed14d1b5e05f268aca851a1f4abc54f4d0b9a16266c59392e71655342e0c294771351341e5298a85066a299a681c55b079133fe52c8a4d146a54fc52b4cf595ae) (ReplayFast.packedGroup 6 0xa8c0be82a908ca11741538a9722ba0fc4542891915462a6451e88510e760884aad839e88cb05f4aeb8a9687c7377c8448e4c8767246c5588a8712e2414c553417d82d202942308faa82d305a425b80a482d3182c0b4416d8cbe46fa0b4c0a502d20a9c25588cd15622a1c4b88a97285a2aa20b4d58d014b0a8c0be80a5190619ecb70874b0d6205b4b7f8169290e07dc8f1816b29fe30ac154906107c618143158379051215742329479057215fc2228459130e0eca1f1c3e31cda0ae2641cc2b02da0a9c61f4c2b99ca02944d9c5f31a1105b6052817d0e9636d4052817d193a05b2307d2e90d6105b60be80a5054e0aa46158c83054632ec3078a69249a05b49578d6c82db25b40b68075043628ec05f80ed22ce21bcaa18d6c8c1f0a9c64180a502fa41844d98d870e96183c22c924d19da301a70ac07504464854a744c83814a05f415490611b0e26cc15382a31906331c67283b2990702940be874b0c1e11646768c83198d2f661bc8bd88ceb19dc33a4d09a0e641a472483eb1c8d26ce32c817c92271d2c83086d50d3105b6489891681b705b406d414f80ea25b2052c17d0b32165c3a590610c061a7436a82a31a120e5431596ff1a3e05a44d985b7191e081c0528259029d3426153860b1a1210e44668a689a13182c8374b29885239ca4c4cb29131238545304c7388523422323c91728ee248a1ecc917124656cc49440db81b60f621e8c64707a105f61538c7302f92ca6ac18b289bbf41fc76a8e4a82fb41f40be82a90be642a48778c41054e0a8c14390811c6e11a41d9915d2afe377c21484451da938de20b8c4120d243f471b4d098066342287ec033205f16b46844e37a05e0fac71b50ef854e331a854cfab20fb05f4830860b2c3234142ac853d0aee53f4aeb8439152d05f6153817d18e731cc461417d82fa0a8c1538fab097e331c154828919ca0ecc22c90ef086d414e39d884b80ea212a0bec2a3054e0aa430595d702fa10e41d9417d897e53fc2c382a7150a2a7c551817d14cd3eae2f9903d2bae3eaa821d4fd1831403e8d083be830f41843a28186a01b081c05246238b3a188c1814fe395ae51dc54a4faba13241f480795351db13a2e8a88ee5216e10ac8594e838e7252aa723d0731c9241a4806802d22e1342eaeb8d0a9c6741f496f8fba933b13c44ce4e1f854639e251bc33d146d192e325865b0a791926535936d25ae1922707caad150e276c55584e50991158612d85609c1b5b8461f4da79cb20bac7074d979f560b747ee42d985b20b9c16e8e1e85b3391c16c8e329abf41347da82e121051f4e5428a5306862a8a1d9caad150e246c51f897100ea069a031c3b32cae018c20187d2987f0cd461f4d4995aa2a3c1a18a5c9a17246c5568ab11d062aa22e3c5c704a530e683493bf1f651f3e48c8a8515321f3c5504bd98b6e1b622bfc0690afd2f0e30f9068978308c43a991e28ceb1c5c33a85ba97472a8c533833914a522a645489269683114c59dc0db258515fea7f83db20ca15fc197468f8c6e1a3a597c5ef01ba0a7258bc8f9124e0d1c48b4aff8c163c2a032c01b03820192195cc93065519167ae907f2152072c829463f82360b52292c6450a4a18fa19ad5b506692b8e0b496fe95c3019496149bba58600744d9494b89d6252a19bc33714a5265622d9650931f175c9754983a3f62a8a2cfc5770b3d0cde4b7833714cd26066028fb285a7046c169472ba7660784b2d444da876113208ec11d0931046608c839506d212dc114964f02320834393839506d2021c07c845306c21c7432a8333095a0e541cb806d13011c6eacc839f16822e8a379d0b1206a434c7b98eea8233021c08c822906d60bb41b480f92c723f8ca76870f2ba918d6ac081b706fd0466114964f010e0a8407c80f1250200f4122833300da1abc356869f0232157c909920f090e1bcc176835129e258e49ff8d29230e4ac45e087190c6a40c44c041198d3e08a404382a101f203dc07882a9050e00f4122811906c24a6cb0f94f12ba658e48b28e8b0a1248c457194632ace263c5ec41198d5e08a4b27808701f203dc19982f92c72142408c872b096e1c6a395d4f104524a042da971108251c6e7858c67183108a604382290cc303e46a744739abe308a114d2770451113e16f90548507172c1444229810e03dc07882a104520da41b5847305e219841418d49007e4ffc6cb828924ca10d2141c22906d611cc330864f05e20b5c1b480870552168c15080e129e2007c14484390e360a0ca1e8f0b0b46113a141cf792a9a0a0c209853d1926467c9d4858503fe59ea38dc0870552168c144836b0cc2193c17882d7054203c4070801f1cf240c453e8c39089d11ce114836b06d2021c07b80f129e2007c239803b05de36b47458f790e1e575425f46f1a1fa52f47fe447384520dac1b49527010e0a84a788473051250f41428531086a4ffa239c22906d20dac043952705ae0aa42d182a101c20a24a1e84331e16113e8e482b684df4e7456a42298d52021c15080f701e2574ca78801f089e0d8433d822900761cac6d691650a1a3a2c1698473051108a604382a129e21ab43788087089e0d8433d82a101ee03c4ae994f1003e08a401f920f00463a2c2848a29250e2b8a114c6ad010e113c1b0867b054203dc07895d329e20ccc114826f0e360a24ab882850b6e)) (q (ReplayFast.packedGroup 6 0x83c08d829a9347155c4d14b07937a27c67d58d8d2065268e2cf89a692af489455284f313b124c654e84e513b123fe4f884e9160d18d62fa950889af23fc4ab426791fe268c10d893080d70dfc10081ff09ae096c31a826700d53af64cb84a1138139de5698aad0b862b5a737c91b124a170c4944125840e04948574d8d89d613c45654d6394a2491452e4ca3854e0daa4d1c8ff12ae268a5d3c7330a312e1e73b8e6f084637ea5bdc21103b225724abc2231945221e8fe888691ef23dc4ab4a33a1060b848264a2f89fe140c2828b868dd318ec3744a2396f628cc5c149f193de27c21dec70f21110dde6b18d8d13d10a061bb83bd142228bc2738a22836f0dfc14081b694672dec51984ef174d36e61ca80671a41367e27684f313e136362778ad697930a745e480d497c32f8483845eb8bd62be48a783930b3930ae04e903085bf30ac61e81cf05be3b3a615cfcd05be41625cfc5472e4d002e3bc800b00f52dde4c08bef229d14b620f852c8bd74e144c0437796ee2e7a14dc09f06ed0186030829a87af17ac1eb4ba98b7230aa4e1c50f17511c063058e1c800f0e446dc40058142270a001c02b004e00b475b806d1be63aec24b8ec5091e3af430a8005004a45ac1e4842d1d723afc261847b22ea105c00180071d8614b4293882f07fd09de380827682ef0cfc0bb426185c60982693c35d1b3d2fae9f28bea99db484467645d3845e3632124c2492869026e04d8d268ba317442e987b6a5bb2b3c2728ad495f32604a6e914e8fd30b1c649832f15f21fa20a0cbdd1da1008e0a5814100454b6638891e2a5633d6483881cf1da131b663690b4a50f1d1c92552858a6e19fcaa94be19f9a0b9c87149819302499c5f08f368cfb1c3c33e5281a0de43541738fcaa4df3fb48998f192d1a449a935ca2d09d22e72934c27d17dd499e17282e71ee138de71b956c859b046c1664b9faaca2e7a932cf6b1f9a0bac87149ef93de5242918d1e1101527be27084ef13dd40ee02e903aa1e31f6c37c90f084cf37fc31a82670a79489681984f31f55485690a802f006a3aea90acf3d00623aaa05ac42101690a6e14d82688d031a041b1520fa15e114a903cf6105d642e28fec393059947ee85891bdadb63f2a744c02b00ed39ee73d8e8907ca39ba5afcf7916bd320e1bc8c82a343011c59f4b9f96fa13a45cf519fa2ae4584035519d95ba2b5427889e6a30f279c05689269f8b2b5c54a8add29c225fa340cc930d0101960328fc483af08040fc81d6a2270c7418f837b2dc6083a87ec4b70b4543de99f836aa1e339e4134857d00c21152664c333199143be2eb887a97532894399873d175117c62f8843ca15f035cb8d50a9a5d6175c51d509186b60aaa6e0ce791b8256ea6b3c9e11acd422638885848d0357741b143d787ae1a02520c5d70baa29022f8c5070be142060478f42a0ff15ac157437b841e0dec169507b8d2a5be27e9cfd3277e42e27e2cfc504d9414e59782aaa0870354155503d9cca42cc1f590dea01f55749444faba7362b6a736c1b509b1393ea05826b199a35c42834e47815a03a2685c199197f49e408c422986b60d74114472380663aea33ec7170e3e1c8c33e411f823e0b42620d3870fb62cba61ecfcd1e6e073c75a4c2b81460de41424a05828a48924d9c94f015a28b21c0c2c3197e1c5c1c0465da01e1722234c26b0a0e1b3412f827104d609a46668507003600745024187a40e39dc2158dfa82fb29449578a5c826304c488990f107d24402052c17d097602920bec0a502fa0514052972302fb029425c8d0b02fa30ac05282a7030e1d1436d82a920c217cc4d984690bca310437a93210dee4b1cadf8067130e197461e4c41887631041f1908119ca1114291888b112645ec40c94431c9e424447a907a9367342c0be80a5054e391c4d941878e8a40f473691c7030e15fc0334c2b82fa029461582a72b964c849634c3d888a30f2615c2a71856339454b4e4b93ae02b448b4c2bab1a331a0becd0b014a0a9c7d590532086392c2598751185611740be8e4d2b7d392e82190531f560a8c15382a920fa342c72595a917ff301c5ff8445215d41f65438aad15664b244ed50539f56342c05282a70552410c81e83e3097211a469f844522b9410e05282a7097236d27d5cd0b054e3eac821843908b20a8cac682a91c9733d460397070afe51944548d351c0a4abc2788a3b1c962a22821cd0b1367105c4d94fabab1a0a9c6da4ed5a57a2a22726c57f180d392e06090f69c8f4c8496395e500cd102e2058c929a17182c6854e379c6e0ba416e8f4e9c6f3dc416d905e9bbf08ccafc4d09844e34226edcc93258d36d65428d319af65702685c0a50972342a0a1c1432e45342e6858559054e02942d0849d0aee10e469888cd2b7d34c6aeb90429a4b5ccc4b04d0b9a4a10e415385871a1623347204d0b814a12bc1548d0a9a4b10e415380a502920c24b9195e5119a155424e8dda8e53026c39442518a4646f41284d09828a5c82641c1170d3105a634685431a49029605284b702d105f64c384650ab905a60b4817d014a1d44641958d054e4f6446194ff185611744284c83854e5722615ca0b238e34c43498e6c90a315fc2aecc5b195a10ac21496c088cb0f6c1ee83b38a6a504a0bec0a5096e33940b480a508ca40f4153845d02fa0aa41d94465814a) (q (ReplayFast.packedGroup 6 0x230a00fc2a91d4e2cfc2d1869d1c3a01f4a7891a501f20a9415082fd003e00f4ae291630da610447858a6920dd007e07b82a105fa0a946c182a90b461a9470e8ea704c601f4a7895d3003e2cfc14482851c82393414d80f701e201f425b84ad03665bfc8b281ff007653444c0809b1a3906ce1c98c0f15f206cc0df84d285370e4c180830924f60a6c2854e4d94d249ec7064e4180fa03e48d288cc9c1b2a1c4b8834114a9360e15485a30d4a1bda13dc5ad04f5354e7068cdc898f00cc2639304990b32146a94ce995ae29fc4f18b5fa7024af259fc0f900fa469421c4a4dab264ff2289d6af279a3072262c65f249502260438a5d1222088c526806d098a28d405f80ed0112459c52c886f2a5e12d453044c5810e0a7c57e84bb00cd03a68b480e88113058427f838d044603b43c6878b22ce213c3b3886f094206742898ba708e21314531808914b52cb68b58a9e964b00aca1142e385c653324abc1990231211e00b801d01051d5e1ac808688ff016406f4467896e12e41b4412584020492227c32304d5027e54884c915a501ae37385251b06460a032c6f7089e0194035846305da0d3415080f501f6027c6748e40813f116c5af82a908c61d5c190809f086e01f46c5444f80d60d34032830705860c7418f846305520a2415080f501f616cc1078e4d06f9027e1908323041e0014227406583be0192035c07d108d019615282a120c201f41548369013e0964176828701f6119c7208f791cf211fc37b806b2a721d5c032446788ce12ac7a982a90dee22748a890b512ae42ca04fc07d06d2119c1509061060e56eca938289008e0c7418f80f501f616cc107837d013e2cfc28d8b2c88cf01f41549663060e0a8414480f501f60a941b49527063a0c7ca1e85b3041e0df459285350a620f240098467288a393637b875688cf0aa4b78851b08cd33568068cd49c8301f425f4e27a85a2b126d7ce031e4e0fa47814b5f9cf22d7a6cfce6b21720fac8734d07892610da011d061004533564cf833097cf3a945f38eb497ff155c1e44bd9a40e3f1a5c3c4ab19a92cb603e82a908ce036c25f4b2b8b3a2f6421e4b0d848214b2205c40b133d2c166838cc684df09bc66349fb8652430496949f38a9a4acc37d49ed86fa083a4e4cb2d170d26864348a891b5e28ea4add2dd13cd227644e8a969197111c0ddc0a103765b8a44ecab1155e2aa444e8aa68de313c480c437d813e5b8c2db837c8be30f741ed80132b0909be1378fda8ba740cc4ec44d5934247c2227cc8f0be10b4eab39558858b2d8c9578b2a845f1a942d141bb89aa104a0b1ca07255e27ea03ed3a100f904fe1a980fda58e1c3c8f140d1ad020344880854921fd03462a085432205033e2278fc68137026c6cf89f281372c144f68b0081171094b6d407fad4e0f6a03ed1fd20c201f410380cf01a204fc078924280fb47f403e82a5055212ec07e85a320c2062c257816301f20a8403f825b01365ad404582c508663c2c6338a9681370aa425d85a323fa058c21c88cd1c8101fe03e82d701fa062c25d84b920c2058c1548d4f2bca10e446586f080fb03f403f906100fa06ec0c884bb095e47f40b1822f02e60aa407c82a1054a026c9e5961f253614bc29994090ba60e54169923a8ba7168c03382cf2bae54ec32284392391026e15282a101f20aa425d85a300fe418403e81bb0322058c11781730512353c04d943d276210cc78580ff02362c3207ec2a5045e03f425d84b9095e47f40b189c912b6174c0a492431c4e0aa42d18bff2d3a261c720d1c92b7e41ca713d243045e256c8fa906517fd174e11789c912b612ec25c84af00ce174a5ffc2a90b46301cae5908896b7102421b49c9845e03f425d84b9095e47f40b182a9245a05242d185d30fa627242338bff1c8127263e980670552168c8fa8e4c904727244114b27964e2d645738a0716b648945b1481f85d2207a378c5a3050223348e486f0961b39048e491d5241904c61f18e2705ce04c24f8d43721cd0a764b1829d165e55ba4d1c54f292523fe5868cc68ba70aa484441218a662872062c1210189134e47f8d1c818b028426980c482c7058c0a29005045e0cb403e807f1f1d0cb60a290630335058e0b196630659058e0b180f909720f14196929b01e2579415282450552268c25d8f5d0552345486789f121a10cb6802849109260c2419642c5858a174a7aec18b282a232a196c491200a058c25c849301f20cb276fd0a31eba073c76f432d854a4b82045d23b01160cb2970cbad02f948367ae8fc11dbe4834853493192622a7a91cc4af2669058e11790050336058cac8419b8926066a0b1c49302c6598c117900509220aa4afc84af097212ec152830900ce42220b1c493200a490c91c8245050e058a91cd005045e57e415084af08b612444c0830919fd48960658f04a423428c72983e9210d40169d091fc95e315445784e0f9612400c2a490049613151c2a18541200d27ce4f984ef161127be6b38e0e91ff27bc47f9490a3fb12ec25c84af06660aa41529089998e422456a8a8f15a6364c34ac58d0d292c368b59477161945ae5228ac314de54fc55c50899c0a51dc8444dff9bfe14f2844ca8b15263f6c91c4cff99fe294a3c1c5490f0509bea3b826ea1072a842e18aa482c70f1c0b14d1b8a9216ac0828d1a83bb095cad181dca09b) (ReplayFast.packedGroup 6 0x81e02282450402081c4c990ae8f6b0a9c458846108b20aa48d482fb0dee10b416082ed06660a8c5d78bc913c62ae45228a8f15ae248c2ee8735259e39c40e7825f21c61ed485f4bc9854646a417d86f70eae0be41998bc906ba332426495e1233933267028a9514762a243998761095e2a2a5e4c2a928ee25b44eb891700ea48d25d7d1a905f61bdc66448b188b210b423088b0816b02d486548b1854e0bec2af82ed048a121c83388b100d2157c02282ed05f209141998287179233541b489a3895e23fa458c33306b60d4425682a311fd224e0178dfa857f268c2ac841705820bb417d82d71c3a17cc44990e321c2416435784870486168486b90cf0ac60afc21690c49127105c8b981cf175e224c24388b1085a435446a90d29163437486d88b12191437629188d51c9a22c486e51739dea3bcc2438a0f1dd942462a4806a9e9f10e421b8459291137ee01480371bf538aeb5082aa91775a1445d950c9a3715242a790b693471c0421c475792ae0a943ab47b5805e073c86290e120b240640488d1a8c67077cb8589da862b268c83c42c185f200347b7420b8a92190c92d88c8801b0be400686331ecd04361438f4a8213017c041400d85f23a9417d8f7105da3d3c30b82430a920a1c7a585ad001a3d8408480e11ece0b042d6917729760a2c18a8f6d021a3d1c2b5820b0f6e3d8c1d6941f1ec90c5630590912d21042617c800d1ec23a941438f4b1c220bec0848f7084170eac10542c1911623447b5410da2ee52ec1458e791ec60eac2b48bb68213157c02280270a920f2420b931f0dce3daa006c2f91d4a0a1c7a58e11004e0bec7b882ed1e9e185c16b972f001a0dc41b7808f0a923d9c2148c5118aa04240868f4282130fac084410d81ca038c047854908520ea42d680270c2e090c45a9173098e197440886e103a617448bb87a7297647743b388770ade015418a41098e023db2006c2f91d4a384401382fb1ee20bb47a7861718a2315416b84292e5e2324408881b0fc61e1c160800d02120f04086930501c603943da45098a1258e2666c3211999385e70b8f3d005238aa988d5170fb9487e2eb8294a23b0d44b7f510da2f20c22363c6c70de90406047854b075216b40e481c5004e45cc32e88b51e861cc440880e322ee52ec2eb85fd114607cc080804d2ccd3b06757842b1e2244bca0f910c9d5f105c75796631d8109562a682549d5f44742498eaea23b1244797889f223a121c791511d8f862204175861511a63c9a005c035113e4f8c00587c49e233c4420f84231e4d3c46788842b22394536302846e966b58cc8c844d78a9a2cd214ec54b2dad037606e829c827f08c409f437b8e3a0dea0d7c71f035d099e133850f09ad1fa600f80868497092c3f4471ba29a1c6a4ddc9bb243519762a5865c80c715dc031437b8c620dea366c6cd10b51c2e1c6872f0cd61c2a615d21f14a510362098c2b08194c2ea198a9c96cb1cdc3988b6491f7084c10a821711f54c066038d148f2703b43c997249c2f00ac01a8e1697034c0439f873517014c065998731166d4bde9ea96d0865b089c19652f3805e0efc40d879d098e33be00681328dbf013c016854b11ea0fac2b5881122e253548f586df22da17dc10d8cef28914bae2ac945ea5d32edc04a86b523b14b9e22294cea2d70fac2a2916a966b108c04886fb166a16ac2118f8f09d627ca970c42d2cc54b761538956a56701f4a33405d80ba020a94cc55f27fd269e00f89a6a517182c2d19285803e28627adced9039e3d6a515d2c301491b963728a2a81b712fc06d846c929713c44a55051a0a2115293fc16b06510ac6408881b102645b43bd82b0a4fb417437390588f5309c412f83950722344c24987a901492f2e5e58deaa4874c3414f8284a45b41dc904d0710dce41d23e4c7c928910aee35f82bb26a904e601b8139241246b272cce5915ae139c5564e5989c25cf2283c07d0552141c4b64e439cb20b847214c6d98da41a2912d06f21a21a3486a411f8b3a047a719cbad1c65403617f84970601141e5488a8f1512087cb6542c7858e4a12227c7170e1e141c22741af8e1e0c7c443414ba0c208ac0a581ae933f40344cf832ea41f017401f8082a41b168c91f80a4a3fb15ac2a3804f2e4d47d601482eb1a19470e8e1813a88d710ec23541fd8a8e4bc41f481fca3e3151c0fe81e2a3ab151c1f48051164946961f48bb0810b182c301920e8107020c03e8084a30715642cf516ba9aa00247a14d13803e344a8b4c1cf026945962ac857728b9269eb1f89a6a2a3007c960488d8a82164c44691aaa227104c847510394ee51dc53f510189221bda821c287208543fe154923f2183021c0525089832249da83dc0751235171e2a685c6a0c7555c0ef429d853a1be2805c55728bd2dae281850116d51a5e2ee8696990b32148d65005aba246b27e3c58d167d3e3e018940d29893d7680e8f9d05c2402a08fd113023d3d5e01e95ec83c307849d993709c9b432437390ca8caf1ccc72686569d6b21bc0f69298939f185c08289ce9c9b07b49454e4188ba471a6c1c15b26f1347610e8669068e3602607c0bf0bae49f259fc34720f5142e10d80750e760d1cb09929c857b03048dc82bd0f15134e10d807524fd0a6e14d873d1ead0a6e569873715a906ceac2826c803f0aa400f9659095a168a078c391072a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x90e03e8d88841b23ec48188f6841709c4690830d1a0108162a2934a831f063c08c4139982204e41438d41072e0e4ca1e85132db6325209cc1391a820a241028d65007a358467386610b5a10a4019839707220aac2f9865d07ca57b46a342058512350409c82051aca2f546b08429006609c412f8727041a0e441db85f31c55081613880e117aa013c10282751bd50816214916b1ac104e66a0827104be1c9c10683911822082c10282870272182c9eb8e2b2b86038403e857717aa09841218ce684c30e541c88d3b1b360f9c92642438852152c0478f4307ce351a09cc20b04e2097c1cb839102720aac05287e90976082c6a08395072210e423995bf1a410816102820b19220e541cb8391048630fc03e82ab0c163292121c243041609c412f8261057e098c35292fe857f0aa4860426184860e5c1c8807d1a4e1ea41554243840a082c6488393072a0e5c1c880f100fa0aac30591c1051229ecadf420b840a32541ca839100961abc1b142059a8237dcb6d41d58aa600e412987c5103223220e5c07d179d071e1ca839707222b7c5768a4d15dd04e600f91148207504457040c9961602c40468292818f012c90940b782063dba049c70121a501c6154807d12f5012e02582fb1dea0bec0258093217201c487487571b3e152c16080c9020a0b5c0e390e280e30bec025870121a9012e09c82d705820324063804b0126346c05b807105f60be437b8205216504e616b82c10192031c02580931a3602dc03881cf216501c630b8029020a10a4464820b166204e440888170dc21f8c44087cb05c64f840e583a907d601c4a869667265502de049804b01920b0485b88af21c1012e77982d7058203240ea80b72cc6031c8b28c131dca3b9c1f3804a83ab024c06486170582031c014875705ae3b94b97903d0397185c014972f1aba012e2a4861700520c543f295a70dc21b74408804b1025031e16080c9016e1d5c17d82d70666598c0e58e6b17ae2f4c68d8e5b018e09cc6fc80370752185c08284290416232459881390dc21b744088817042607143f188810f960b8c9f0815925f619ac3fd87fd0ff21fbc0f9887d063202342d48260818f1d5c05b96631cb6072c17d8e6b058200dc16b80c90c2e5cbc1d48d1b17a62f5c0828243066638e42d682bf23362cc409c8811102e205410991770fc61edc440888f0f960b8c32193e102b20dc41b786e105da0754b3391ab2976031c2e894ee85db19c43d587a70fde21dc2b68318857f072c3ab80b72cc6396c2148df880cb0aa42d18064840b077c10241cb8eae39a20dec391072a0da2064c2ed05f6417c05b86f720ba49f482c809320aa10945594093816e598a025c7650396084c3f182e303461f2c30b8105048600dc1d480c906ea16b43db804b11761594a77404b8096024c3ac40c98cd60e340ac8105048600dc1d487fb0ffa1fe43f788b303e621f46f4950d019215942fa85a90522177a05bc2fb037a02dc86a41bd899e0f5c15f81bd016e0b0417682d70c261ed637390ce8c2700a42a189cf20ad133e1eb8757099e1b9c73244cf857e150c0de875705820bb416b8e45139e00bc6fc43d7816e434a15fc2bf21ca0afc3ab8e67058200a42a481bd057e0bb416b905b139e1b9c86f43b787d645c20dec0b705f25c2a081cef3039e438205bc0b7020642cc17d810321c60b04081875705da0be416b84172336206c3c3879d102200dc1d49059020a219c59892351dde0a1c81b8b0b00de599a081c2fb057e02dc06884170eae0b0417682f905ae06f444981df086e0fc41db91ad0272206c40b8105020e040c3ce888110c2417c09a905d0dce234cb02852509f6184c267933729d50ede37b90b9216e081637389e8837b0bec05b875705820bb416b81cf11263b9477a8ef3076e3b3a05bc2bf082e0b0417682fb05ae10b43da80b7037a0fb410281cf1dea3bcc7678ee90c2e234c453883f090e5294776420585821d5c17c923500520bb417d82d71ab2357477790c521c6438482c81c503920eb40488243020a185c14390370fce0dc41eb80e105560a2ca5d87d90f36081400843d78a8602441d6802901622734579931f1bfa1df40ba804b0dc217d45db856723b106f63da81bd23520bec15f841705820bb416b90df0ba61a1c87185431dde42b482c41bd85ae0bec17682c10eae0afc0de80b70f6a46a419985d3096e036e4f1947713ad02de3da91a905f61bdc21682bf0eae0b0417682f905ae0d6c1a680b708ae12ac2438287053e036c2e990df037b399c87290e720b600a42a486e7139d036e91a83ed00520f5c06d826904d601242b181bd039e3b347798eed1dea2c3477441bda06e090441440dba46a00a41f68207037a4064027856b01b506f601481cf1a4606f21ebd23500520fb403483db07ba158c02480db040f3eac55240db81b6073c0dece4d1d9a3bb46e28ece81b7406411f8828816f0bec1c882bf0eae0be41ad806506b21ed48d486f7085a0bb4103834d05f60e443ab82f906b601941ac82c106660f2c23690f107720a1c05b83ed246a00a4236855f008a091424384bf01b60f5c0de8b07203208fc027856b105340dc86b8eef21c643842d6808f075e041c30a854323d10fb686f81cf1de102de2e989d913ce0fb45128829120221bc45b93a5016e27da103c46d0abe0914103848720a1) (ReplayFast.packedGroup 6 0x38447528f6f00ee3d84214854b01c20fac7a18287011e3d2a0cdc0f91ecd01de15480771eda06a40cd804524020b5c2d196630d0e19647b88f6f0a923d9c7b5842d00d63d920d4c5570b3d066e79b82a500ee3db400f8e1100563dbc2a6807d05523d8c80585a31e8e094c3de8f6722da1c0435294171eb20c241858c3e80ef3d9c75280771ec603e470883e900a206f40cd80e1004e0a1c7a58775161501de0de81df0336507c7b2966308c6116c75280691e8e01dc07c8e1080ef15ac11f80911ede16ac1d6854100fa0384013804f1bfa065c35085f70efa1dfc8b6917b0f6e1d643b982a5118a5124b1086bd035201dc4ae81590cde3c4a0dec0e11ede3cdc07c8e112a024bc40158f630f8a507c3c28f65032e3a92006c00d2425066e7b7819b01c23d9ca0f8f632d163cdc07c95011c2106867b7818f1ec2507c0cdcf65083e3daa0c7cf6f027310947b540ff87d60f9c7b691831ec503c67b08f37130252f206dc38f21dd03263029596818715ac3e440b1844e08ac1b0409f8d1a3dc2021c04302721244249809f061202c402183911b7102c602180ff27e204e204fc1392cc6105c022827104be1c9c1ca8391242646a416b80b10192020c00e80c300fa052482185f30922121c04f8d35016e35a46ad8a0f1aa903260218139041207ec0cd80c381e2027a058c04301fe327204fcd21008704e406381c7037a010c1c8809f12ae2fda04fc393072e37bc04f85ad0b5633eca1e8db6813f0e4c1cb8c3b016236dc04f943d19f502c626b8de6813f09c406d80ff1bda00ac027907f051e0a346e492f10f7a45b4a24881d02720e1c6db941f1b420eac8ea9501289a02540ac821b1079010e0de80db008603fc04f80b117e200ac6f58bcb04a61f0444780ff1bc2234461940b181fe09c411f83910232063c0b98c7b021222f444f8d991ba61ef41d58571179650043db86171a2d027e1c88957037a0e4c1cb809f17720bb45de889f0f82223c5f980b1178e50f45f184d717d902c66628bec813f06f406d81390056090c1f4809f0162032417081a105da317463f941f0185068663496711a21032609c82570f8622046de8487092631ba061c2f917f502c60158271009e15ac06d833302720bacaec87bd0f8a1f0c3df916d0ef21e14440875f289223146de8591039601dc0ba817905f602c42438dd68163175c175838703b202c481f80c90342030c3ee87e103e64f8418b41d98b8614920e5c5f317b5027e12183e9037a09c41ca83910d0e16343458275059e57643de87c50f8245b48bd8785111e51244628369066606f41758271009e036c69c80bf03960b8c01583910972080c04f92f7151d027e0158127013e0bac138804f01b603940ec843b0a0a5a6477b8f3504150b8e5da8c2301ca3bdc2184203817e0bac06d82212e1e202c3c8883b01d64b5c0ec8bb51dee4f8a0ecc12702721c740fd8203013e510c45e820b090e50540ec91bf05023732105c417041623546d441cb866622f40e5839507222694af0970f1396201c42784ab1d790b3e13a868b0486163434383e9037a00ac138804f01b60ccc1ca8391059e0c14af082e306ca265c4e582d71a725c3c403884f231612ac4e042e385c604e2182c58d02720e444d282e383262fec62e8c69283e0be463f42cf837a04e4249813917f63174634809f283e0be213ac687072a0e44a014261a682526a121c1bd005609c402780db072e0e441218257238a1efc070875f265e59ca121c271009e15ac1c882d7173d06f66008cbd01fe32d42a182710ad60ccc09c823f0e3a1c5465b8ca50dde32bc21586e7037a090c2168ca1075a16ac2968ca92802323430b91b484870e4459b8b530b1a2e0ca3a84b716f906f6373842b027206f4650842d156506f62d583ad01fe32d42a182710ad608fc29686e719521714a00888b2612323206dc0ff0a8e506a04fc5f301fe04e4138823f186a37ac5f98c7f1bde2c24027889f0f7a1efc3af967307d2366ca0f8db1075a02443ac8105020e3464a008dd68087036c09c809f04c20aa402183330e3a1c540fd820307220764377941504ea0f646788281015a30ba04fc09f01b70e541c88466813f036c04f8261059e090c237409f813e072c0de42cf8272010ca148c22813f036c0e1833304c20e44678871d0caa0b3c04f8de30b8633d206dc33301b50b3e09c94150501036e09c804303f6080c1c881d901b509d609c804303f6080c1c8941503b227bc8f94261878e04e207fc2750552387407f81c7892204e207fc27504c2445407f84b72d2103fe13a81390aae338c176826104ea445409c8393072a14dc2bb81c7008a0a1cb31920125c2105c18182d501fe09d417180e104c209c45ea804f004e339c2c08af2838f14dc1768393072a071c18482ce838f0bb4101839104ea01f45bd81c685c70b8c17dcc27090e04e2171cc2f04c209d488a82a90272155c138823f05c62fec24b9179187610b461a8c1d2c5a14b2171c261177209d488a807d01c209c41ca839100520b8c3808c0d19f205ec3bb8799066a04da005c55105d6002a17ccc7509ae318a105c41702720e4c1cb943d085a316467941c785da161c1828d4f1302082c30581c685db124c09c42e3820a041c6049401184d0b060bd9168857f0eb4048949c84eb0e5c1c882ab0c16353a130c9a70271)) (q (ReplayFast.packedGroup 6 0x144e215962e88fb11f451745098a0213fc210962889fb153c83c91cb102614a444244cf984a370c2138d76879f46dc1e744c785d62eea253d37b10650a76a21916f0539127e019854b2871106e20d83f889070a7c92f447380ea074c971817e88d74c442b742778bae02fc2de85c109fe4df490e91ed004e21a48ee87f72406487c4cc93f9009e4f043be809504ed11a661f967d19b911965058d2f1be2361c183443d9f6a10a47e14431a9ca3f7215ac68d0c360ad2207c2212bf50ffe00783dc87af115c95d43b78baa4b2a1d6d44d00a232ca1d4c2a30d924c621cbd3210b0a1b1a0eec87303b90e567fa81cf1e7d0e4e66595f705c23d321b9c1a306e50e46097800c8087010c284438780863332032c04300c90dee021863e86eb010c394411f8086047a1b8c04316550b3602182cc86df010c82643658086188a08ec0430239046e021811a86c7010c2da43358086323a18cc043094d0c5e0218be4862b010c643430d8086103a007c043001d0c1e021869a860b010c38941158086045217dc0430b9d0636021818c85f3010c24142ed80861a62171c0430d250b3e021862e852b010ca51428f8086189a146c0430c2109d6021859c84e3010c27e4243808610f2107c043041d089e4838a13141a3a0c5084151aba60542104c0430e8a1b2c3134203a402484c0098a2a81b72a7c5528aa10406082448c82230486036c53c8271044e47fa06dc243153e082448c822304062a944e18ba715462a7c435889710e21aec55084ff01b6485c138c4e31f5e2a7206dc6bb15421a2406d829f1479090e104891904062a8c5508aa5153e270c27f85d31af646cc434886b112e089c53c838b0d761bb437586890c69089e47288e3053e057451e420b855a18dc09380c884130a94101ca9f150a080c03e95c928ed080e5428aa3154a2a7c48c92c929c2174c4b7922f028a138caa28a9c83b308e499d845720c2418ca96875523c6387437b968326421bd4ab486c9053e192c24881d90b0a11a419081fb0512330400a919283b31d5411c92e52676115c8f186f72d0655a414f865f040612ac37a86c9264254b470e84b720c2258c0ec42038086521ca99811e83f7010c394828483b312e432d864b06ce329c832858483a7086c97641cb832a0dea0e3d3d91dae56fa0ded22d14c506be7ed8a84834b084ca8c419b8d5e066a0d0c31d063654442d9419b85de045c0d7819b0b46010c3018c830c21066e17792b30c120e94b4992690555063e02186031225057e15686370191026e04d90e2827308cc8bf410d888a1192084c03f021103fe0e080e58802115206ac427039e4bca064c30700960c0a03bc04b2535015e2f2938716810036752800d1e6e3dbc37d8f671ed6015c7b087c1111e1f144318f6f001a3cdc03b842b09ae3d9421680c90be611bc28780d51ee21b9c66284f52d1e3d2a064c7c1111e3dbc02b8f6111aa0322035c00d1e6e015c7b080771ede01ac7088f6b1ece3a9437d84d70f7a3d9440e842d283e03947b185f308d65132072c06b1c22003479b80571ec2507c0fe8f6280d701ac7b340d580ae12447b0406b80d6003479b80571ec23dbc2168ea51eca135c7b5406b801a3cdc02b8f6127fe156c7b884871ed2185468588ad1eb1003602b8f612cc63dbc02b8f61001a3d6406a8f6d24260b5c7b3842d1eca3dac06485410d1a01aa06ac0571ec23dbc90982d71ece10b4b488f651ed61a1c32c90911ee103262488f7080af3d9c0648e1100ee015ca278f3701aa3db40728f6307ca3dbc09c93be81cb032470880571ede160c73c92e700d259341458f6508763d2c20d809881ab0324708805700ee513c4224057819238440728057050e156401e80770fd2211c50e8f6701aa5a44305969480af032470880e5007a01dc7b6805707ca57b47b140579eda3a9403b80c91c22039401e95ed1ec63dbc2a5818f00660efc40a888f10361e1c408881d1e8e15ac0728c5118aa015c1e9810d22ee00cc2b5854b075216b48d594bb24822c2c5db96672cd617d42fb828d042a19b40af92e881cb3cdc072861e81e312e423640e5819238440728f6d07723d9c8a8818f2d221a9407840e59e6e0f947b18f6703425b6a064c3b900da032479b80e507ce0fac7b18f6d1ece45940cb80a501fd065e30592ea81cb3dbc2a58ea5085222d440a888f10361e1c408917b103a00b46288c5503363d942d580912886065c14e8ddd07fe131c06085d501ca1cc427581a50d72074c3d387ad106a215c3b3887711324d7c938849f27e617f20cdcf6f0a963a9421488b5102a223c40d8787102220748bb80c91e6e00b41f8819b1e8e0a1c7a594bb23562c2cb35828b017e175c5cd87311cf20a547b191dd289a226a0cdcf6703363db430580c91e6e3dbc75285a30d4a0a1c7b88f4b286e3daa0cdc04f1ede152c7528429116a204c3af881b0ef620448b680c91e6e00b42b58769289201ec77c8f59061605cc343804b06cd03260c796da80ef3dbc07080771ec2152c0de8f370336384406481c71ec50326021819b1c220a840de8f371ede01dc7b0854b0552038473c8f471b1e3d9c1f580fb01ea0a247b685a30aee3a9c355869d29ea03244f641c787ce55da0dec1c7037a3db20e3c0771ec20aa400f8e1101fe3dbc03b8f610a9603841438ea51e9610a484041bd8336) (ReplayFast.packedGroup 6 0x3d4c1528cf1082e5a6422382a90ae6261a169c2a905420b4a074c0e92a5d15b62768aca8aa720341e0454f88aa1be459d452d84d626ec68f4529895a23fa290c6b1183619ec6bf45138ad239fa091c12309311446830923d1b95142625a93348a0b1814121450380b21152280d1212d3644ca196d2f9065a12fa27fd0cf21aa43347e582d5806a0b52270c3bb0efa501a252c4a50dc5137e7618eb11e6237cc16a8f24894b252c4a684e512a10ea67f48f8505ab227c3e2879b0f7a20fc1758d0d232213ac8cb428d889211fa113c459087102163528d050aaa0ea4331849122a243fc244966d297212742ba85e30552211c24a808505fe0b549d98609038f0dc41444085807a1554352849129721254b3683a91a0a198c146915121fe2f0425c85770aea0aa4423806d20c2182c04288cd0872071c23e8226851b454487f81950aea5c64930920505190ea6b3685750bc6197c3a285af251e0a3c154969f07510b2e52e84a514b6133c53184ed0595133e3a186532495129652e8a5f0e7a1384288886f113228d42eb82cb14c61d0c32997250b0e48cca2591b1149e0ccc0d58afd054a2442165ca5f146a175c63c428580420b2c142411b81f603d408d447d9eb6425a23bc4910149112e22583da88e7418491e400980121c2a080c0090201109e00491d8884b0024b42441d80124d6220dc00910f10f96004878883e700240f943d580121d9a1e7c0090f490f06004887e8563002443e4247801221ea0f8c00910ed07be027856b0561079e3588c1b0cf648aa024c11f121900de8909117284e3e02007c5772cd9002601b84a50a0213fc1e78427001201240e784f710ba218441f88172c4e23240f784cf1b3a003c6ec404983ce133c0f78247094a012431b8c5f088a5a5c1f28c4319022efc36f8c7d0956595a004c037094a109c123804903e2002463e8c8111920f044084009806e129421385050a02140c27f81cf09ee21744328861103a1e1c40b92570a420f54004930487cb133c0f381ef088a12ac99a43cf848e31dc2528037009212246e7962722ea205c4648de48783207428494b9188507c62528545006e00cc1f283cf077d07be20e8247006e01240f7848909bd07be1238037094a00cc20d842483cf140427f8acb0a5213fc1e0847d03de079c23b41ef855213fc289894283cf00dc23e84ff015a2d3c28184ff006e02b45b681e703de07c425789b11aba073c239447d878217cc2948247099e129401b85050a02140c27f8459142e14b423e88c918e62044295883f08ea31c40e78dce88fb0f04267845908f911de2898a1087830f0427f851315590f062a780e10a52133c01b84a50066141427f841708b6285c5c8852d0a960f0498f82a5167211f428284ff0a52285c38293b327062c821e0c50509fe14a450b8a2f048e00dc2528033009218dc280850308fa23249d9881110362c84256883f0f0e2e4c1e08b0b0c4a11dc0e78c708a9f153c25283b9099e11b420084368a9f11bc267452d848e00dc64081cf1bc914a612381de883b129401b841d084e36aa289c4a5006e10a42138de4899f133c1238c6a899f012426784891b75133e25296271086217c1dc80370a0213fc26796291b85137e28084ff1b563194b158da4894b01242488d42884b32046d984a51bc90fe614785a0848f12540244037809200dc24a8bfc806f012401b8811107e589c2448c28806f091c60b8037186234ac61b42478922012602484252c96012426f8bfd1ad6091cb1a8c02848f35ac280804909be2ff48c88843105a091cb318424848f012461b8425048e105c21683f9183d137e24984258092305c6b58049186e30c4212945909be00dcb1d44df9ad6153c0248c3718621094802962e8837106c4159502848f3094024c0491aa103160e7889f05d62eca024c0491ad603140198549085246b440b88610a263572024cd43090e14a40628d6b00923694b1b884310be144c6d540499a8603146b585010a0613fc216941f2cc6154c296856d00922db42158dcf19622cd4b224049ad32137cb3180492c6e212442187c710be144c2498cb1113e31da024c4af095a36442848cd1048e01246ea85570af219f4367859b0c0e136a024c5050a0615a49f983d517d201249c9456d89564a1c2169663018a35ac282850103ce07bc0f885030ada2d9c5c58b550856170c5c48dcf19620aa425c8b35128a11cc4db456d885a598ca0f850309be117422f856d0ae225044a485c3128d15c6281857116e21b9c6e78cb12c621bea2b8c0ad1442170c50f456d885a457c1168fd48a5b10b428285010a0613fc2968b6b172a2e1422e8b970b8644045cc452d885a507c255852c8aa720848ba88612c6e144c6e7452da84a598c28084ff16e62c7421584ad173a12bc4e28d950a5a209441087c722ea1becb1b8caa8a5b0cfc0f381ef0dfe140c28488cf273e4fcc9b945299ad603142828423288620bc430962f1afa108c2829443105e2184b1791752c6e121c6e745098a0a140ca8244a58122141428084a4818b14a46c285050a02124c640802f1bca073c0628db30122129621096250a1103162498c811ad64b842438cb91bb20baca2a9636801f129422283dd145e031428e800e8a5335ac2948dd92c6e45d440b96531bc914a66f28d6b0a0213fcb298427102e218427b81cf2c79))) (q (q (ReplayFast.packedGroup 6 0x42c0488421098604cc7b88053020e073c73683bb169a26bc3be8075015d04ce2618421012218548be8475108620b41fd843b2d323e32085c3a922490336248800b006e124c24d81092cc6188c035941f0c31031670d8ea105d6041c30a87950fe101ae6f98e0f1d86400c7a28e31200e073c083861508f2212442088430f3a1e1c3af882d10be1fc4099817900d602367f4941f1fe101ae04884210986326405783fb09f213dc29380750c765b2c2c740539e623dc40e789db084244e4a0f9124806f121c005966309223ca47ff9149227a18542498f97020e00dc24d963308f100de08383af2cc63ffc018823d12c618bc8138e99009e227c3de883f2cce1d648c8904901221304717911e801704243118493090e598c24883cb1be6002c06283af006e01ac89794511fda3a3c8998f191f1236fc58492f1047a47d430a81070f7a106445e926f0dc21b7441f81c5039205d434484790946126c42a884f12c60f3c20d902301c60234029935105220332035c06b1d763c7c16a8eaa80d743547e586e724ba01ac7c54037818a002cb3184930c46121c248941f015210ec01b824702163dc40e781df13b5042e1e585490dce042c7e4925d00d63e0a123d66307962f441238eb902163b12123d663048e3c547048f2f094e525a123cbd10796042c16a825482171b9c30a85ab0986525c417917b110245d4430888b0c7a11ec23a84f509f21714334810b04324ce201bc3af1be60f2c01b8bd11c063c9c7568f2b185a3afc78795d923ea041c1758615047a16ac3de87c70dc21b749f187b3107e05d42b2856708f2128c4298246806f0ebc01b8e0f1ffa3d0471690011fce041c30a85ab0122510c417917508f2126c4b18fa1047e4d6a01bc0371d3644848a384a7288500de37d861507961ef43e2917b107e1e6ca2180371d0e3e0431f91f5117a2cf48cb8909256a213494440c58926121cb318491018a3c847c8913f224e3fd444f941f01521ef488b843b137103161e584912cc6121c24986230c4a002c7768395018a507c7f28e8522363dfc26392f0818b3e1c7f580c522590e5624396631dda0e5426b8fea872b1244243849300160f2cb3186230c4a3bb404885ab161237cc26b8ffb072a1b9c054843b07fa20cc417917b0f0e218444580af09f60384287846f0be61712054cb872d31002e243800b0152107c2158f0d283e3c5a054cf21224e108ca0f911680171244b3183cb0c463b0458484931be60ebc280800b0956258c1fb84230c6a08f437d87bd0f8a1f1c3cd858b0ad6167ca0f94511d1e3e248cb804f020e02a22cfc23d075e3e04743912123ea18542df87b28b17408ca0f902087ef0ebc6f98f191c063ab47958ebf1d96507caec8107047a2cd402783f71e1d140620f842b04aa140416a8eb9283e3aea280cf1f283e3c5212aceab283e3aa2005c4912cc60f2c3118ec11612124c6f982550846140431a863f00163a3ca0f8e86801718544848687047a108c1d78493090e4bc43de883f0b3e126c4b18d0d0b7e1edc25f856b0b1605cc0058f488c7f18d4a2882eb283e3e0231acfed283e3f9a2cfc03708f2507c0838f8884ab2c246f98ead1e563afc083861505d64f8c12a93df02e6167a317d3ff0a5e5022313c7511c8118967fb8ec11e463e4c89d80c52281188e2ab857717fe168400984ad27d51876a0f86191fe1186e8a582d51f31186624891392262121c249912b05aa3e32309ce951c363a8416a8e988c23330c1b5460785ce45522fec02f005237e22fbd10b08d914962a485250c821b9c30a91268bc71ed486945df809648022e8c97312de25944ba953f12d116d611187928b333aac7ba84291f19138600f8559007a16620f1d669235504d683780559da2121c07c8f5900aa105cb3193ff0ab641dc09a8fc308563efa09ac4172cc604d42d490a0826b105c9ff85310856174484f40559eb200bc07c903b134e16d42ef855b27fe10b409a84e1138e2e3c0e781c503923b7c11e854d075e041c69b9011211e15ac0f185ab01221ef4b3a87590f6e17dc2fa805300aa187430c842689c3156c9ff842d005e178c7de8fbf1f72041c27045e38a9a3e3c83641358ab64ffc2168f59005e03e414393cb010e4ac416b8173026a1e5c3c0940727f240aa2efc6f72562077c91689e88ba318540838549005e0bac44f9687231e1ef43e287c102e6073c8bd883f0f0a223c8e68b3d283a130488945b59eb242842e890770b6a598c2d445b5805e16d22e8cf59005e156c9ff85b5885a3b8484990a1214a041c2da45cf9f863ee42118eb28b6b073c27045a9a14a0b547e1459f9af211e22cec4211f1d166e07c803d0ab2182c2ccc7e928be55642d188470ed6410a072c46f0aee0a3c07292048a5b00cc01680391be90cb619692671b4d0cb671090eb1c150c164bf8347152909b63a08733168d063e19986090c16063c9e988c304da53fc3f4832d014909b60c7860906660c149e988c3054615e4136801b0b425864b3685592d8e4c62182c18f054e33720c7c6030c12418419985970b32166c36a91a905461674296860320c21b54304830515c6063a2cec333054e0a8caa98c3e8b3719ec15391a9187d1616b31910c857b056c10d80750579160e18b92768b035b3c87b457180fa0aa44fc895f067627fa165c2cb14a90b4e169845b003e) (ReplayFast.packedGroup 6 0x11e635d81a30e66145c8f68a61232a1ec4434886b04e6137a10cc2770a1e076c8ce8219248a2a4a10cc219149209dc28781db233a23cc47882a5124e11e4124c2a715b108660ed8277053e0a8c0f641db8a1e092454981db04ee08648f2895b2489086612484eb04320aaa124d68303b508661528a9309d609dc4f382190a1e076c124871b101621c43264249854a01f41998cdd1186488cae386830cfe09220edca8304ee279c0d1850f09d60a6c56c86db255e2a4c152892709fa2ac4af287cd0d661b2c567895b03b6133487990e1024e0fc42d589f3086e484c61e44fd89d62b649578a93054a249c13b89e71cfa13f213bc1c311e6418c56e873309d62b6422882a5053e249c52482230bae1fcc7d78acf09c609dc94144eb854e11469578a92886b08ac3a4829f2635061656a82a9097212ac4be8087158e056c1548ccf15464ae44f38461124e0af40c28abd066650cc7a88acf12c610d4052910115b907b656e8a9313ce2b642288aa309d601f44be81ed042e293427f4435a57a202c40092b507e210d2275cad91526249c95e959b259a202c55e8ab1100250cc22b8acf256a4ca4155445188a22a4a0f6ca9313ce07b4228cad5233a49120f6ca9315ba2b6410e81ed239213cc2e1915b259507b65498add03da249c2318451157a13ac27fc2a1149113ae95e880b107654f421a4451952607b4493846328662b3c27590ce83db2b64551817300ea13fc95e959b259a202c55e91c90f222004a19880f159e292495a83f108a105fe27f85031fb613ec831820700ea07b410d96eb100e1e84b7a817e83db086c0f681d322ce202495044ff8536163456a93a510ea203427d821b09fe4a847ed44ff89f6163414d8ad5274a21bc8b384fe8a0713ec2c687d7066613fc3c687a11b0614062558ac689ff074c05f84fd853e292227dc97b12fa16344b744f980ea2a7a27bc97b124a01d455044f5ac36294a26fc7f7112e0a2409393ad242e012c1568c46898f12dc9ec44a78cf619646f844a3839e078a23dc4912cc6124c23d4485a8ee2bda23dc9810612295223cc15d23d911d691d867f17dd1136981828887fb2a144b78a53154a1ba4551403984fa0a22018c3fd007200c477d44198cee165c91343fd8e463f5a1d4c52d27ea38940138eb686770cec01a80311d590cee75f802f1e8108162b4820484cb0aa496d8265249a29ac15492db1186118c6b6895d2a3621a441a8649079a12b42e8833b14d909969268a4114d630fc461833314d25a64258874d04ca32ec39885c30bf6228c41d90f50c910cee19d8a8a84cb197c30741358cf638ea05bd083152d02d60d1936880b7342c1648a1905924c54164808709260034248805b04ca05cc09a8055013602dc184898114c20ff45ee868d016a438a05bc493026a016cb4c81df078a105c164846d0c1a18142f9809b00aa065424384af075240ec24886f7007e4184143825d059e0a8c4cf80c906ca519469a8d710b764abc57280b709e2158c37890e321ae2e848624135890e1244249813487530b2424984870922016c3eb8087178211b409a42c9890e124c24880f9026b003486a8eeb2e16434c83790cd219e1b9c2a482e90f75026e216969880b7124c1d4813527fe156c37b82c92cc6016c00681df097212ec0cc94d700aa260440f809a875349dc02d42c9826a52d49ff855b21ce439477886f721be1b9c2158ab2826b00fc02d8135085a0ea209ac13500b64ffc22d85ef0bca1c4416443fda1ca3bc486390df07f7135c7e742c9810e0aac11892c123c504d602d83c501f2021c25c914c80b700fc83083fb0abe016c084825d0da6193ca1d405b807e0fec2af9663018e017483084931a52077c09a8405080610047d3805b096e12e499f88c280b7124c01f89a70abe031c830810901060974369801d00b60164181871f2876545425482c903820c5a1fdc491090e124c27f800c87f3100c22643f796ba227a1ddc00d20960b9416d8fa88753020c1cac05f0a0506e60dc848485231a3427e405d807a0172147c1df246a276a12ace052e1227f2123c491250d08fe38787170e3e4e2417641c98cce1ad431c872f03e2531a0e2c42d002506f6ac8911c82eb390c7104171952e41ec4b84019a40a0a3a009c60b0025005e17d83f88027168c25b85570e02168c0d4945f079200647539615002a5a6423782d32de2104c03e801700261a9424386ab095a4ecc0ba81712dc21614176417581f603d425b820f2d32232cb79413394c204bc4d5410b854624aa066c2fb0b41031676e8edb1dc60b54759406b80d64282057c309130233740de40a99cb22aac2b68ad081233c448a2408d9f12425c8938e8f225e05a4899404985ae01244c0406b9ebe16a48554053a83e432a01bc49303bd002e24984870016124401b80532286598c7fc85511e4a3e540e7912b283e167488c4053806e121c00596630922124c02989630c5e37cc26f806b1e8a38c48038fa30c2a08fc027808d020e0ebc048876319f901ae24996630016124401b80530c5e121c31184df1be6184c035861b015210ec057810b0122130c25383fa815f598c005861c8153002c054861880d7124c00596630922108430c941f0215014e2498037090e002cb3184910212137c24896630016121c01b84930c46126c084806b1be612bc25580c5019a)) (q (ReplayFast.packedGroup 6 0x2b121dac14d076a216449043b5829a133c25b81190a160ed2267c4b9099d129e25b84b919ba053408c84ef10b22a32182c0e7096e046425c824709ce081c2559677094e0c1458b8cdd029a3ec425c84ef12da0af454544ef89720d1c267c85912ed129e25b95ef076b06b454e430581ce59dc25584b702321cbc25c830511f2245c48e891f043a547c6b78854860b039c25584b7023212e4273830512ee25b44ba88bf035a259a182d677095612dc08c8075060a2a246a28ab4860b12ac25b81192a6e142c5454247840e039c4948247060a2a5425b8119097225fc2858aa4860b12dc08c84b912fe24a42558aa515920c141998d832a6e1e8c55f88b92cee133a182c75527a5091e07384170152081c7d7892915ae2a541238adb2e320c144bf8a9506660d1c0c78341197604642538a62860b088c3624247848e5c644bf424795ae2a544948225068246a45314207882e081c054932301cd081e152807d055212dc08c824715b625fc54a8207167d091e07384b702320aa427382472646161454e4247896e0464152807d05524c8c5668977167e2a320d6c14d10b1039e123837701ce0aa403e82a5035a13cc4f2895313ae276425b9033167e04620d6c24706ee039c152807d055227a44bf8a950426140c25b81190cd20c1410381ac81cf091c1bb80e7120214341da933f0972276425b895300ea14b21dac9d70972254c25b850d023250b44ec40e7848e0ddc2798929042a02b41da8a6301ce13bc25c897e89df2a542818a310af5039e281933f09722a9425b897f00ea039c08c8cdb257e2afc3d1845d1172133e8eb8ada876b091c279892906ee133c25c96cd054e1f5c1a68aa512fe046456d83b514e9133e12384f306ee12e4281897f152a24a425b81191a8a01d4552424789de15241238d670ada162c4bc8a8f099e248c3dc8ad32546202c3c884f91c8d162e12384ef0ada2a3c6b384cf12461b2c42d81192bca1bdc6a48637095e5624561456d848e537c6b344cf854a133c03e811905522b4c54789791f8e2a7a123c54909d215b43a395d501f20a9422f807d095612dc2c58119048e2a74542896f153613145188a52848f12dc08c84ab00fa163c39b858d048e25dc55b8a8d15820d1c41b4247855212dc2d184ab00fa1d1c3658247098a0b8c2ceccdd07c5163e15485a300fa1d1c5668fe10d96091c17183e280e30aa40388e271521162e152807d096e57941b545858b1a2b322b6c54909d2548454e8921015a15b499f8585151915b64908a9d097225dc2b6845d159a161454684b70232303c14f8a428b0b12e44bb850b0af712dc08c456d92422a7425c8977156e039c2558ac08a9313bc4f184b912a6152408c89d90af60aa499e84ab0ada27942e9845f13be1cdc41b89dc8af7276425c89531202334c2bd84ab267e277c296c52d06661f5a296c21b023214b48dd89e508ba27722bdc11913b2240425c89530a16275a2a4c4ef096e278a296c7370be6086c03a9033231113be27789e10d9614b42a489528adb0ccc1a395bd13ad152610f8cdf13ca546c43a880d10b60464ab987cd13ad14b64f086cb19be13bc4ec84ef13ca01f448084bb023240cc34786f68a1b12ac4ef450389562b22280d2bd29f24ad227fcabf1daa277227ec56f269e0a4a275c4f3266653ea26fc98d12aa13c44c844cd96ea38ba0c3c1870999134e2f190d4899b380c5948e9888f30a1c18442cd8a1a0b3220ad36b258d07860f0841488eb11d41974465888a10da228d06108c90a363468ff281e703cc146438783fe0e1a0ddc3350375112e2bd844a887f18042b94229809608a216fc12705bd107e1dc8c8487df181c51943cd8666354a1dbc16713f506de83081b685b70b5c57c42c985860ca2124c26f2131086616e82e91e6507b67b8905f05b60e4a0e9c2a91431061603e836882ff258c05240b7954202dc48c89d9152e2d948e78a3c823304640c28a4902fe13320c2c29f023105fe08c8249154602fc0c2897d02fe2b7408c81db15aa17cc398850309a506160ed84b915a905fe0ed8ad50232418c0ec82a513ce2ac43eb8927230e0a7c1998215149202fc075878d0f42076c56a84ab09722a8c5638d8312f9046608c817f04322ac20bfca9303b62b5408c906313ce085c0c28ad90e7e0e842d18aa325ca44040e995a9275e021a08cca9303b62b540c281ed097225f410e8ad90e7e0e84402889715ba04645588f7b29862b3a08cca9303b62b5425c897d043a061456c873f0742168c55181d321a205fc4938da303be0464164934718cd09de8ad8ed284332a4c0c28ad903b62b5483189e72546202c3c884b912fa2a8c13b8219267909de4938ccf1c8d0866549818515b2076c56a906313ce4a8c405883b0f5e12e4a54845f09562af456385d525260f341db81eb087e107c94841d39526061456c873f03b62b542318457124e4b4455e4185952606144f382a314920aa449380bf03b62b548318add0e6a12e44be82210742202c3c881d3154506165498219030a2ac210cca9304322af415489270386461c0ed8ad515460a8c52492fd0f1620d4b76850084330aa449381c3230e076c56a875108ba189c151858714924bf43c688272d9e3d444be83cb1546333c1f74185830a076e13b850f03b6467456e89e704322a0c22884eb15b211e4266c2a5124d) (q (ReplayFast.packedGroup 6 0x42c486988cd1a9a398481a8eeb02021bca1c9c121087e10e413841c7930e05c2090c6af0242182c3eb823508de11b421f81c7088e10da0e3c69d0242182c3eb823508de003c3b592770e9e5c0c23b8127087e10dc237841708da1bdc20084a10726071c18044a18dee071c8a7439389ea0e4c26f9735094a1b9439e841c88ef0484007876b0e9e15648fc87d7046a5c0c8f1946b03f20a1c30596f729b6570cae2826301cb1bdc0724121824247e423b4121801e04841ad8477846a10fc3b587e9087223340b88e6082431abc1528121054e0a7c239412188ee1dac3a784a12e06478c08781f7053e4b0cb7f81208943066c14444778d5e453a21fc5570e9e0a94249843f018e5c0c8f182a7053e07dc0fc81a928be098caac96ff095a11dca6d92e108a911de830903101cf5c2c073443f854e0a7c357843f267e124c152800f061226042c3843c887f06a43a782a5038a10fc35787d70bee478a21ec43d00e111ce03887d70b0e10f651a891128de2972206c43d1d650ec600d8015010503962bb906101ca40c214dca412b4108be2eb80bf0b6900ae01591c284130464038829b1482534a092c21b26610216025836a801f1a94b48800f092210e2007d66d0a721a9429b800f0922155410484891c261254117860b010a0ec47aa804b081a0494818440d8d4a59b41048e13045e0ec40258283045e182c2394271919a18ca104c6a50b46197c352966d0a72586429b800f0922155430582710c1208241d8840d0666160478582a718310ec6b36857908ed09c625085790dee41841d892970bc209c2250c2a909424b0430586f70922003c5fa44c3895e0f82250c6f708ef021423b4271a0c2577c13844738922125457f863287630ec494b4285850a19ca0e8c0e303a10ce626792bf00a20ce220ec22329d23ad46454383883a200a19fc21f2b410ce639a83892a8e4a2468e86690a862ec42b4863911061d7c40e87b72dfa22842ec83c085b7140426584c325e90a667f7913722520b54897423b874608ea149cfcb21622334ad493be84570da40d2c4bf0016538a0cec68d07d23822090c5eb05b60484a8a418389261964184416184fa2cba0afd23f24361d2c16384730c5502e626489e2816b03042ea85b480e3060c05a8adb09ce2b4c11584f109da04648d9886910d6477444b81a512f608c40af807114be18ec77e83390e421c0c35c8a7115022b340b381bf041e02e4a31827305320a4c523407182be0ccc0c181a512f608c42738ad3016a2b6c11591b310da213c278873300e2249447788ed05ae176c2578a81158a0e0c53891e3071a0584250870d08e20a7c52380bf2302557c0ce84db1599057e0c181a512f6139c56980b515b608ac8d9886d11661fbc276811900e2249447788ed2a82297c2ed8149150212bc1c18ac514e24d240af9360834b139c56980b515b608ac8d9886d11661e840c184ed02321ccc038892511de23b4aba8a5f0bb62a041c18a710cd61c2419f81a504161a420c1c22b016a2b6c0c18a908457279411593a112f508ae4f284ed023208ac54884e729c22b4a115c22b2352297a115c22b09de13b408c80b515b618ec2738ad300e2249411186bb2442138c7d78acc89db02d456d84e715a613b454884f713ca3ebcb08822b261a45848ab8acd14be597c54082cd09c64d8c53844f7816a2b6c2738ad3236621bc8b384ed152201c44928223053e1dac52380bf09ee03b20c1c4e725922b4a05ad5e9030625ec9d0818312f601c4273811915a6579452f892505364e9443487f713ca5af454887cd2bce5a0c3598353150202d4538418389ce2b4c0b9829b00e2249455084f7274a21b43d095e514be5aa40c1876d2dea2792273c4e7267e12dc25c8a91023225ec2558ac5285a2a82273c4e701522abc038892508ae2a8455d84b912f612ac15e8ac489cf01c425c84f7097201c40438e6480e301c427344ef9e022a02038c071023213b625b84ec80e30e645508071095613b69578ad289cf0a9454844cf843a403c69944a789760462213d4bf05690e4e71694bd1ce50ac635d92c724761994156958b05610d160d186bb084d091e2a695b6815f0aa425b85a30956124c2489663054a002c03e8247267a02ba123c2a500fa0aa493b845f113a0a0c054811900fa0aa4070809109f606bc1a390870b9e5404729421985ae2dda103ceaf1e5907b627991e0834b0cfc0d24125808e04920d6c39303da0b9c10c40e7920227444ef89d913aa1a5c4ee40a981ce418c10380e7048e139c0d680a92352133c25c84ab096e046442c872f124225dc52d8a9d15820d1425344cf895612dc0a681190e5e12e47d787d7124225dc52d8a9d15820ccc253c21b0c7601d48c240a981ce06b420b8faf01510ff61a28118876b056c2568ac2836b142c4bc41ad835a091c27680e7040e105c05483b5151e1cd449181b52bfa202c3c882a3148a203c95584f912f10ed620b8e7708de434a182c50b153d06b612384e7040e039c25c84b7060a129c1da8a8d095606b408c896d1516245c10d872f14a218ec8c280752bdd0ed625384b702321cbc25c83b5099e140c10e84ef024e0ff448884ab0c7654aa1fec21d0b8612dc08c84b90a16229438183fc8a07170c47c896704424a5438188a489df12dc08c88591242142c54e44cf8232249452f84ab117e) (ReplayFast.packedGroup 6 0xa8407d81c1054a0194144837d06e2040c8a783cd15f901fe22d8049086e054c050807f0535054e07d80f5041e054c22d831900920994057807d05420704152806501f2301c15c82c502c62bd41bb9551164d0a6e02480af054a03e49804265815e01f425f82a101f601940248f01255a10dca1e932304ca0b2c1f0829b0a6216c41838499264e0a2214dc45b009210dc991829a8597116c0248437264614ec14dd6ad1071099622d8049086e001441c42098572157470641c180ca0704af492b283830a8403282a500fa57a466e81a1015e418c37b8637055212547ac81c108b609bc10441c192e2276c0e0812f090907064b881c11601076e15280af00fa0aa4547897915ae02a423980708343012467240cb96f251dc5994065abca46a40ed80652352032c0d0843f0b0e0a8403e895313a2175c19f40cb84ca161c065426583b646a403240cb854a032c8d4807d015e257421f81a10542476c52540cb834213c492282a5087e032c54385c305420a940d0807d235202bc4ae90a9087d032e0d0807d054a25b454291b310da213c43a91a9015e257422d8a8904ca29941c6815925aa2a2c1508a3b0196557c2128a8d0346224453b426583b60a9422d8a85034246cc43488350fee09943f582a126d909961a895312346374453b41db834246a40ed8265054a275c27882a90b4606bc86f4265854a2a520edc0af00fa0e647e281a103b646a403e94e12592254a0d0c2a5015e2a3c0578ad7015e46a44f181a1087e0aa495e880911320a6c73b845b157209945e2429ba35217e4132c58700c906860578a8f235210fc03e80af1c7a25740d09473048b138c54f41a180fa02bc4ae8e3d2b32175c0d082a115d5068603e80af1c7a1a5454f40d3947649d4544406581a60a94af18049015e03e46da8c07055201c405795e3054a33d4398845b05960a8403e895d01f603d41e58069063207fc88e826500ca1464a3b8f3881a702bcaf182a520fa012407c84ad1b6a034c086898681a715746784065815e0aa473b845b0a51012624982a5015e01f4069804908b6031c0d0842d008a09142af806509220aa40ef82a1050e257437b899f168a097c28c886910ea477440684ff255e49d451d41a180ca034c22d80af00fa06840ef82a112ba0a6c2c382648343019402480c7092251dc0ef86f7256248b4500406583be02bc4f180f90092031c057807d246a4ac4006817b12f1012615082a508be0b5c03e80f501f61244231806506c21ab4486828903420122231c4911302117e069845b015e0a2415282a1092205f423c833300ca0d4429443ad8982576c4ce84e513d10dde4d68959133654944d4429b85520a6c03842cb815e01f415480710a0e4abc4bc8ab9043a57d214ac4e301b5070609789da830b2ab4a3a8a8681a7070415280af00fa034c0d2818481a702bc0e080d32bc603e419982a50926077c69f83770d0e002cb3180130fd9047e03885c31cee132454a40d383821ab424884930016598c009807d054a03e41b082a9066602bcb4c80d301f60a841658cc71e760c7408f82950bce28a415bc1fb0511070605796992cc6004c0058491056e5454b7882a1090e070215bd66301f2124c6f980af2d320a94248800b002610ec03e80e1034a121c4618b19056e428c8439211075a394a15bcf59018a10ac03540af854a118c03e84df098e0aa487e82b708c602bc26f84db056e0a9422f80f900fa12dc42888c289c7163408c44df89be0adc23180af19c9137e26d82a1054a117c231807d055225c454380712df2202c404883b11322a9c51f96ed27fa2aa425891c889b7118c54b84db096e0adc152807d2b92339226dc463056e02ba267c07d2499133696b94e724e90ade25b82a508be118c03e836b0096133415b8283130d0ade03e836b00960b5c15485a301c2472414485cb056d1336249849100cb0a9407c807d00ca0daa20ec0750839132e3da90d4894b15047f842cd892642c2058c11706362d5c53980b105990cd619a8d2889430c6c1d183a51c9d11de6c9880711663dda239c21d04ed10fe154807085f7023c9a694ba829f245c0a78a84837b124c90982d705520384b8581bd0b46174c7789135225e3e2c3c19136837b5c2c2af82a100b6564403e895d2cc60aa406381bd0e32306c2c381a928be2eac4ca906f0ae235b44f595a0837b031c15082a9037a571417d41bda4261bdc02d92b7090e023483784db137a06f473c8c44837b01f40de8cbb133a35b221ed06f03be5c2c69a44279fce3ffc2118ebe872710a49a9433b9fde3fcc7f58fbb02d23cf2160c2991f15096616a82c11e2d08d67b88f1f058242720fbc47b00160aa42f989a709224ffc2499299207614fc054833b03ee425c8998fed084e44ba0fbc2a9010e121c01f808300b24a6425c82a300161814b4c8455038313341444121908e0b3cb4f81c081cb0a7c15386af0e9e478c0fb80e52dfe003c11a87d70242161c97583090879048e1bc828881cb1abc15387d7046a0e4c237846d0ed61fa43a791e303f207dc0fa8121001e10fc2c3847701ca0c2418195c304b24a9c0918b1081cb161c00781210d5e08d41c982a70fae11dc23682630e9e478c0fc84730ab2570cae28beb2dee0392239c00f02421abc11a82a7130211ca23bc2a70fae11e4143843d930210f2080c00d17ea))))) (q (q (q (ReplayFast.packedGroup 6 0x4648b180639152519439c82230a3221bc8b380ed017e28dc51d40518e964fba022c10921610096b3791bd002f17cc775801721a6009402d90b1006602842148045093e205444791ab050e016c858865d0a4e2224823404580b60aa407b4025802e434c01282a30be63bac0229213216202941438033085239e4633865d0b5a411c5fc9040808b3bac86982a3002e00940228e51004e42642a085f3050e40b40288e79014a0ee4b3182cd082e11f40f14051808a009400b8287205a426486985f3192e42142b4888d0152425a022c025002e114486982a31dd60a1c73090d1206a009c2a081190482023c2d6922505ea47dc2449057001a4334082817b075e18849ad90171cf2311485e80510eb900968698eeb018e42c421480330be6020200bc587002d006648b92451245005e0078559002e0a8c0128203003202940498e7924364b0c0af82f30586006c98181008033005c01282030ab20aa483083b9008a0f2416691a90032165c3a584ad01ea180c1b2853d00c60fe407340f58e964184163867b066a14f200cc00f0ab201141e486f7002e00941019061247e16842ba82870c1203d493d899f1c76102400c40f5854e0ee416680250879024e052920d24361d2c92940258be63bac04980c7216210a42ef802501030a1c8179034802f0a8c2ac8077251e0a9c94282a905fa005c17980f5010249fc461906e81eb005c0a4928e802f182430182fd251e156403b803d001e0aa418187e901ea065400b8d71059d03de7ab8c6681eb156424e87e881c30ee446696da819702b499840c5870e0df410740b3927e24bc5af8904815f085c1d0408d8972345203ec07d1a2901fe07f858280fb12e4ae44065ac46558c1f590ec80bf151c6b940438aa20fda018c551048d00460aa81570021007e0d181f280070aa4024801f00da00c42d1800f054a017c1dc82cd1636000cb3194610379000e0708049003e01b415280310b0e003c15485a300e2017c0d4900b0aae15ccb2882a114820194671856307720b3458d901f00fa01fc04680031d76010c79e408d9e3e3dc4021c1cf13ae254c10e817b28e5000e0708049003e0a940188587001e0aa4038805f20160ee416681a9203e15ccb28855719c6158c1508a410b46019403f80030aa2094c3e2879b0ef21e14744808d05d6010cae68ec8811b0384024801f054a00c42c3800f0552168c038805f0352402c2b996510542290403283b9059a3aacb8580b2808701c42c3817b0086387476c407f9e323fb4899902300863e22032d01f07720b3420b80a92cc63fb4883913320463e24256855115e250840bd817928e61faa02fc049119a012400f806d0062003c15480cb2b861bdc21c8577152e2acc26590f88063012400f806d00be0a4c00f806d00920a941dc80650666017c166803116360aa403f808d00e2275ca3a89e2811b0124166970a80ff012400f806d059a2c6c15482370a3e1d34b8585d2806301248979135015200c2032c0e10092007c02f83b9059a01b470b8491090e2eb4046833b049e02a43e2879b0f0a08d40328f8b1f0e38647ac4065ab9a0964062405f8092007c036807d00be0ee406382cd16365c2c4a9906f02f6003202fc049003e0a1c07090b10142017c4668eeb00fe40d202fd0b100da0fac71f8e0100ca44d200fc049003e3982021c02f0aa20abc5b0943101664c3c6058a88803f007c024805b216100c602480e11e363fbc8978b8d1f15007e00f80492cdd007e05780432db6012400f807d197e03d41dc803101ee017c041803b01f22eb41548071054a038475d8fef1fe63cf4271919b2d56206c358879d0f0e1d34ae68bcd08f2358a07ccbad077243ec9df8e3305223fba07bc3b918ce43ec9df8fef1f763f7c346820481eb01f4a788cbf054a007c1dc804901c20174b27803d050e028463380f51db201fc81640f580fa133c09a95c8808702bc03e8cbf01ee0a9400f83b9009203d4021805d2c9e33dc0ff8c670652493483740f58772032e02491fa815f012473040a1877247bc2a58545001e44d203fc03317bd019604783928093028403281c1055202bc199807f054a3f8c02483150d6633c4054811f161e076a024c2a900e2028403286af066601fc0e082a5009202bc07c84ad198e112c0c28c5b0152047a032c04900fa0a9403f8065019638344c38065054a01f4065807f015e5a64050804901f2111407a86ab041103d603f80af2d32111c22280a100ca0a9403e80cb187e19ec02480f90376082403e8065054a032c61f80fb01ea083c0b780a10c561a9c15080490552003c131925305da0de48cc828924160472065c07f054a02bc15481a1030a032a050c2a500ca012403e92b319ba3394152807d00fe02bc58c407f854a0194057807d055201fc050810325665a441379072820712b403f40a1895a337203fc0af00fa12fc132807f009210dc050845b01f603d40e082a500ca03e408185f1180e0ae40b18af506ee0e4402081148207418402480af00fa01fc21b8b5b097e116c15080fb01ea019407c8289287a29f40df84812766046c16886c1041e122c33d816b2341028615080650092003c355869d05a6090c8e984d1287a482c144407f80fa02bc25f80fb01ea0194024807f001e1aac169830d0142482c24c40a180fe0b4c057807d097e1a743558701001e) (ReplayFast.packedGroup 6 0xf44812407f804a0654001803d108e5a7c0418f5701da06640c8805d08da11bc96c8059032a066483083950806478c0ef83bd00fe096c1438dfe804b12e4077803d010601640018f5701da066402e9061050e0aac09a825b0bd211b46ed805b004a319cae540ef807a020c02c80ed03320174001906100c60a1c3b582ab1c5617a42f640ed89c2166c00b40499cd203b472d8df9009200a473085411cca10ac077842d1cbe16ac08e811f1cd61b9c2e6888b091e45ec64c8e62823f03b472d8497023b00342fe92351cc203b472d80ef085a397c2d58df91cca10aca03877d0f0e45ec44a8c9911a2398c2468e6a81df37e4732842b01da396c249828e81db39946fc8e6901da388c0778e6b286e047a077cdf91cd203b47118495246a3dcc08f40ed809200a408e87c5103237e40778e64809301247118e61026e03b472d41379cd2003c73581370092388c3578e491cca0b9c3b74137ad22398209ac28720a5012673080490c1604d4b4880e505560a1c59794da826b065c730411f850e38e2062cba920d5018614b844f05560d341d183a500c215f4062411d8a8e4bc4a628df881db07146fc8e6901da3992088c187051d042e0e9817e82130d0c08c4105980e02ca080c5f301a2326c0328c5b18ae32b444984a2819712ec03e40b3854e2a140848a9f0166005c22e84610732000c08f811d041a041419989d90736202c3c88101019605c2080ce4702a902ce00b845d08c20e64001811f023a08340828333120a24cc49a80b3020224f4699880b1076548449c83f30215040647e8333073219ec1a8892d0736202c3d786050c2216bc365892f127213a474040b388c224cc47e89050ea20c2c49f92bd09e6202c08087af127202cc33d8351125a3a04497860523a502ce49c8905127e4af4403884f11fa0e641b5893d05ae12ac49b93a308e204449d980b2823f047c08ec10506ae047208fc109153e04141cc84b723520daa08dc00312310416084830b000604dc08d8121153e24648318aa5002e11741cc868700fa0884699880323ba202c41d88071166213c3d0880d0be60a8c471896f153228f408284cc82370e6409b868700fa1cec08d8109002e000c0a992c725a604d412f82ad044234cc40191dd0fee055c503815f16b249d408f415f8442005c2f28459169e02b420781eb09d62d8c3a285af04862c7c359837282af118422e813282a7042454f813707321a1c03e8003041a34cc4058791002e118422e815302e224cc0aad1b91691054e40587910006276448c80cb81962a6209bc119021204da0a0c60b002d04de25b8a9e826b24ec23080511bbe24cc2498ce48237042400b811b08ba2a7a090c1670269046e33d8121002e04cc230811a826712e404041218006048433d839900fa1a1408c8aa50cca04cc47e893724123472099c22124123602090c3990cf601f438b866520c60834919816d0c6e12546c08f5902662822084d47702120e64af4807c82130484084816728ee0ccc09ac0e1140904261cc810902420e643a5867b28ee0ccc15c818f191104862878d30823f0a8c573411d8972046e1cc80e6821301f4a3b410788c2005a082c339075e4e8a081c04908dd040610b92370a02108c97a40ff9cf24e646e040fb8802140456540f586ea4c0c2d9831481db135c72f408b897225c2014d0df0116003401480ed2169022e8728ef1005242d404581d51f9d022e8728ef1005242d41f680f48053439486f90d100b6399c045800d1de20fb40ef842b13b610b486383fb0922121c873802921b103e600282e281ef5a5c603408ba1ca03dc24990b51f9e022c86f40f79de243948fb8493216a439c4648815111e0a1c81c8cc521bd03d67b980f4805303dc01481070c2a0ba40bd81370f3622ac46990de81ef031c83940f5850e40e2076c0f501da3f3a07ac28723ee439477889f1207103b604590e481c34e841c24063870a12ec02e838501c233dc91d82a91eae0a8c153805100da046403182a709224054073c07d198d03861548f57050e0a9c02e80e124264a6c29981d30552211c1c281910316014407392c724761054919823f06da04646da817d001a40540a08c6d18c20ba43ad90e881cf0aa4423805105a2022671b808881c3016c12d838503220c0c1548f57108e0a1c02e80e101ce489c00b860d0c0a0d9428840e78552211c1c2870f0e3e18b417c94630986064424c40e184b60e140c882a9050e065402e803d00a241849638381133e376c07081df02410386830840b080e0202050c459238d024e74883852c8611642844081ad32005a028c2a9262901160018a18804b092400bd0cf0152009400784d3002e3f2c02285f304a2434a022c01705120094007805125010096868809301c242c401285870be601140058080808b024c77580e1002e011486994c50f82223c85885f3082e148c24884ca8127005c7e54081a17a43440fe8e60804b00946898081004a005c4d390b1012652f47e54093804a003c00b89f4810300944d388cc80a327d40cd957a804b4b7401240458a8e1292012c017004a0b3490a82a9216240ec2f9804500a242647dd909b210a52fc11e85470f3e0eac24887bd0f861efc84e8bad11021d7c04094cb0b8d0206248909d0a56234c84b4051855234bc01290b120760144151803f262a34bc03682a9054e)) (q (ReplayFast.packedGroup 6 0x111415383330076039c2ae82a724b1016600b804b00ee00540a082a7010a3304b31803b088a04d40c9805880ef005c020804b0dae0054b3181410c4e00ec2228135195a326c03b84890aba0194a1281cf097e4e844ed40778282005401d84452cc6012c09a804100b31574143810080a302940098016807f02a401f819b015a02e200ac0150505006e8c6836a802b01440258059054601dc2088015003606ca03bc5350a6201e202cc2a700a2012c02c8015082204cc1b1836a80b30144025813300b2031c2e585f31982480412e80d10a5e14c4208801b054e0dac1b0868706160f7c0248029180e021c06190091d8e3bfc809405980ee14c41d8841080a3598c0a0803b014a387c151810504d60ecc134403f826e1324078403b8be601b41d8802500b200ec01f8d0b01be014402a8f592bae4574206820722b255fc1278429211608ec8f84051854e037c02881d301c202bc547806d033603a409b40af80da038402880df023a1d04044851910ea2034437916705460554057813e82ab069c72389d0823b342c02881d328ca0424070808901be016401d802500da05545308a2d023a391c8b3880907421cb40d488e71646068c939926b098a288a0aac0890e7602a400c89e324620e8206fc0510107020c1538a8681074abc556407b950e055451f80bf07ea5bbc08c95e9156501660418051010207dc02c807b007a099406f831684cb009414440df81be58020fbc5e5072901ee68581f68003000403d425b9bea108c71440df837e3d3c717409d813a037a12cc05d193e108484942558b5615348d78c4b112a1f1cb6a805484a707340b14251a3ca058a0b4c049005241c4871800d02d2435a127ce550c3e3aca06ac42d0ca2105c1278049007a05cc02a81911eb20354768424f80aa4efc7df40338092422410380550772194420f881b00665b6c4e340339eb2012401e817300aa00cc10392390f0e1e7472a8cef260900ce0198d568477313c8534207a516012202ad069006b012402a8487092612444d3803480ab0124249805480d7124c243806a819b5a5c1f185790ab20332074c0e9023106963eb8207034a094413841a58fae08ec15395e72bd2168c0d2423b8476004c00b824e84771f5c1038491002e01c4b3187d704a21c9408c823b052a121c14c41a589221c940d242518fae0944256825129fe0a7c73c84af1b8d094615387d704a21254072872484a3040c16683b90b46094463388cd152d094625f896301fb08c407e424f81ca168a103c2a702050546006815100910246788820701221084891424b954a27649668a84821b15744c3810d119905ee23d80a480e7175c05f838f0446546cb62898f28de05ec434887500de01cc8ee92030ade16b40478011012b02540cf9728802310941ea944900221f420cfc0bf0346067c27e42498b5a023c013807b0eba1dc48bb87b7057609ea120c459002d08be3028016836313c48f6886b112e3c7443487f710ea1ccc1c586ed275a068c62986bb232a029c3758617036208bc12083d4848f0f8c0594241817a0bea079c09d01e508fe0428c14846f150c15a41bd849606f20bac2d902e908d61998468840b01d432b41e58c1a14120bdd6c32da102260bd8088830b19643a780e5030902267028089040906e619e8476824301fc69e81b8813f497c90980a480870d3c0904035804a00d41608235046e027a01ac025175a08fc01a8fed1fe63fac7f785431b7a22ac3cd87f11dd500d6012823f175a00d40219129226e154401e817303c9010e012823f175a435401a88730f8622040218525225508fe7ac8f711f163e1c70c8f3c8477027c7c54235846a3fba11bc02505824354346909505aa425a04fc09f1eb108d61468fba845f0e3c05f83ce8117144c74b40218dee196c37b95210e8e1bd4364808b0826005498b8021290e418caab86f71a063a2c4ed8afb001a097416f408b8dee1244aab9063130e276c57d800d025e022a044c2210111080eab48202826b02cc36b4003800604d2030c00300c1085e8308d248033000c00c420f800628520a7c003029d071e00181c6841b000c27a4209800608ea05bc003016d08160018254840741841cb41eb800608320f1c0032299076e001884683ab000c23f41c58006099a0e0c0031cdd06f6830832a8377418434041a9800626ca0d0c00307b1066e0018e4a832f000c45441958006191a0b8c00302e1063e00187ce830f41846494185a0c231220bfd061189905ee001970882f3000caf7413da0c204f20b6c0031ef905ae00194da81bf000c06f416380060aaa0afc00308d9055e001890e82ab000c48d41538006244209fc003120104de0018916823f000c48a411d8006253a078c003124503be00188f881db000c4a040b5800624a2044c0031215021e874901b0a86030a03fc3ad15a2267456540638cb2148200fc38b003d017664f842b15d10096012803d8006021a012c199032200f402e8003108e00949e5825d0a66018c09f84b905a2000c0444063807a009412e853324264f2c04180590006211c0768199032205cc02e80631c561c7ca8a92c700ce0b4403f8e3723a2191203fc0252426000c7ab80ed18ce066402e8063026a03c2012c0ed0332018c25c80ed00063d5c012807119ae03bc02e806d00fe016c6338a9f1232036c11780b52212) (ReplayFast.packedGroup 6 0xa8c00e86050c1a0ec40ed81d505da28a418b403b8076005c01f800b08b201a400d80b30282016400b801b003a0504059800b08b201a401f80571a160eec24b805080af005c01f800b08b201a400d80b302820c6c193832503ca015c02cc491180d015e00583b103b6483c9b78a1a80a310bc603403f802e006c302860d003a00fc18d832703ca00ec13a8123043100fe005801708b201a400d80b30282007400a80130076453c4868321064636b4b0e84a9180d00ee153801302f900de1518a7d051100760a0801b0166484c0128c070036005c0058459002a17c42bf84af1945006e00a86d700360094151809e8037005436b82a700ce005c14482a30016116420b85f320ea3b447d982552cea41b42d380a303c229f200ac2a7002900661f58028802b57a400d8019002a004c25d849303be36d400e8cf51cba4abc3998a89029e52ac09b401babd2004c00a8037003219640098141045e590c00a809b001637c41e28493007d0066af4801b002a004c00c803786660d7400e8cc6803300640a082a300361d2c03180a480330a8c00d822f0e9600f401283b100324f1431592510899006601e81410016006c1148093096a00947ec865102e6004c00a82a305ae006420b85f3083254740bf88ff0b4e00ec2e4888f0fe9007602b8fe2803708bc00a82a3003600f41d884b503aa00dc028801d19fd01463a583b70c56059c0e5401d803600dc0ed803d003a1d2c117888703220eea01bc95700350076012801b80360504009930080371d2c117801500d200dc01e80a506c2006c25683dd19c217c400e812305d900de00a806902821d2c11780132a3a12d499a810b041e0f742f88037003a221c0c986a9088100660e9801902820054009805100b202940348c5b01662c1202cc0510976124400c9213028237c433d8c3f00d5014601b83332bd200540098fe300a2015e02b94770e6a2ae44bc884b01e1015e547896d040a04da028c3332bd2004c1178fe300322bf401b80150e964e841ab8089034201445478a8913ae299492a86fd0a2e2a3454591030cf2474a028c013066657a41ab8fe3002a51dc39a839d157229bc403884f25aa011625a8ac2806f0ccc0098cc68033004c00c804500a20ccc025835d1c62053ca3b8037198d01468d48141002a1d2c028865919d9014600981412bd208bcb218db5008a00540058c5b01360f1424986591be200fe23c86748033074c00c403b802a1a1c009834906960c2c95782a31659006600980192bd233d200cc4ad02821b6c00c803b066609340c1810b18b500ee1998013016636d40a1924c803319640098141198e444416b80150e961a1c2f9803103ba1ef43df91770ebe00fc1ae80190ac6164401d403f99da012485383e9211500660098141198e0d7400c803b9d3a053ca3b803792f201d4078401986ba004c0a08cc722220b5c00a86870be6017c293856b0ace15942b4801900d23e6c14b8f07208a0a2c13c4019802607141178cd91c6a0c540a786b30e6a154c1cf40158482002a009c1070017005401b89870016004c685803b006e05041998015002e18142498051010211540eb8019026a0a9c054803e80330a9c00b805100160054302808108aa004c249849103ae080468580c7007600dc0a08333003246fc26e828101ce00fe01f8dae80a3014401b8013018e342c00584931be600540a0809105ae1244153803b015212e42138369047e21cc18590190f7a45b4a0b90be80a3004c01d84b9194500ee25d8013006e00ec00a80c7130d00ee01d8037096e0a9c009869f002e0794354801500a2261c00cc6050102005424980190016032422a828901ae0de4981405180261a7c00b81e50c0a0204354801506c208340e384930032002c4868455063a0a240fc837901e900ee01d8048806f00dc25c8082806f0a9c0b882a300260ccc03d4013802a00ec009817b006e0204878847b002e078c05980511c3e10ec2f9854f1cf632b462d944322f60a744458e750a8246ba028c017002a00ec00980370102078c0b88051042e1152028c03b0026387c0bd40378076004c02484b902e1004e00a801304b201748524019802a002c37c8080802700544c38017002600540489663002a02a4213801901521244b318b090076124c6f9800b0be6499c43987bf0ebe00dc8d2910e806f002c248803b2cc6124c6f98019161202a49338037002a17cc21181fd220900de01d80370ad23c0a01bc8730f7e1d7c2f9823700be164c0ce8f08803300ec00b80150be6272400995072cc600642a380a90922124c1968df310e61ef43e287c122f61e144478037046e3824874941d1d1900de00a803b1392002c00b80130115006612d8e30802b00ec02c801900a2387c00c80150c16015a00cc077006e006403bc01500b200ec0528077238e03dc1538059152e339405980cb249901de02c80150076029470f86270bca1d2c3a987450c1a114c633820100fa0124aeb81712556280a00cc01500b211ec15386271a2a02a4005803b1b5e066c0548019255e02b44f1405980b20a8c00a85e5062a031403b804b051101de00a81410bca0164b2184450e9600ec15180770c5602cc06282892cc6301a03bc059054e4f4202cc01500b2005c22480770512580471781bf031901de00a8141054e01dc313822a80ef005c00a81410c4e))) (q (q (ReplayFast.packedGroup 6 0x12ac25b811900e21cdc10a8005066600845528e9f12de35d454d4021812200a2008c071002200b45288021095612e4ac3815312ce294c52b82bd14b1008600884b914aa00b45288011096e025405985c3004102ce008800514c502560168a51267e0042027c68903e100b6008804f005901be06085d50e7e08841c4880b100620243c8883b113246e4221960f00de15a42e085bd26ae165435a888303e2207433683d2809f054c529850b12ce12e4008c153012a010c038804f00221dac53085d714ba088cace8a52802302cc0088a628167013caf4874914c201c452e88dd11b6259ca75815d00e6293c0d591df14b5013e04a8a348023025451a8a5d044601c42eb87f300224e8446e88db00e6259a008c9d314ba088c03885d7017e0e3c27891b3015e4df4b74928310d221d42a080ab014e16f48ee87f711ba236c0cf92030ade00442b5804f12ce092425d84e2811f023c09487b0812b0a7c0be408fa3da21ac78e8223036204b492440338d76068c1c5803306260c440f9954e80671aec1c583c100661ffc18793ac80cb15bc027808f004e0252019c215068900b625b8a60804349e4106969100ca3a72009c0e500a1001600286f70cbe004c3eb8653220202ca009c6f70922004c25c8cbf0dee003c002865f095604340104013800a1bdc25c8495197e05c408840058dee194c32f84b903b20dac37b910103b2105c329865f09721b6c0028989007a012461c828720d241d4814802d0025001625c803d0dee003c019845722020764329865f0972147425580b70dee003c01984572202196c3a384372756080c00283fe816f03642ce40b3895612e48318cdd06d6339475140338066440421c4033806644044664033a0c6276caf2933b042208cc11c8971150e12dc255898b006e201c0198b6f1696142c07640379a66566401b403382b61e84459949b025e00cc57d91d714c102be2eb9470815b4234170904e814b0a2c02140a187064a8204fc7af0346074400f409b886e100401f4093843a0e7c40387a125524a72048c4e300e1002e00582528117002c128406180160182001c00b000501c600580708113002c05b40878016036a041c00b17010206005900a80f7002c13740798016174a03bc00b035d01ae0058e7680d3002c0e040678016063a032c00b23a1018e005826280bf002c753405d8016387202cc00b2c19015e005816a80a3002c2d140438016058a01fc00b02bd00ee0058102806f002c5bf403380162c0a00ec65b0e92080a00dd26d086d005e00580e502c5004e2d68012802b1bdcaf293c88027152c8d383c28017050400d80150026002c01d801708b20a9c15195e52352022400e807d28ca230c69a826d0a3212bc434883516d24b243f5936c803b002c15182a7002e116401d8013134600dc00e83b900aa006c8d495e5054e005400980331b69007600b803b00360054009800b08b20a9caf291a9011200fc036801d28ca09b428c819710de21d48b3880d237213fa00ec037003900fe00d91a9007600dc052803f0fb60f8c00d95e5054e004c6da403f807600dc05287db04be002c00d95e505460a9c22c8015002601f4a328197118632b4111826d0292050c28c8c9b1a6a21a40e791dd248a034a01dc037007600fc257803d29fe006c0b7801500260a9c70f95e52352362ca9c83e3137a381a01fc03b006e007401d8037007e121c05286a3048d00fe00a8013006e12fc00d959f0292059caa4800b130a00fc2bf896308b20b246978672807f02cc01d8013002a00dc25f801b2b3e010c00583e3192e484421684d92bca01fa01dc03b007e46a400d403f803600fc01e9549006e076c00582a3076e0b0c028920f0ce61c3c050805680a300fc151801b006e00f41db82c3004a002c9238436807f00dc00a8013007e01fc153807d00a205bca7f8e1f00ca12bc6c54051802a006c01b82a700fa004c02c805128d212fc0a4849102d1016601b80a512c60192028c013002a006c01b84bf02921244181403f806e002c01f857f002e02cc603842d0bfe014402bc013002a00dca7f80b3023217cc15382a301122d0c67a8057255e28e44eb813711be2384b6440579c7a2ae453f89e3148a0e2c2ee82b080a3004c01f80150232097c15382a301122d0c67a805115722a3c52292750fbe03c440495fc80a32e9c95789a0807f002c22c92ef014100de15382a3002a00dc1b48017001611641998013134500eeaf2801a806f00dc00d804b001600ec161803f078a0f1c14496011a5100fe0059247086500ee00d834f002a004c25f8f791c3e004c00a801b069e12fc0b780370016362c21c40378026006c1a6834f002a012c1518289097e1a140b791a901fe079469682090b6e07ea019c119029e51dc0da80f0803b01b402a83b9004a002c20b8439044e10dc01980d48037002c120801b0166005c01d8141003a0054009800b05120a9c1518ceb007e0ccc02880570d061a1418f83db006e587402c81870ab610da02cd3210565015e0b381e5066218c42db83790509014600a801314c22944af08a5c807f0a9c0098015003600ec67593a101120a8c05994ff007e2984528873b146a296452b876114b900fe01d801b002600541538ceb24764b1c9d08017003a00fc052809b264212440908be0807f004c00d803b002a005c1538ceb2476) (ReplayFast.packedGroup 6 0x25e401b88d911ae01bcaf4897f0102254c8d9809512d6020e14f815d0045020603f806f2bd225fc038807712f21cf4b089703053e004419983550f1e008c4b4896b0bae1aec9b284ad12e901fe0178077255e25e203bc4b700df01cc4b74045a3ee00ce01d8270801329bc078807115ae4e844f180bf0bae0044019876b0232002435c872b15950026335807115ae1cc407885d7071e00240f887df1182480c77e827328c601fa019c01114de01c456b873101e2085453f8ba503d200cc9b2804480c701bc03b405f80163d6202bc3c50ac1010600580b6807b00949628535056d00e6af3800b2d46009407e92c50ed6384c05b40378446087c0774023804601cc51e40238086055c51e876b12ca008601e80750091000e04084930aae003c02e802108f2008c02895e501ca017c00180430976015c0de906f09a632ea011c49300ba003c05b402180ba124c0079213016d006e04380288017002c249801b01ae124c46684930872125437b84d31565006e249800b0042146c28e84ab0046341c00d80f907fd008e0108023028a002c24993470109008e002800b096e124c0088127097212ac08783dd08ae11144c3897113b6037c039807116ca26fc5a894af1695008600284b709260044093933f004210e446684b9150e25c4041898b03d600dc4da84ab100e2d2c07687a1272d008624988cd092610e4116851f0e5a051499f84b7024e2a1c4b8898b043a00dc130880702b61e842558b4b272e03b200ac0730235002e24a86f7002a002c011802100ba0ccc249803d180e2c52010c05d096e01cc1b5933f005201e4010811a804700540058493092a00f401180390022004c3eb8131013500e601780150926125401e802300221bdc14480390082343a01cc4b7095601cc0bc400b8926005401e8023092a00e402e84d50752301c14486f7154a012491480291d1602141df8437103616e405187c724864bc400581ef1f3900e624a8015007a008c008808d00a2018cb818043013a02b401c8bee813b418c552809d2459023600a803d092a008c0088131011a02764c1970305710106603806300ba004c05d8218804747dc909920b004a00540118041243251ac0898c07046a260c39283368083484c9058025180e260c19b965f0571008e00a9213004a0104011808580923a2c0b84041802a0094905921323ee023437b9327050e0104087946b036e01247458171086e10e404280570d5a1a7c20084471626090a046c6f7245a0f8c5524023a42610e400a8041010a015c21b8405088e10048fb86f7264e14cc298852f050e482c012802322c2467c0468c1b0db202c4b6e408d8dee009418a80cd245a2a92042d213087210dc8fb86f7264e14c400a804100e62a94916808507460d9c14f8dc708ae0234087809d022902360a58faf290100562498101028a064c04680b3092a12e425d8147002a026e0088be10dee35ea00ac015154a48b43e98483034a026c07b40b3897601ca046c1910326004404680b3180e003c90580ac816702340c9818901b202cc039804301fe12f40b080d281671dac039408d811a02cc07fc05100c65474a6e40b38326062406c814501660a1c24a84b90976518c37b80f7937a021c86f40b38326051400889d901ee125405940f7805e4abc54f8005097a12cc0bc40b3823601c4af38aa501661dac08c863b1fa5036623a9366811b01c40c9814502e6004404681010206276408d8a3d008602fcaf38651154a02cc07f849501ee036207fc11b00e25b1407f4103811a064c143923b0086579c3b596f71855040625d8050811b0a7c04640ff89722a7a056c17501b20f9c07f8607015903fe2188fb705ba3eb207bd3bf1f3e47aa07ad2af005d02460a48010811f023c05b40738232024403940e9a4ce3012073d1a90021038606b84388137026c21c40b38e62170c27980b2817709f4021408fabe60312045c025001501de2ea8830805f00bc343807700e70144014402f80e2129c0458a95005e2a1c2e1857b029e00f401d8e92805f04dc253896d043604640388073005e1d3425883d7150a053c54487eb0a2900be54780730386105c038808b152a1cc4253896d11be238409b8a85083a3854946802f017a02ec8d4946d02560042039c071026e238446f84a712da01cc53b808b152a275c047857b151d023e0d1873109e2145c047408babd20462039c08b151a0464070807100e62a2409b80c1094e25b439e8e15150901ce09b84a712da086c08c807100e62a1c054857b151e47fc43788990d9a2a549e18a3b02c2308401d938680e7046403980e1896e2a3a039c07301c22a2a039c071026e105c253896d11be238424d960b00e621a44358a3b10ae3c740b0827d01ce0044af28a952352275c95a83f101b9039e13e811905ae039c4eb958f2dba1c3436881df0512045ca20920b23ee079a073c4a712da04649d395e915290386256811881bf085410980ee81231a1c04840db92de2a64092811a81b3357c1f78d9681af00fc232803a81ab196400840d3807e319a068c491092602da065c301229e0042064c2e50019031617f83bb0021030e1fe8010817300fc200803a816f26041848010816707b445188c7253d02568d9886b112e3c7443487f709e21aec28b93ad2492485c1058010805b57940084021838612e400884b72d22)) (q (ReplayFast.packedGroup 6 0x1c0088359069e0152001c41700060034009824d000240349fa82d70196003c32882570f8a20643de916d000e005c3b58043051607340248029006e23d480940178026001c0a180730236276410a80170fae08c41d38020802f01cc000824d201a005461c400d8032005c0068010802f000c0278497002d000e20b824d0512014c001805905ae0184139805100ca0a7c13e802f00e2004c11e800711ca04649d08a7902e62764024802927061b0c35f802b0a8e162435d91b52035000e001801100a6003620b800b00024efc0194003808200440068053049a0a240008003053e073413f836b037605cc29f855b03023d72001c011001a000c02980710666000400980230086175c01884971f4a151c9788007023604643e281732d461de409d8b2514ce0134335846a8063004412680010061014e039805300b30d74003405380e601060088001049a1aa4018c00b1219005e1268001002212440d6400d80260122000c0170922000412680410002002c00b80030062014c000801100260124014800d000e0bac0b9876b00e606048ea901d23ce430a029c0170922000412680590086073400880170006004c1268493001a2f9c02480291fa20bac80e89f523fa0fa493290c309ae014a02cc001009f004400580e880030b5c00b80030026093402782ef05e200c46f982570f8a1e6c3bc800702e60d74039800d00020122027c0170926005c1268a26806f01244628028802f00dc00b8011049a013c003800f03261c044fa404f849a017a01bc017009e01640034017802e0a7c03380371a96001c01b8017053e0ccc1ab80730972331a033c037002e0a7c02dc007069e0d7403980558666119c6634037809e002c01b404f809e016c00b8019053e18dc0178a670cb206e408c404f8586016c17b8013000e342409c80190c6e197c85d40198166001a00bc0670016019c0088019001e005c90380730c3d0066027804309420934328801900260124003861f02e6015200cc0670022013c00c86a900e5006600c861f240d0066009824d17b200640244067809e0196021806386b2001a02fc00f0081013e027800b009e0bdc02dc24d29ae001a02ac1812025013e12680b7001e010c3eb80070ed6579c039801a806f004c00880c9009241a401483eb178500ce12680368027016c00980330015004e0038199002612e420b80330022013c01d82e520dd004e02b80070332001c019806d00e64efc02a8ba300261f4a02bc4bb000d013e20b803b0b31012e01d8822806700cc01fc149000d00ce6858033006b12e40034033806a00cc20b8071000e00d421c803f009e012c66b876b00e64e8414f8aa5010e046c54f89d9015e008a025c1db000e0b5c036824d008605840258073002a4b7c02a404f800e022c14f803d807a4f1201ac00700da00d425d8073002a046c54f8cd72742088c010404baa3a023a01ec3590462478c387870d2ac2059c01e4037819e003200ac07300f9004e14f8038800f0054003803700e2007c00984b702321cdc039811b154a276447188e504360a7c0118089071e175c05f85a50fae561c54c84ab1536025c0ad8669002259740258a6702ee1e343ee841b07ca46e407592030d6e0192009c03702da007c00a80070042004c039402180e22a7c08d8aa513b2238c47291b3012a020c53c4013806e008400a803702da007c0038071016a03c409f8095023e0a7c0118013131e01a402780770e9e478c0fa93450cb2015c0c2404f86660d6caa88010803f077c0a6800a802b007c25b8015009e007c08c8037005e142c00391a9095605e2027c071006e0464017850b000e013c1258a96809f046401b802f0a16276401b8119005e142c0038aa5003e046401b802f00e255cc40388b30a160d1c39f804f2a8e12ac54d404f80e200dc017821d003e046428595731016200402f85c10b7a2394471841710761e441a3873f071217d40278a9d2866024c0e480db1532038c0539306809f201444b880307121ae4027870680bf00bc03382db2615007e01b802f01ea03c400f83050231007e003803700be01d407a8ad7005e278c95e880b0f5e03c410e801f0022395c09793a71596018c53f8151076a027a031c6871012226440387a111d223ac078807111224a945618ab91b06018a00fc0f515ae00bc4f192bd1006477440587af11d203c410e807100fe29bc0ac801f00d6518c6c68acb246e1404b738f0525ea02ac09480bd01820afa00fcad7257a202c078841700e22e9453f9383003e09cc05f80c10046026455c850118822cbc87880b9159501fe07a8ad7005e278c95e880323ba03c420b821d00e219ec1a8807f19d22e9453f82ad03464e0c8d180a104e602fc060802301322ae407d80dc80ff01ac16196bf03fe0dfa03ac071005e00dc39f807f032a024c03a8cc680ff00dc017834101cd017e01792af00bd01ae139827d2406008a02fc037005e0874003807100d62ab456b80a904ed001eaf2800700be57a41b5405f800e00dc008802f06820014831807f13c604bc02f407f806e0044003802f0682418c038807f025e089409f407f800e00dc008802f0682017a003c435006e001400389e300ef0044097800b0019001e21a80710e7a004400280372bd201cc06195692642001c49894f713b101be14f8022806f01fc03880ef00ee) (q (ReplayFast.packedGroup 4 0x1440018007000a00b400384b900ae01cc00080250006001c6848db48013000c003801900ae014400a8005abce1f5c00d4001800e12ec02880730972000c006800100de4e84af380230042046c111800880030014000400d8122000c05b80d50006031405b84b9001e01bc11891e30e1e0a24006849103160044197801d002610e400f8436801b08c48f180b7018a18a44b0800d2d460dec068816522a6011c00b400f800602dc00784b9002a000603d800080070174001400985ae0022011c2d7051600e2008c28b007a004200fc28b01e50076145836e802f04f4008400da71e0042000c0011f81002e76880271da240a4014907519ca41a4a5d85410fa90016084802e8007000c006801f00e5000e003800305ae003400583530906005c06380050dee00740708044802f003400b801f86be001a00bc0070972006a005c01f000e000400b800d06be0d4c00182d7001600d403887cd2d061bdc36593fb249e091403c8a9d09ca3f3200bc00d06be00d45528071000200a47e6824509e201e2009c00100763f2a006c007066612ec25c807b0051000e008806300b60042000c00700260b5c00680030002093400584b90095004e008803f001a000412680c4801b001c0c98007002600441ae80730019004e0038003000212e401d9262801b) (ReplayFast.packedGroup 1 0xc00082870012001c02b805100e6003400295ab00e601440128049014a002a006c05700e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31954 : (runProg 6 (evenMask 217) (s31954,get4 s31954 0) p31954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h40 h70 h84 h86 h88 h94 h100 h106 h108 h110 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s31954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z7289 u110 110),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z5147,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1899,(R Z6034 u70 70),Z1899,Z1899⟩,⟨Z2891,(R (R Z6724 u40 40) u70 70),Z2891,Z2891⟩⟩,⟨⟨(R Z188 u84 84),Z3774,(R Z7650 u118 118),(R Z188 u84 84)⟩,⟨(R u86 Z1057 86),(R (R Z5255 u20 20) u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2115 106),(R Z6163 u118 118),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3061 127),(R Z6854 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4751 u20 20) u84 84),Z7767,(R u1 Z408 1)⟩,⟨(R Z1336 u94 94),Z5555,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6406 u30 30) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3237 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4955,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1495 u94 94),Z5815,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2635 113),Z6558,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,(R Z7148 u110 110),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7373 u110 110),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z5182,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1933,(R Z6072 u70 70),Z1933,Z1933⟩,⟨(R u49 Z2932 49),Z6752,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,(R Z7676 u118 118),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5274 u20 20) u84 84) u100 100),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2212 u44 44),Z6202,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3108,(R Z6883 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4779 u20 20) u84 84),(R Z7814 u110 110),(R u65 Z450 65)⟩,⟨Z1375,Z5683,Z1375,Z1375⟩,⟨(R u49 Z2509 49),(R (R Z6450 u30 30) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),(R (R Z7023 u70 70) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z620 15),Z5006,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5867,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6598,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3434,(R Z7184 u110 110),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3699,(R Z7454 u40 40),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5214 u20 20) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),Z6104,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2989 u42 42),Z6790,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,(R (R Z7702 u30 30) u94 94),(R u15 Z309 15)⟩,⟨Z1260,(R (R Z5298 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2295,Z6236,Z2295,Z2295⟩,⟨(R u63 Z3138 63),(R Z6914 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4870,Z7841,(R u106 Z492 106)⟩,⟨Z1406,Z5747,Z1406,Z1406⟩,⟨(R u49 Z2542 49),(R (R Z6494 u30 30) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),(R Z7049 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z669,Z5044,Z669,Z669⟩,⟨(R Z1736 u42 42),Z5960,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2764,(R (R Z6638 u40 40) u110 110),Z2764,Z2764⟩,⟨Z3491,Z7235,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,Z7596,(R u65 Z126 65)⟩,⟨Z937,(R (R Z5233 u20 20) u84 84),Z937,Z937⟩,⟨Z2070,Z6136,Z2070,Z2070⟩,⟨(R u106 Z3011 106),(R (R (R Z6832 u30 30) u40 40) u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z353,(R (R Z4211 u20 20) u84 84),(R (R (R (R Z7728 u30 30) u94 94) u110 110) u118 118),Z353⟩,⟨Z1297,Z5455,Z1297,Z1297⟩,⟨Z2350,Z6300,Z2350,Z2350⟩,⟨Z3188,(R (R Z6980 u70 70) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z531 15),Z4919,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1441 u84 84),(R Z5784 u100 100),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R Z2593 u118 118),(R (R Z6522 u30 30) u94 94),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3321,(R (R Z7118 u30 30) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),(R (R Z5068 u20 20) u84 84),(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨(R Z1815 u100 100),Z5996,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),(R Z6690 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3542,Z7262,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R (R Z7296 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R Z5155 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1906,(R Z6050 u70 70),Z1906,Z1906⟩,⟨(R u88 Z2903 88),(R Z6730 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3800,Z7657,(R (R Z193 u84 84) u100 100)⟩,⟨(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R Z5260 u20 20) u84 84),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6174,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3073,Z6860,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z420 1),Z4763,(R Z7779 u40 40),(R u1 Z420 1)⟩,⟨(R Z1340 u94 94),Z5583,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6414,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3242 63),(R Z7008 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4969 u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5825,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6566,Z2652,Z2652⟩,⟨Z3382,(R (R Z7154 u40 40) u110 110),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R (R Z7423 u30 30) u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z5186,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1943,(R Z6079 u70 70),Z1943,Z1943⟩,⟨(R u113 Z2947 113),Z6756,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z256,Z3847,Z7686,Z256⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5279 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2241,Z6210,Z2241,Z2241⟩,⟨(R u108 Z3113 108),(R Z6893 u70 70),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z460,(R (R Z4783 u20 20) u84 84),(R Z7820 u40 40),Z460⟩,⟨Z1388,(R Z5715 u100 100),Z1388,Z1388⟩,⟨(R u49 Z2515 49),Z6460,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3262 127),(R (R (R Z7032 u70 70) u110 110) u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z5017 u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5872,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),(R Z6614 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3452,(R (R Z7216 u30 30) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3706,(R (R Z7484 u110 110) u118 118),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5220 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2007,Z6112,Z2007,Z2007⟩,⟨Z2995,(R (R Z6818 u30 30) u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z318 15),Z3880,(R (R (R Z7710 u30 30) u94 94) u118 118),(R u15 Z318 15)⟩,⟨Z1268,(R (R Z5302 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2304,Z6256,Z2304,Z2304⟩,⟨(R u127 Z3152 127),(R (R Z6925 u40 40) u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4893,(R (R Z7851 u110 110) u118 118),(R u106 Z501 106)⟩,⟨(R Z1418 u20 20),(R Z5753 u100 100),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2546 49),(R (R Z6500 u30 30) u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),(R Z7064 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z682,Z5050,Z682,Z682⟩,⟨(R Z1761 u100 100),Z5972,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2776 u22 22),(R Z6650 u40 40),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3498,(R (R Z7240 u30 30) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R (R Z7633 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R Z964 u84 84),(R (R Z5238 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2078 u100 100),(R Z6142 u40 40),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u63 Z3024 63),(R (R (R Z6837 u30 30) u94 94) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4237 u20 20) u84 84),(R (R (R Z7732 u30 30) u94 94) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,Z5477,Z1304,Z1304⟩,⟨Z2357,(R (R Z6308 u30 30) u94 94),Z2357,Z2357⟩,⟨(R Z3199 u30 30),(R (R (R Z6984 u30 30) u70 70) u94 94),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4924 u20 20) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1445 u84 84),Z5792,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2597 49),(R (R Z6530 u30 30) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,(R (R Z7122 u30 30) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5072 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1828,Z6007,Z1828,Z1828⟩,⟨(R u127 Z2847 127),(R Z6700 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3559,(R Z7270 u118 118),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R Z7339 u110 110),(R u1 Z18 1)⟩,⟨Z758,Z5161,Z758,Z758⟩,⟨Z1920,(R (R (R Z6058 u30 30) u70 70) u94 94),Z1920,Z1920⟩,⟨Z2912,(R (R Z6737 u30 30) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z201 1),Z3814,Z7664,(R u1 Z201 1)⟩,⟨Z1148,(R (R Z5265 u20 20) u84 84),Z1148,Z1148⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6186,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3094 u44 44),(R Z6866 u40 40),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4770 u20 20) u84 84),(R Z7794 u118 118),(R u1 Z426 1)⟩,⟨Z1345,Z5604,Z1345,Z1345⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6422 u40 40),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3250 127),(R Z7013 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4978,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5832,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2669 u20 20),Z6579,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3397,(R Z7159 u110 110),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R (R Z7434 u30 30) u94 94),(R u1 Z41 1)⟩,⟨(R u79 Z790 79),Z5191,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R Z1972 u70 70) u110 110),(R (R Z6087 u70 70) u110 110),(R (R Z1972 u70 70) u110 110),(R (R Z1972 u70 70) u110 110)⟩,⟨(R u113 Z2956 113),(R Z6762 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3858,(R (R (R Z7690 u30 30) u40 40) u94 94),(R Z270 u22 22)⟩,⟨Z1239,(R (R Z5283 u20 20) u84 84),Z1239,Z1239⟩,⟨(R u108 Z2274 108),(R Z6219 u110 110),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3119,(R (R Z6899 u70 70) u118 118),Z3119,Z3119⟩⟩,⟨⟨Z473,Z4855,(R (R (R Z7828 u40 40) u110 110) u118 118),Z473⟩,⟨Z1393,Z5720,Z1393,Z1393⟩,⟨(R u113 Z2526 113),(R Z6468 u40 40),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),Z5025,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5915,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6622 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3458,Z7224,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R Z7571 u40 40),(R u1 Z92 1)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z5224 u20 20) u84 84),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z2027,(R (R Z6125 u30 30) u94 94),Z2027,Z2027⟩,⟨Z3002,(R Z6822 u40 40),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z331 79),Z3884,(R (R (R Z7715 u30 30) u40 40) u94 94),(R u79 Z331 79)⟩,⟨Z1285,(R (R Z5306 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2338,Z6271,Z2338,Z2338⟩,⟨(R u127 Z3163 127),(R (R (R Z6971 u30 30) u70 70) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z506,Z4900,Z506,Z506⟩,⟨Z1424,(R Z5759 u100 100),Z1424,Z1424⟩,⟨(R u49 Z2550 49),(R (R (R Z6507 u30 30) u40 40) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),Z7097,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z5058 u20 20) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1788,Z5984,Z1788,Z1788⟩,⟨(R u63 Z2808 63),(R Z6660 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3505,(R (R (R Z7246 u30 30) u94 94) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z150,Z3762,(R (R (R Z7639 u30 30) u94 94) u110 110),Z150⟩,⟨Z969,(R (R Z5244 u20 20) u84 84),Z969,Z969⟩,⟨Z2083,Z6147,Z2083,Z2083⟩,⟨(R u63 Z3036 63),(R Z6841 u40 40),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4245 u20 20) u84 84),Z7740,(R u88 Z385 88)⟩,⟨Z1318,Z5519,Z1318,Z1318⟩,⟨Z2364,Z6316,Z2364,Z2364⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R (R Z6989 u30 30) u70 70) u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z562,(R (R Z4928 u20 20) u84 84),Z562,Z562⟩,⟨Z1465,Z5806,Z1465,Z1465⟩,⟨(R u49 Z2610 49),Z6536,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3351,(R (R Z7127 u30 30) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z739 15),Z5111,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,Z6018,Z1871,Z1871⟩,⟨Z2855,(R Z6712 u118 118),Z2855,Z2855⟩,⟨Z3578,(R (R Z7276 u40 40) u118 118),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R (R (R Z7349 u30 30) u94 94) u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),Z5171,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1929,(R Z6064 u70 70),Z1929,Z1929⟩,⟨(R u49 Z2926 49),Z6745,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R Z7670 u40 40),(R u1 Z213 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z5269 u20 20) u84 84) u100 100),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6194,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3099,(R (R Z6879 u110 110) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4774 u20 20) u84 84) u100 100),(R Z7806 u118 118),(R u65 Z441 65)⟩,⟨Z1366,Z5621,Z1366,Z1366⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6442 u118 118),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R (R (R Z7018 u40 40) u70 70) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4989,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1606,Z5856,Z1606,Z1606⟩,⟨Z2684,Z6590,Z2684,Z2684⟩,⟨Z3417,(R Z7170 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R (R Z7441 u30 30) u94 94),(R u1 Z45 1)⟩,⟨(R u79 Z794 79),(R (R Z5210 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R Z6096 u70 70) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118),(R (R (R Z1976 u70 70) u110 110) u118 118)⟩,⟨Z2966,(R (R Z6782 u30 30) u94 94),Z2966,Z2966⟩⟩,⟨⟨Z300,Z3863,(R (R Z7696 u30 30) u94 94),Z300⟩,⟨Z1251,(R (R Z5288 u20 20) u84 84),Z1251,Z1251⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6227 u118 118),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3127 63),(R Z6909 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4863 u100 100),(R (R Z7832 u40 40) u118 118),(R Z484 u42 42)⟩,⟨Z1398,Z5728,Z1398,Z1398⟩,⟨(R u113 Z2533 113),(R Z6480 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),Z7043,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z657 79),Z5031,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,(R Z5954 u70 70),Z1712,Z1712⟩,⟨(R u113 Z2745 113),Z6628,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3465,Z7230,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R (R (R Z7584 u30 30) u94 94) u110 110),(R u65 Z115 65)⟩,⟨(R u86 Z907 86),(R (R Z5229 u20 20) u84 84),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z2059,Z6130,Z2059,Z2059⟩,⟨(R u106 Z3007 106),Z6828,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4055 u20 20) u84 84),(R (R Z7720 u30 30) u94 94),(R u79 Z343 79)⟩,⟨Z1290,(R (R Z5310 u20 20) u84 84),Z1290,Z1290⟩,⟨(R Z2343 u110 110),(R Z6285 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3175,(R (R Z6975 u40 40) u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),(R Z4911 u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1432,(R Z5764 u100 100),Z1432,Z1432⟩,⟨(R u113 Z2571 113),(R (R (R Z6517 u30 30) u94 94) u110 110),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3317,(R (R Z7107 u30 30) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R (R Z5063 u20 20) u84 84) u100 100),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1809,(R (R Z5988 u30 30) u94 94),Z1809,Z1809⟩,⟨(R u63 Z2820 63),(R Z6667 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3524,Z7254,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3767,Z7643,(R Z164 u20 20)⟩,⟨(R Z1046 u22 22),(R (R (R Z5248 u20 20) u84 84) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2107 u42 42),(R Z6156 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3050 127),Z6847,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4734 u20 20) u84 84),(R (R Z7752 u40 40) u118 118),(R u88 Z398 88)⟩,⟨Z1328,Z5540,Z1328,Z1328⟩,⟨(R Z2373 u42 42),Z6338,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u118 118),(R Z6993 u70 70),(R (R (R Z3229 u94 94) u110 110) u118 118),(R (R (R Z3229 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z576,(R (R Z4933 u20 20) u84 84),Z576,Z576⟩,⟨Z1491,Z5811,Z1491,Z1491⟩,⟨(R u113 Z2624 113),(R Z6544 u40 40),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,Z7136,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z744 79),Z5124,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1892,Z6028,Z1892,Z1892⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6720 u30 30) u70 70) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3591,(R Z7281 u118 118),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R Z7290 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),(R Z5148 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1900,(R Z6035 u70 70),Z1900,Z1900⟩,⟨(R u88 Z2892 88),(R (R Z6727 u70 70) u110 110),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3793,Z7651,(R (R Z190 u84 84) u100 100)⟩,⟨(R u86 Z1058 86),(R (R Z5256 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2116 106),(R Z6164 u118 118),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3062 127),Z6855,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4757,(R Z7768 u118 118),(R u1 Z411 1)⟩,⟨(R Z1337 u94 94),Z5556,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6408 u30 30) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7005 u70 70) u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4962,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1496 u94 94),Z5816,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2636 113),(R Z6562 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,Z7149,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R (R Z7379 u40 40) u110 110),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z5183,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1934,(R (R Z6074 u40 40) u70 70),Z1934,Z1934⟩,⟨(R u113 Z2940 113),(R (R Z6753 u30 30) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R Z7682 u110 110),(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5275 u20 20) u84 84) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2214 u44 44),Z6204,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3109 108),(R Z6884 u70 70),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4780 u20 20) u84 84),(R Z7815 u118 118),(R u65 Z452 65)⟩,⟨Z1376,Z5703,Z1376,Z1376⟩,⟨(R u49 Z2510 49),(R (R Z6452 u30 30) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),(R Z7024 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5008,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1649 88),Z5869,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6600,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3437,(R Z7186 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3701,Z7458,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5217 u20 20) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),Z6107,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2990 u42 42),Z6806,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z314 15),Z3874,(R (R Z7704 u30 30) u94 94),(R u15 Z314 15)⟩,⟨Z1262,(R (R Z5299 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2300,Z6244,Z2300,Z2300⟩,⟨(R u63 Z3139 63),(R (R Z6915 u70 70) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z497,Z4872,(R Z7842 u118 118),Z497⟩,⟨Z1407,Z5749,Z1407,Z1407⟩,⟨(R u49 Z2543 49),(R (R Z6495 u30 30) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),Z7050,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z671,Z5046,Z671,Z671⟩,⟨(R Z1737 u42 42),Z5962,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2767,(R (R Z6639 u40 40) u110 110),Z2767,Z2767⟩,⟨Z3493,(R Z7236 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,Z7604,(R u65 Z127 65)⟩,⟨(R Z940 u20 20),(R (R Z5234 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2071,Z6138,Z2071,Z2071⟩,⟨Z3013,(R (R Z6833 u30 30) u94 94),Z3013,Z3013⟩⟩,⟨⟨Z354,(R (R (R Z4213 u20 20) u84 84) u100 100),(R (R (R Z7729 u30 30) u94 94) u110 110),Z354⟩,⟨Z1298,Z5460,Z1298,Z1298⟩,⟨Z2351,Z6302,Z2351,Z2351⟩,⟨Z3189,(R Z6981 u70 70),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z539 79),Z4920,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1442 u84 84),(R Z5785 u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2594,(R (R Z6524 u30 30) u94 94),Z2594,Z2594⟩,⟨Z3323,(R (R Z7119 u30 30) u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5069 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,Z5998,Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R (R Z6694 u110 110) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3553,Z7264,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R (R Z7321 u30 30) u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R Z5156 u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R Z6052 u70 70),Z1911,Z1911⟩,⟨(R u88 Z2904 88),Z6731,(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨Z194,Z3810,(R Z7658 u118 118),Z194⟩,⟨Z1129,(R (R Z5262 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6176,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3082,(R Z6861 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z421 1),Z4764,(R (R Z7780 u40 40) u118 118),(R u1 Z421 1)⟩,⟨Z1341,Z5589,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6416,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7009 u40 40) u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4970,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5827,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2655,Z6568,Z2655,Z2655⟩,⟨Z3392,(R Z7155 u40 40),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,Z7426,(R u1 Z38 1)⟩,⟨(R u79 Z787 79),Z5187,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1944,(R Z6080 u70 70),Z1944,Z1944⟩,⟨(R u113 Z2952 113),(R Z6757 u40 40),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z258,Z3848,(R Z7687 u118 118),Z258⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5280 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6211,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3114 108),(R (R Z6894 u40 40) u70 70),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z462,(R Z4803 u100 100),(R (R Z7821 u40 40) u118 118),Z462⟩,⟨Z1389,(R Z5716 u100 100),Z1389,Z1389⟩,⟨(R u49 Z2518 49),Z6462,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R (R Z7033 u70 70) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5019 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5874,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6615 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3454,Z7217,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R (R Z7567 u30 30) u94 94),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5221 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2009,Z6118,Z2009,Z2009⟩,⟨(R u106 Z2997 106),Z6819,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R (R Z7711 u30 30) u94 94),(R u15 Z320 15)⟩,⟨Z1273,(R (R Z5303 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2318,Z6260,Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R (R Z6928 u70 70) u110 110),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4894,(R Z7852 u118 118),(R u106 Z503 106)⟩,⟨(R Z1420 u20 20),(R Z5755 u100 100),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2547 49),(R (R Z6504 u30 30) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),(R (R Z7071 u30 30) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z684,Z5051,Z684,Z684⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨(R Z2777 u22 22),(R Z6652 u40 40),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3500,(R (R (R Z7241 u30 30) u40 40) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R (R Z7634 u30 30) u94 94),Z139⟩,⟨(R Z965 u84 84),(R (R Z5239 u20 20) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2079 u100 100),(R Z6143 u40 40),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u63 Z3025 63),(R (R Z6838 u30 30) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4239 u20 20) u84 84),(R Z7734 u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1308,Z5504,Z1308,Z1308⟩,⟨Z2358,Z6310,Z2358,Z2358⟩,⟨(R Z3200 u30 30),(R (R (R (R Z6985 u30 30) u40 40) u70 70) u94 94),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4925 u20 20) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1446 u84 84),Z5802,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2598 49),(R (R Z6531 u30 30) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,(R (R (R Z7124 u30 30) u94 94) u110 110),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z732 15),Z5094,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨(R u127 Z2849 127),(R Z6702 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3560,(R Z7272 u40 40),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R (R Z7343 u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z5163,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1922,(R (R (R Z6059 u30 30) u70 70) u94 94),Z1922,Z1922⟩,⟨(R u49 Z2917 49),Z6738,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3816,(R Z7665 u118 118),(R u1 Z206 1)⟩,⟨(R Z1153 u24 24),(R (R Z5266 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6188,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3095 u44 44),(R (R Z6867 u40 40) u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4771 u20 20) u84 84),Z7795,(R u65 Z434 65)⟩,⟨Z1351,Z5606,Z1351,Z1351⟩,⟨(R (R Z2476 u40 40) u44 44),Z6426,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4980,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5833,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u20 20),Z6580,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3399,Z7160,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R (R Z7435 u30 30) u94 94),(R u1 Z42 1)⟩,⟨(R u79 Z791 79),Z5192,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1973 u70 70) u118 118),(R Z6090 u70 70),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R u113 Z2958 113),Z6763,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3860,(R (R (R Z7693 u30 30) u94 94) u110 110),(R Z271 u22 22)⟩,⟨Z1242,(R (R Z5284 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u108 Z2275 108),(R Z6220 u110 110),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3124,(R Z6905 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R Z481 u42 42),(R Z4859 u100 100),(R (R Z7829 u40 40) u110 110),(R Z481 u42 42)⟩,⟨Z1394,Z5722,Z1394,Z1394⟩,⟨(R u113 Z2527 113),Z6470,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),Z7040,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5027,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5922,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6623 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,(R (R Z7227 u30 30) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,Z7575,(R u1 Z100 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z5225 u20 20) u84 84) u100 100),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2028,(R (R Z6126 u30 30) u94 94),Z2028,Z2028⟩,⟨(R u106 Z3003 106),(R Z6825 u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z335 79),Z3885,(R (R (R (R Z7716 u30 30) u40 40) u94 94) u118 118),(R u79 Z335 79)⟩,⟨Z1286,(R (R Z5307 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2339,Z6272,Z2339,Z2339⟩,⟨(R u127 Z3164 127),(R Z6972 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,(R (R Z4904 u20 20) u84 84),Z512,Z512⟩,⟨Z1426,(R Z5760 u100 100),Z1426,Z1426⟩,⟨(R u49 Z2551 49),(R (R (R Z6508 u30 30) u40 40) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),Z7098,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5059 u20 20) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1789,(R (R Z5985 u30 30) u94 94),Z1789,Z1789⟩,⟨(R u63 Z2811 63),Z6662,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3506,(R (R Z7247 u30 30) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z152,Z3763,(R (R Z7640 u30 30) u94 94),Z152⟩,⟨Z1023,(R (R Z5245 u20 20) u84 84),Z1023,Z1023⟩,⟨Z2099,Z6148,Z2099,Z2099⟩,⟨(R u63 Z3037 63),(R Z6844 u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z386,(R (R Z4247 u20 20) u84 84),(R Z7741 u40 40),Z386⟩,⟨Z1322,Z5520,Z1322,Z1322⟩,⟨Z2368,(R Z6322 u40 40),Z2368,Z2368⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R (R (R Z6990 u30 30) u70 70) u94 94) u118 118),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z565,(R (R Z4929 u20 20) u84 84),Z565,Z565⟩,⟨(R Z1470 u30 30),Z5807,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2621 113),Z6540,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,Z7128,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),Z5114,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1873,(R Z6022 u118 118),Z1873,Z1873⟩,⟨Z2859,(R Z6713 u70 70),Z2859,Z2859⟩,⟨Z3579,(R Z7277 u40 40),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R (R (R Z7351 u30 30) u94 94) u118 118),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),Z5178,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1930,(R Z6068 u70 70),Z1930,Z1930⟩,⟨(R u49 Z2927 49),(R Z6746 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R (R Z7671 u40 40) u118 118),(R u65 Z232 65)⟩,⟨Z1167,(R (R (R Z5271 u20 20) u84 84) u100 100),Z1167,Z1167⟩,⟨Z2189,Z6196,Z2189,Z2189⟩,⟨(R u108 Z3100 108),(R Z6880 u110 110),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4775 u20 20) u84 84),Z7807,(R u65 Z446 65)⟩,⟨Z1369,Z5639,Z1369,Z1369⟩,⟨(R u108 Z2497 108),(R Z6444 u118 118),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3255 127),(R (R Z7019 u40 40) u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z612,(R Z5002 u100 100),Z612,Z612⟩,⟨(R (R Z1627 u24 24) u30 30),Z5863,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2694 u100 100),(R Z6594 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3418,Z7171,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,Z7444,(R u65 Z63 65)⟩,⟨Z810,(R (R Z5211 u20 20) u84 84),Z810,Z810⟩,⟨Z1977,(R Z6098 u70 70),Z1977,Z1977⟩,⟨Z2978,Z6783,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z302 15),Z3864,(R (R Z7697 u30 30) u94 94),(R u15 Z302 15)⟩,⟨Z1254,(R (R Z5289 u20 20) u84 84),Z1254,Z1254⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6228 u118 118),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3128 63),(R (R Z6910 u40 40) u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4864 u100 100),(R Z7837 u110 110),(R Z485 u42 42)⟩,⟨Z1400,Z5731,Z1400,Z1400⟩,⟨(R u113 Z2534 113),(R Z6486 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),Z7044,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z658 79),Z5032,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1733 u42 42),(R Z5956 u70 70),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2750 u118 118),(R Z6631 u40 40),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3467,(R Z7231 u40 40),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R (R Z7585 u30 30) u94 94),(R u65 Z116 65)⟩,⟨(R u86 Z908 86),(R (R Z5230 u20 20) u84 84),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z2060,Z6132,Z2060,Z2060⟩,⟨(R u106 Z3008 106),(R (R Z6829 u30 30) u94 94),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4197 u20 20) u84 84),(R (R (R Z7721 u30 30) u94 94) u118 118),(R u79 Z344 79)⟩,⟨Z1291,(R (R Z5311 u20 20) u84 84),Z1291,Z1291⟩,⟨(R Z2344 u110 110),(R Z6288 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3177,(R Z6976 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),Z4916,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1433,(R Z5779 u100 100),Z1433,Z1433⟩,⟨(R u113 Z2575 113),(R (R (R Z6518 u30 30) u94 94) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,(R Z7111 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z5064 u20 20) u84 84),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1812 u100 100),Z5990,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2824 63),(R Z6668 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3536,(R Z7255 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3769,Z7644,(R Z165 u20 20)⟩,⟨(R Z1048 u22 22),(R (R Z5250 u20 20) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2108 u42 42),Z6158,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3051 127),Z6848,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z399 88),Z4740,(R Z7753 u40 40),(R u88 Z399 88)⟩,⟨Z1329,(R Z5542 u100 100),Z1329,Z1329⟩,⟨(R Z2374 u42 42),Z6346,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3233 63),(R (R Z6994 u40 40) u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z579,(R (R Z4934 u20 20) u84 84),Z579,Z579⟩,⟨Z1492,Z5812,Z1492,Z1492⟩,⟨(R u113 Z2632 113),Z6548,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,Z7142,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z745 79),(R Z5138 u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1893,(R Z6030 u70 70),Z1893,Z1893⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6721 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3593,Z7282,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z7291,(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z5152 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1901,(R Z6036 u70 70),Z1901,Z1901⟩,⟨(R u88 Z2895 88),(R Z6728 u70 70),(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3794,(R Z7653 u40 40),(R (R Z191 u84 84) u100 100)⟩,⟨Z1075,(R (R (R Z5258 u20 20) u84 84) u100 100),Z1075,Z1075⟩,⟨Z2135,Z6168,Z2135,Z2135⟩,⟨(R u127 Z3063 127),Z6857,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4758 u100 100),(R Z7772 u110 110),(R u1 Z414 1)⟩,⟨Z1338,Z5558,Z1338,Z1338⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6410,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7006 u70 70),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4966,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1497 u94 94),Z5823,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2645,(R Z6563 u118 118),Z2645,Z2645⟩,⟨Z3378,(R Z7150 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R Z7380 u40 40),Z35⟩,⟨(R u15 Z768 15),Z5184,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1941,(R (R Z6075 u40 40) u70 70),Z1941,Z1941⟩,⟨(R u113 Z2943 113),Z6754,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3832,(R (R Z7683 u110 110) u118 118),(R Z244 u70 70)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z5276 u20 20) u84 84) u100 100),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 Z2217 108),(R Z6206 u40 40),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3111 108),(R (R (R Z6890 u30 30) u70 70) u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z455,(R (R Z4781 u20 20) u84 84),(R Z7817 u118 118),Z455⟩,⟨Z1381,(R Z5708 u100 100),Z1381,Z1381⟩,⟨(R u49 Z2511 49),Z6456,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5009,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1650 88),Z5870,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6607,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3445,(R Z7195 u40 40),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,(R Z7459 u118 118),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5218 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2004,Z6108,Z2004,Z2004⟩,⟨(R Z2991 u42 42),(R (R Z6807 u30 30) u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z315 15),Z3875,(R (R (R Z7708 u30 30) u94 94) u110 110),(R u15 Z315 15)⟩,⟨Z1264,(R (R Z5300 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2302,(R (R Z6250 u30 30) u94 94),Z2302,Z2302⟩,⟨(R u63 Z3140 63),(R Z6916 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4877,(R (R Z7849 u110 110) u118 118),(R u106 Z498 106)⟩,⟨Z1410,Z5751,Z1410,Z1410⟩,⟨(R u49 Z2544 49),(R (R Z6496 u30 30) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),(R Z7051 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z676,Z5047,Z676,Z676⟩,⟨(R u106 Z1755 106),Z5964,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2774,(R (R Z6640 u40 40) u110 110),Z2774,Z2774⟩,⟨Z3495,Z7237,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3749,(R Z7617 u40 40),(R u65 Z128 65)⟩,⟨(R Z941 u20 20),(R (R Z5236 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2072,Z6139,Z2072,Z2072⟩,⟨Z3018,(R (R (R Z6835 u30 30) u94 94) u110 110),Z3018,Z3018⟩⟩,⟨⟨Z364,(R (R (R Z4215 u20 20) u84 84) u100 100),(R (R (R Z7730 u30 30) u94 94) u118 118),Z364⟩,⟨Z1302,Z5463,Z1302,Z1302⟩,⟨Z2352,Z6304,Z2352,Z2352⟩,⟨Z3191,(R (R (R Z6982 u30 30) u70 70) u94 94),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4922 u20 20) u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1443,(R Z5788 u100 100),Z1443,Z1443⟩,⟨(R u49 Z2595 49),(R (R (R Z6526 u30 30) u94 94) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R (R Z7120 u30 30) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5070 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1821,Z6000,Z1821,Z1821⟩,⟨(R u127 Z2840 127),(R (R Z6695 u110 110) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3555,Z7266,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R (R Z7332 u30 30) u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),Z5157,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1918,(R Z6054 u70 70),Z1918,Z1918⟩,⟨(R u88 Z2905 88),Z6735,(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,Z7659,(R u1 Z195 1)⟩,⟨Z1141,(R (R Z5263 u20 20) u84 84),Z1141,Z1141⟩,⟨(R u106 Z2170 106),Z6182,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3086,Z6862,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z423 1),Z4767,(R Z7791 u110 110),(R u1 Z423 1)⟩,⟨Z1343,Z5599,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6418,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7010 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4975,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5828,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,Z6572,Z2664,Z2664⟩,⟨Z3394,(R (R Z7156 u40 40) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z7427 u40 40),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),Z5188,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1951,(R (R Z6085 u70 70) u110 110),Z1951,Z1951⟩,⟨(R u113 Z2953 113),(R Z6760 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z262,Z3849,(R (R Z7688 u30 30) u94 94),Z262⟩,⟨Z1235,(R (R Z5281 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6212,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u108 Z3116 108),(R (R Z6897 u70 70) u110 110),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z470,(R Z4816 u100 100),(R Z7822 u40 40),Z470⟩,⟨Z1390,Z5717,Z1390,Z1390⟩,⟨(R u49 Z2524 49),Z6464,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R (R Z7034 u70 70) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z643,(R Z5020 u100 100),Z643,Z643⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5887,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6616 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3455,Z7218,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3718,Z7568,(R u1 Z90 1)⟩,⟨Z864,(R (R Z5222 u20 20) u84 84),Z864,Z864⟩,⟨Z2024,Z6120,Z2024,Z2024⟩,⟨Z2998,Z6820,Z2998,Z2998⟩⟩,⟨⟨Z323,Z3882,(R (R (R Z7712 u30 30) u40 40) u94 94),Z323⟩,⟨Z1282,(R (R Z5304 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2319,Z6264,Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R (R (R Z6935 u30 30) u70 70) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4897,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1421,(R Z5756 u100 100),Z1421,Z1421⟩,⟨(R u49 Z2548 49),(R (R (R Z6505 u30 30) u40 40) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),Z7095,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z686,Z5052,Z686,Z686⟩,⟨Z1770,Z5980,Z1770,Z1770⟩,⟨(R Z2778 u22 22),(R Z6658 u110 110),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3501,(R (R (R Z7244 u30 30) u94 94) u110 110),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R (R Z7635 u30 30) u94 94),Z141⟩,⟨(R Z966 u84 84),(R (R Z5241 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2081 u100 100),(R Z6144 u40 40),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3030 63),Z6839,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4241 u20 20) u84 84),(R Z7737 u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨Z1316,Z5510,Z1316,Z1316⟩,⟨Z2362,Z6312,Z2362,Z2362⟩,⟨(R Z3201 u30 30),(R (R (R Z6986 u30 30) u70 70) u94 94),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4926 u20 20) u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,Z5803,Z1447,Z1447⟩,⟨(R u49 Z2607 49),(R (R Z6532 u30 30) u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3335,(R (R Z7125 u30 30) u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z735 15),Z5106,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6014 u110 110),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2850 127),Z6706,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3572,(R (R Z7274 u40 40) u110 110),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R (R Z7344 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z5164,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R (R (R Z6060 u30 30) u70 70) u94 94),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6739,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3817,(R Z7667 u40 40),(R u1 Z211 1)⟩,⟨(R Z1154 u24 24),(R (R Z5267 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z6190 u30 30) u94 94),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3096 u44 44),(R Z6872 u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4772 u20 20) u84 84),(R (R Z7801 u40 40) u118 118),(R u65 Z437 65)⟩,⟨Z1356,Z5607,Z1356,Z1356⟩,⟨(R Z2477 u44 44),Z6428,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3252 127),(R Z7015 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4987,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5853,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u20 20),(R Z6587 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3412,(R Z7161 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R (R (R Z7437 u30 30) u40 40) u94 94),(R u1 Z43 1)⟩,⟨(R u79 Z792 79),(R (R Z5208 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R Z6094 u70 70) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩,⟨Z2961,(R Z6777 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R Z272 u22 22),Z3861,(R (R Z7694 u30 30) u94 94),(R Z272 u22 22)⟩,⟨Z1247,(R (R Z5286 u20 20) u84 84),Z1247,Z1247⟩,⟨(R u108 Z2278 108),Z6222,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3125 63),(R (R (R Z6906 u30 30) u70 70) u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4860 u100 100),(R (R Z7830 u40 40) u118 118),(R Z482 u42 42)⟩,⟨Z1395,Z5723,Z1395,Z1395⟩,⟨(R u113 Z2530 113),Z6472,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),Z7041,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z648 79),Z5028,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5927 u40 40),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6624 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3462,Z7228,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R (R Z7578 u30 30) u94 94),(R u1 Z102 1)⟩,⟨(R Z888 u20 20),(R (R Z5226 u20 20) u84 84),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2029,(R (R Z6127 u30 30) u94 94),Z2029,Z2029⟩,⟨Z3004,Z6826,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R (R (R Z7717 u30 30) u40 40) u94 94),(R u79 Z340 79)⟩,⟨Z1287,(R (R Z5308 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2341,(R Z6280 u110 110),Z2341,Z2341⟩,⟨(R u127 Z3165 127),(R Z6973 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4907,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1427,(R Z5762 u100 100),Z1427,Z1427⟩,⟨(R u113 Z2569 113),(R (R Z6510 u30 30) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3300 127),(R Z7100 u40 40),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z5060 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1791,(R (R Z5986 u30 30) u94 94),Z1791,Z1791⟩,⟨(R u63 Z2814 63),Z6663,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3517,Z7248,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z159,Z3764,(R (R (R Z7641 u30 30) u94 94) u118 118),Z159⟩,⟨Z1037,(R (R Z5246 u20 20) u84 84),Z1037,Z1037⟩,⟨(R Z2104 u42 42),(R Z6154 u110 110),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3045 127),Z6845,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z389 88),Z4617,(R (R Z7750 u40 40) u110 110),(R u88 Z389 88)⟩,⟨Z1323,(R Z5532 u100 100),Z1323,Z1323⟩,⟨(R Z2369 u42 42),Z6328,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z6991 u30 30) u70 70) u94 94),(R (R (R Z3227 u94 94) u110 110) u118 118),(R (R (R Z3227 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z567,(R (R Z4931 u20 20) u84 84),Z567,Z567⟩,⟨(R Z1471 u30 30),Z5808,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2622 113),(R Z6542 u40 40),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3353,(R Z7130 u40 40),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z742 79),Z5116,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1874,(R Z6024 u118 118),Z1874,Z1874⟩,⟨Z2860,(R Z6714 u70 70),Z2860,Z2860⟩,⟨Z3583,(R Z7279 u110 110),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R (R Z7352 u30 30) u94 94),(R u65 Z25 65)⟩,⟨(R u15 Z764 15),Z5179,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1931,(R Z6070 u70 70),Z1931,Z1931⟩,⟨(R u49 Z2929 49),Z6747,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3828,(R Z7672 u40 40),(R u65 Z233 65)⟩,⟨Z1181,(R (R (R Z5272 u20 20) u84 84) u100 100),Z1181,Z1181⟩,⟨Z2204,Z6198,Z2204,Z2204⟩,⟨(R u108 Z3105 108),(R Z6881 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4776 u20 20) u84 84),(R Z7812 u110 110),(R u65 Z447 65)⟩,⟨Z1370,Z5643,Z1370,Z1370⟩,⟨(R u108 Z2498 108),Z6446,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3256 127),(R (R (R Z7020 u40 40) u70 70) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,Z5003,Z618,Z618⟩,⟨(R (R Z1628 u24 24) u30 30),Z5864,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2695 u84 84),(R Z6595 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3420,(R (R Z7177 u30 30) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R Z7446 u40 40),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5212 u20 20) u84 84) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,(R Z6100 u70 70),Z1989,Z1989⟩,⟨(R Z2986 u42 42),Z6784,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),Z3866,(R (R (R Z7698 u30 30) u40 40) u94 94),(R u15 Z305 15)⟩,⟨Z1257,(R (R Z5290 u20 20) u84 84),Z1257,Z1257⟩,⟨(R u108 Z2287 108),Z6230,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3136 63),(R Z6911 u70 70),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z488,(R Z4866 u100 100),(R (R Z7838 u110 110) u118 118),Z488⟩,⟨Z1401,Z5739,Z1401,Z1401⟩,⟨(R u113 Z2540 113),(R Z6488 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R Z7046 u40 40),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z659 79),Z5035,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1734 u42 42),Z5958,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2755,(R Z6632 u40 40),Z2755,Z2755⟩,⟨Z3488,Z7232,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3742,(R (R (R Z7586 u30 30) u94 94) u118 118),(R u65 Z117 65)⟩,⟨(R Z914 u84 84),(R (R Z5231 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2064,Z6134,Z2064,Z2064⟩,⟨Z3009,(R (R Z6830 u30 30) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4199 u20 20) u84 84),(R (R Z7722 u30 30) u94 94),(R u79 Z346 79)⟩,⟨Z1292,(R (R Z5312 u20 20) u84 84),Z1292,Z1292⟩,⟨(R Z2345 u110 110),Z6292,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3182,(R (R Z6978 u70 70) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z524 15),Z4917,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1436,(R Z5781 u100 100),Z1436,Z1436⟩,⟨(R u113 Z2576 113),(R (R (R Z6519 u30 30) u94 94) u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3319,Z7115,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),(R (R Z5065 u20 20) u84 84),(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨(R Z1813 u100 100),Z5992,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),Z6670,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3539,Z7256,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z172,Z3771,(R Z7645 u40 40),Z172⟩,⟨(R u86 Z1051 86),(R (R Z5252 u20 20) u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2110 106),Z6159,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),(R Z6849 u40 40),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z401 u70 70),(R Z4741 u100 100),(R Z7763 u110 110),(R Z401 u70 70)⟩,⟨Z1334,(R Z5547 u100 100),Z1334,Z1334⟩,⟨Z2401,Z6348,Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R (R Z6997 u70 70) u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z582,(R (R Z4935 u20 20) u84 84),Z582,Z582⟩,⟨Z1493,Z5813,Z1493,Z1493⟩,⟨(R u113 Z2633 113),(R Z6555 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,Z7144,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),Z5144,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1894,(R Z6031 u70 70),Z1894,Z1894⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6722 u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3595,(R Z7287 u110 110),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R Z7292 u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z751 79),(R Z5153 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1905,(R Z6040 u70 70),Z1905,Z1905⟩,⟨Z2902,(R (R Z6729 u70 70) u118 118),Z2902,Z2902⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3799,(R Z7656 u110 110),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5259 u20 20) u84 84),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6172,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3071,(R Z6859 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),Z4759,(R (R Z7778 u40 40) u110 110),(R u1 Z415 1)⟩,⟨(R Z1339 u94 94),Z5577,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6412,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3241 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4968,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1553,Z5824,Z1553,Z1553⟩,⟨Z2647,(R Z6564 u118 118),Z2647,Z2647⟩,⟨Z3380,(R Z7152 u40 40),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R (R Z7393 u110 110) u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z785 79),Z5185,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1942,(R Z6078 u70 70),Z1942,Z1942⟩,⟨(R u113 Z2946 113),Z6755,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z249,Z3842,(R Z7685 u118 118),Z249⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5277 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 Z2224 108),(R Z6208 u40 40),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3112,(R Z6891 u70 70),Z3112,Z3112⟩⟩,⟨⟨Z459,(R (R Z4782 u20 20) u84 84),(R (R Z7819 u40 40) u110 110),Z459⟩,⟨Z1382,(R Z5713 u100 100),Z1382,Z1382⟩,⟨(R u49 Z2514 49),Z6458,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),(R (R Z7031 u70 70) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z630 15),Z5010,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1655 u94 94),Z5871,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2700,Z6608,Z2700,Z2700⟩,⟨Z3451,Z7215,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3704,(R Z7471 u40 40),(R Z87 u70 70)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5219 u20 20) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2006,Z6110,Z2006,Z2006⟩,⟨Z2992,Z6817,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z317 15),Z3878,(R (R Z7709 u30 30) u94 94),(R u15 Z317 15)⟩,⟨Z1265,(R (R Z5301 u20 20) u84 84),Z1265,Z1265⟩,⟨Z2303,(R (R Z6252 u30 30) u94 94),Z2303,Z2303⟩,⟨(R u127 Z3151 127),(R (R (R Z6921 u30 30) u70 70) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z500 106),Z4891,(R Z7850 u110 110),(R u106 Z500 106)⟩,⟨Z1413,Z5752,Z1413,Z1413⟩,⟨(R u49 Z2545 49),(R (R Z6498 u30 30) u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),(R (R Z7057 u30 30) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z678,Z5049,Z678,Z678⟩,⟨(R u106 Z1756 106),Z5970,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2775 u22 22),(R (R Z6646 u40 40) u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3496,(R (R Z7238 u30 30) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,Z7631,(R u65 Z129 65)⟩,⟨Z963,(R (R (R Z5237 u20 20) u84 84) u100 100),Z963,Z963⟩,⟨(R Z2077 u100 100),Z6140,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u63 Z3019 63),(R (R Z6836 u30 30) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4220 u20 20) u84 84),(R (R Z7731 u30 30) u94 94),(R Z375 u40 40)⟩,⟨Z1303,(R Z5469 u100 100),Z1303,Z1303⟩,⟨Z2356,(R (R Z6306 u30 30) u94 94),Z2356,Z2356⟩,⟨Z3194,(R (R (R Z6983 u30 30) u70 70) u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4923 u20 20) u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1444 u84 84),Z5790,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2596 49),(R (R (R Z6528 u30 30) u94 94) u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,(R (R (R Z7121 u30 30) u40 40) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5071 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1822,(R Z6004 u40 40),Z1822,Z1822⟩,⟨(R u127 Z2846 127),(R Z6698 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3557,(R Z7268 u110 110),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7336 u40 40),(R u1 Z15 1)⟩,⟨(R u79 Z757 79),Z5160,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1919,(R Z6056 u70 70),Z1919,Z1919⟩,⟨(R Z2906 u118 118),Z6736,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R Z7663 u110 110),(R u1 Z200 1)⟩,⟨Z1142,(R (R Z5264 u20 20) u84 84),Z1142,Z1142⟩,⟨(R u106 Z2171 106),Z6184,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3092 u44 44),(R (R Z6865 u40 40) u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4769 u20 20) u84 84),(R (R Z7792 u110 110) u118 118),(R u1 Z424 1)⟩,⟨Z1344,Z5602,Z1344,Z1344⟩,⟨Z2454,Z6420,Z2454,Z2454⟩,⟨(R u127 Z3249 127),(R (R Z7012 u70 70) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z605,Z4977,Z605,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5831,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2668,(R Z6576 u40 40),Z2668,Z2668⟩,⟨Z3395,(R Z7157 u40 40),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,Z7431,(R u1 Z40 1)⟩,⟨(R u79 Z789 79),Z5189,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z6086 u70 70) u110 110),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u113 Z2955 113),Z6761,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z269,Z3854,(R (R Z7689 u30 30) u94 94),Z269⟩,⟨Z1236,(R (R Z5282 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6218 u110 110),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u108 Z3117 108),(R Z6898 u70 70),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z471,(R Z4839 u100 100),(R (R Z7827 u40 40) u110 110),Z471⟩,⟨Z1392,Z5719,Z1392,Z1392⟩,⟨(R u113 Z2525 113),(R Z6466 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z7035 u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z645 79),Z5024,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5910 u30 30) u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),Z6618,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,(R Z7220 u40 40),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7569,(R u1 Z91 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z5223 u20 20) u84 84),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z2025,Z6124,Z2025,Z2025⟩,⟨(R u106 Z3001 106),Z6821,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z328 79),Z3883,(R (R (R (R Z7714 u30 30) u40 40) u94 94) u110 110),(R u79 Z328 79)⟩,⟨Z1283,(R (R Z5305 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2321,(R Z6268 u40 40),Z2321,Z2321⟩,⟨(R u127 Z3162 127),(R (R (R Z6960 u30 30) u70 70) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4899,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1423,(R Z5757 u100 100),Z1423,Z1423⟩,⟨(R u49 Z2549 49),(R (R (R Z6506 u30 30) u40 40) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),(R (R Z7096 u30 30) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z689,Z5053,Z689,Z689⟩,⟨Z1786,Z5982,Z1786,Z1786⟩,⟨(R Z2779 u22 22),(R Z6659 u110 110),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3503,(R (R Z7245 u30 30) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z146,Z3761,(R (R (R Z7636 u30 30) u40 40) u94 94),Z146⟩,⟨(R Z967 u84 84),(R (R Z5243 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2082 u100 100),Z6146,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z3031 63),Z6840,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4243 u20 20) u84 84),(R Z7739 u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1317,Z5518,Z1317,Z1317⟩,⟨Z2363,Z6314,Z2363,Z2363⟩,⟨(R (R Z3224 u110 110) u118 118),(R (R (R (R Z6988 u30 30) u70 70) u94 94) u110 110),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4927 u20 20) u84 84) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1464,Z5805,Z1464,Z1464⟩,⟨(R u49 Z2609 49),Z6534,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3341,(R (R (R Z7126 u30 30) u94 94) u118 118),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z737 15),Z5110,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6016 u110 110),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2852 127),(R Z6710 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3575,(R Z7275 u40 40),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R (R (R Z7346 u30 30) u40 40) u94 94),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z5168,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1924,(R Z6063 u70 70),Z1924,Z1924⟩,⟨(R u49 Z2921 49),(R Z6741 u40 40),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3820,(R (R Z7669 u40 40) u110 110),(R u1 Z212 1)⟩,⟨(R u88 Z1156 88),(R (R (R Z5268 u20 20) u84 84) u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2182 106),(R (R Z6192 u30 30) u94 94),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3097 u44 44),(R Z6878 u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4773 u20 20) u84 84),(R Z7804 u110 110),(R u65 Z440 65)⟩,⟨Z1364,(R Z5611 u100 100),Z1364,Z1364⟩,⟨(R Z2478 u40 40),Z6438,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3253 127),(R (R Z7016 u40 40) u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4988,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5854,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,(R Z6588 u110 110),Z2678,Z2678⟩,⟨Z3415,(R (R Z7168 u110 110) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R (R (R Z7440 u30 30) u94 94) u110 110),(R u1 Z44 1)⟩,⟨(R u79 Z793 79),(R (R Z5209 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R Z6095 u70 70) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨Z2965,Z6781,Z2965,Z2965⟩⟩,⟨⟨(R Z273 u22 22),Z3862,(R (R (R Z7695 u30 30) u94 94) u118 118),(R Z273 u22 22)⟩,⟨Z1248,(R (R Z5287 u20 20) u84 84),Z1248,Z1248⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6226 u118 118),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3126 63),(R Z6907 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4862 u100 100),(R Z7831 u40 40),(R Z483 u42 42)⟩,⟨Z1397,Z5724,Z1397,Z1397⟩,⟨(R u113 Z2531 113),(R Z6477 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),(R (R Z7042 u30 30) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z656 79),Z5030,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5930,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6626,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3463,Z7229,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R (R (R Z7581 u30 30) u40 40) u94 94),(R u1 Z104 1)⟩,⟨(R Z889 u22 22),(R (R Z5227 u20 20) u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z2058,(R (R Z6128 u30 30) u94 94),Z2058,Z2058⟩,⟨Z3006,(R Z6827 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4053 u20 20) u84 84),(R (R (R Z7719 u30 30) u94 94) u110 110),(R u79 Z341 79)⟩,⟨Z1288,(R (R Z5309 u20 20) u84 84),Z1288,Z1288⟩,⟨(R Z2342 u110 110),Z6284,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3166 127),(R Z6974 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4910,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1430,(R Z5763 u100 100),Z1430,Z1430⟩,⟨(R u113 Z2570 113),(R (R Z6512 u30 30) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3316,Z7104,Z3316,Z3316⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5062 u20 20) u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1808,(R (R Z5987 u30 30) u94 94),Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R Z6666 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3521,(R Z7250 u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3765,(R (R Z7642 u30 30) u94 94),(R Z162 u20 20)⟩,⟨Z1038,(R (R Z5247 u20 20) u84 84),Z1038,Z1038⟩,⟨(R Z2105 u42 42),(R Z6155 u110 110),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3049 127),(R Z6846 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4733,(R Z7751 u40 40),(R u88 Z396 88)⟩,⟨Z1324,Z5533,Z1324,Z1324⟩,⟨(R Z2370 u42 42),(R Z6336 u110 110),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R (R (R Z3228 u94 94) u110 110) u118 118),(R Z6992 u70 70),(R (R (R Z3228 u94 94) u110 110) u118 118),(R (R (R Z3228 u94 94) u110 110) u118 118)⟩⟩,⟨⟨Z573,(R (R Z4932 u20 20) u84 84),Z573,Z573⟩,⟨Z1490,Z5810,Z1490,Z1490⟩,⟨(R u113 Z2623 113),(R Z6543 u40 40),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3355,Z7134,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z743 79),Z5123,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1880,Z6026,Z1880,Z1880⟩,⟨Z2870,(R Z6719 u70 70),Z2870,Z2870⟩,⟨Z3589,Z7280,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7363 u40 40),(R u65 Z26 65)⟩,⟨(R u15 Z765 15),Z5180,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1932,(R Z6071 u70 70),Z1932,Z1932⟩,⟨(R u49 Z2930 49),Z6751,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,(R Z7674 u110 110),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z5273 u20 20) u84 84) u100 100),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2205,Z6200,Z2205,Z2205⟩,⟨(R u108 Z3107 108),Z6882,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4778 u20 20) u84 84),(R (R Z7813 u110 110) u118 118),(R u65 Z449 65)⟩,⟨Z1371,(R Z5668 u100 100),Z1371,Z1371⟩,⟨(R Z2504 u110 110),Z6448,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3257 127),(R (R Z7021 u40 40) u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z619 15),Z5004,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1629 u30 30),Z5865,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6596 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3432,Z7179,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,Z7450,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5213 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1998 u40 40),Z6102,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2988 u42 42),(R Z6786 u40 40),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R (R (R Z7701 u30 30) u94 94) u110 110),(R u15 Z308 15)⟩,⟨Z1259,(R (R Z5291 u20 20) u84 84),Z1259,Z1259⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6232,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3137 63),(R (R Z6913 u70 70) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4867 u100 100),(R Z7839 u110 110),(R u106 Z489 106)⟩,⟨Z1404,Z5742,Z1404,Z1404⟩,⟨Z2541,Z6492,Z2541,Z2541⟩,⟨(R u63 Z3273 63),Z7047,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z660 79),Z5043,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1735,Z5959,Z1735,Z1735⟩,⟨Z2761,(R (R Z6637 u40 40) u110 110),Z2761,Z2761⟩,⟨Z3489,(R Z7234 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3745,(R (R Z7587 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z917,(R (R Z5232 u20 20) u84 84),Z917,Z917⟩,⟨Z2065,Z6135,Z2065,Z2065⟩,⟨(R u106 Z3010 106),(R (R Z6831 u30 30) u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z349,(R (R Z4209 u20 20) u84 84),(R (R (R Z7727 u30 30) u94 94) u110 110),Z349⟩,⟨Z1296,Z5418,Z1296,Z1296⟩,⟨Z2347,Z6298,Z2347,Z2347⟩,⟨Z3185,(R Z6979 u70 70),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z525 15),Z4918,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1439,(R Z5782 u100 100),Z1439,Z1439⟩,⟨(R u113 Z2577 113),(R (R (R Z6520 u30 30) u94 94) u110 110),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3320,(R Z7116 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),(R (R Z5067 u20 20) u84 84),(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨(R Z1814 u100 100),Z5994,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2829,Z6672,Z2829,Z2829⟩,⟨Z3540,(R Z7258 u40 40),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z178,Z3773,Z7649,Z178⟩,⟨(R u86 Z1053 86),(R (R Z5254 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2113 106),(R Z6162 u118 118),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3057 127),(R Z6852 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4747,(R Z7766 u118 118),Z406⟩,⟨(R Z1335 u94 94),Z5554,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6404,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6998 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4936 u20 20) u84 84),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1494 u94 94),Z5814,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2634 113),(R Z6556 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3373,Z7146,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z747 79),Z5145,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,(R Z6032 u70 70),Z1896,Z1896⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6723 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3596,(R (R Z7288 u110 110) u118 118),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31954 ok31954)
